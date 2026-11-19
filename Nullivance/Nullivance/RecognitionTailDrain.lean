import Nullivance.RecognitionFusedAcquisition

namespace Nullivance.Recognition.TailDrain

abbrev Receipt := FusedAcquisition.Receipt

/-- Status-only interpretation AFTER comparison has already failed. This is
not an acquisition verifier: EOF means the earlier mismatch can be returned. -/
def status : Except SourceStatus.Stop ByteSource.Outcome →
    Except SourceStatus.Stop ReusedRestore.Verdict
  | .error e => .error e
  | .ok .limited => .ok .limited
  | .ok (.complete _) => .ok .different

/-- Tail-position recursive call; no payload, deferred cons or result dispatch
after recursion. Each query charges fuel dispatch, source call, event dispatch.
Counter arithmetic and function-call/runtime machinery remain excluded. -/
def loop (source : ByteSource.Source) : ℕ → ℕ → ℕ → ℕ → Receipt
  | 0,i,reads,work => match source i with
    | .byte _ => ⟨.ok .limited,reads+1,0,work+3⟩
    | .eof => ⟨.ok .different,reads+1,0,work+3⟩
    | .pending => ⟨.error (.pending i),reads+1,0,work+3⟩
    | .failed c => ⟨.error (.failed i c),reads+1,0,work+3⟩
  | b+1,i,reads,work => match source i with
    | .byte _ => loop source b (i+1) (reads+1) (work+3)
    | .eof => ⟨.ok .different,reads+1,0,work+3⟩
    | .pending => ⟨.error (.pending i),reads+1,0,work+3⟩
    | .failed c => ⟨.error (.failed i c),reads+1,0,work+3⟩

/-- The accumulator invariant includes arbitrary incoming counters. -/
theorem loop_exact (source : ByteSource.Source) (b i reads work : ℕ) :
    loop source b i reads work =
      ⟨status (ByteSource.receive source b i).result,
        reads+(ByteSource.receive source b i).reads,0,
        work+3*(ByteSource.receive source b i).reads⟩ := by
  induction b generalizing i reads work with
  | zero => cases hs : source i <;> simp [loop,ByteSource.receive,hs,status]
  | succ b ih =>
    cases hs : source i with
    | eof => simp [loop,ByteSource.receive,hs,status]
    | pending => simp [loop,ByteSource.receive,hs,status]
    | failed c => simp [loop,ByteSource.receive,hs,status]
    | byte x =>
      cases hr : (ByteSource.receive source b (i+1)).result with
      | error e => simp [loop,ByteSource.receive,hs,ih,hr,status]; omega
      | ok out => cases out <;> simp [loop,ByteSource.receive,hs,ih,hr,status] <;> omega

def drain (source : ByteSource.Source) (b i : ℕ) : Receipt := loop source b i 0 0

theorem drain_exact (source : ByteSource.Source) (b i : ℕ) :
    drain source b i =
      ⟨status (ByteSource.receive source b i).result,
        (ByteSource.receive source b i).reads,0,
        3*(ByteSource.receive source b i).reads⟩ := by
  simp [drain,loop_exact]

theorem result_eq (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).result = (FusedAcquisition.scan a source b i false).result := by
  rw [drain_exact,FusedAcquisition.scan_result]
  cases hr : (ByteSource.receive source b i).result with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem reads_eq (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).reads = (FusedAcquisition.scan a source b i false).reads := by
  simp [drain_exact,FusedAcquisition.scan_reads]

/-- Safe handoff after an actually observed byte fails the existing comparison.
The already consumed byte is outside the remaining budget/read counters. -/
theorem mismatch_handoff (a : ByteArray) (source : ByteSource.Source) (b i : ℕ)
    (x : UInt8) (hs : source i = .byte x) (hm : (FusedAcquisition.byteTest a i x).1 = false) :
    (FusedAcquisition.scan a source (b+1) i true).result =
      (drain source b (i+1)).result := by
  rw [FusedAcquisition.scan_result,drain_exact]
  cases hr : (ByteSource.receive source b (i+1)).result with
  | error e => simp [ByteSource.receive,hs,hr,FusedAcquisition.classify,status]
  | ok out => cases out <;>
      simp [ByteSource.receive,hs,hr,FusedAcquisition.classify,status,FusedAcquisition.same_cons,hm]

theorem no_payload (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).made = 0 ∧
      ∀ bytes, (drain source b i).result ≠ .ok (.verified bytes) := by
  rw [drain_exact]
  cases hr : (ByteSource.receive source b i).result with
  | error e => simp [status]
  | ok out => cases out <;> simp [status]

theorem work_exact (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).work = 3*(drain source b i).reads := by
  simp [drain_exact]

theorem reads_positive (source : ByteSource.Source) (b i : ℕ) :
    1 ≤ (drain source b i).reads := by
  rw [drain_exact]
  cases b with
  | zero => cases hs : source i <;> simp [ByteSource.receive,hs]
  | succ b =>
    cases hs : source i with
    | eof => simp [ByteSource.receive,hs]
    | pending => simp [ByteSource.receive,hs]
    | failed c => simp [ByteSource.receive,hs]
    | byte x =>
      cases hr : (ByteSource.receive source b (i+1)).result with
      | error e => simp [ByteSource.receive,hs,hr]
      | ok out => cases out <;> simp [ByteSource.receive,hs,hr]

theorem bounds (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).reads ≤ b+1 ∧ (drain source b i).work ≤ 3*(b+1) := by
  have h := (ByteSource.bounds source b i).1
  simp only [drain_exact]
  constructor <;> omega

/-- EOF in the old dead scanner charged two extra branches. -/
def eofCredit : Except SourceStatus.Stop ReusedRestore.Verdict → ℕ
  | .ok .different => 2
  | _ => 0

theorem old_work (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (FusedAcquisition.scan a source b i false).work+2 =
      5*(ByteSource.receive source b i).reads+
        eofCredit (status (ByteSource.receive source b i).result) := by
  induction b generalizing i with
  | zero => cases hs : source i <;>
      simp [FusedAcquisition.scan,ByteSource.receive,hs,status,eofCredit]
  | succ b ih =>
    cases hs : source i with
    | eof => simp [FusedAcquisition.scan,ByteSource.receive,hs,status,eofCredit]
    | pending => simp [FusedAcquisition.scan,ByteSource.receive,hs,status,eofCredit]
    | failed c => simp [FusedAcquisition.scan,ByteSource.receive,hs,status,eofCredit]
    | byte x =>
      have ht := ih (i+1)
      cases hr : (ByteSource.receive source b (i+1)).result with
      | error e =>
        simp only [hr,status,eofCredit] at ht
        simp [FusedAcquisition.scan,FusedAcquisition.scan_result,FusedAcquisition.classify,
          ByteSource.receive,hs,hr,status,eofCredit]
        omega
      | ok out => cases out <;> simp only [hr,status,eofCredit] at ht <;>
          simp [FusedAcquisition.scan,FusedAcquisition.scan_result,FusedAcquisition.classify,
            ByteSource.receive,hs,hr,status,eofCredit] <;> omega

/-- Same primitive accounting for the old dead branch and this specialized
drain. Save two branches per consumed byte, plus two at EOF if present. -/
theorem saved_work (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (FusedAcquisition.scan a source b i false).work =
      (drain source b i).work + 2*((drain source b i).reads-1) +
        eofCredit (drain source b i).result := by
  have ho := old_work a source b i
  have hp := reads_positive source b i
  simp only [drain_exact] at hp ⊢
  omega

theorem work_le (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (drain source b i).work ≤ (FusedAcquisition.scan a source b i false).work := by
  rw [saved_work]
  omega

theorem stop_origin (source : ByteSource.Source) (b i : ℕ) (e : SourceStatus.Stop)
    (h : (drain source b i).result = .error e) :
    source e.index = ByteSource.stopEvent e ∧ i ≤ e.index ∧ e.index ≤ i+b := by
  have he : (ByteSource.receive source b i).result = .error e := by
    rw [drain_exact] at h
    cases hr : (ByteSource.receive source b i).result with
    | error err => simpa [status,hr] using h
    | ok out => cases out <;> simp [status,hr] at h
  have hs := ByteSource.stop_origin source b i e he
  exact ⟨hs.1,hs.2.1,hs.2.2.1⟩

/-- Cap exhaustion still wins over the earlier mismatch on an infinite source. -/
theorem all_bytes_limited (source : ByteSource.Source)
    (h : ∀ j, ∃ x, source j = .byte x) (b i : ℕ) :
    drain source b i = ⟨.ok .limited,b+1,0,3*(b+1)⟩ := by
  simp [drain_exact,ByteSource.all_bytes_limited source h,status]

end Nullivance.Recognition.TailDrain
