import Nullivance.RecognitionTailDrain

namespace Nullivance.Recognition.RoutedAcquisition

abbrev Receipt := FusedAcquisition.Receipt

/-- Preserve result/read/construction fields, separately compare charged work. -/
def Refines (r old : Receipt) : Prop :=
  r.result = old.result ∧ r.reads = old.reads ∧ r.made = old.made ∧ r.work ≤ old.work

/-- Prefix accounting: source/fuel/event (3), route (1), result dispatch (1),
and only on verified suffix, a payload cons (1). No uncharged routing branch. -/
def attach (x : UInt8) (testWork : ℕ) (r : Receipt) : Receipt :=
  match r.result with
  | .error e => ⟨.error e,1+r.reads,r.made,5+testWork+r.work⟩
  | .ok .limited => ⟨.ok .limited,1+r.reads,r.made,5+testWork+r.work⟩
  | .ok .different => ⟨.ok .different,1+r.reads,r.made,5+testWork+r.work⟩
  | .ok (.verified xs) => ⟨.ok (.verified (x::xs)),1+r.reads,1+r.made,6+testWork+r.work⟩

theorem attach_refines (x : UInt8) (t : ℕ) (r old : Receipt) (h : Refines r old) :
    Refines (attach x t r) (attach x t old) := by
  obtain ⟨hv,hr,hm,hw⟩ := h
  cases ho : old.result with
  | error e => simp [Refines,attach,hv,ho,hr,hm]; omega
  | ok out => cases out <;> simp [Refines,attach,hv,ho,hr,hm] <;> omega

theorem drain_refines (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    Refines (TailDrain.drain source b i) (FusedAcquisition.scan a source b i false) := by
  refine ⟨TailDrain.result_eq a source b i,TailDrain.reads_eq a source b i,?_,
    TailDrain.work_le a source b i⟩
  have hz := (TailDrain.no_payload source b i).1
  rw [hz,FusedAcquisition.scan_made,FusedAcquisition.scan_result]
  cases hr : (ByteSource.receive source b i).result with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem old_byte (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) (x : UInt8)
    (hs : source i = .byte x) :
    FusedAcquisition.scan a source (b+1) i true =
      attach x (FusedAcquisition.byteTest a i x).2
        (FusedAcquisition.scan a source b (i+1) (FusedAcquisition.byteTest a i x).1) := by
  cases hr : (FusedAcquisition.scan a source b (i+1) (FusedAcquisition.byteTest a i x).1).result with
  | error e => simp [FusedAcquisition.scan,hs,hr,attach]
  | ok out => cases out <;> simp [FusedAcquisition.scan,hs,hr,attach]

/-- Live scanner with no caller-supplied success flag. Only an actually failed
indexed byte test routes into the status-only tail-recursive drain. -/
def scan (a : ByteArray) (source : ByteSource.Source) : ℕ → ℕ → Receipt
  | 0,i => match source i with
    | .pending => ⟨.error (.pending i),1,0,3⟩
    | .failed c => ⟨.error (.failed i c),1,0,3⟩
    | .byte _ => ⟨.ok .limited,1,0,3⟩
    | .eof =>
      let t := FusedAcquisition.endTest a i
      ⟨if t.1 then .ok (.verified []) else .ok .different,1,0,4+t.2⟩
  | b+1,i => match source i with
    | .pending => ⟨.error (.pending i),1,0,3⟩
    | .failed c => ⟨.error (.failed i c),1,0,3⟩
    | .eof =>
      let t := FusedAcquisition.endTest a i
      ⟨if t.1 then .ok (.verified []) else .ok .different,1,0,4+t.2⟩
    | .byte x =>
      let t := FusedAcquisition.byteTest a i x
      let r := if t.1 then scan a source b (i+1) else TailDrain.drain source b (i+1)
      attach x t.2 r

/-- End-to-end scanner invariant, including prefix charges before a handoff. -/
theorem scan_refines (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    Refines (scan a source b i) (FusedAcquisition.scan a source b i true) := by
  induction b generalizing i with
  | zero => cases hs : source i <;> simp [Refines,scan,FusedAcquisition.scan,hs]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [Refines,scan,FusedAcquisition.scan,hs]
    | failed c => simp [Refines,scan,FusedAcquisition.scan,hs]
    | eof => simp [Refines,scan,FusedAcquisition.scan,hs]
    | byte x =>
      let t := FusedAcquisition.byteTest a i x
      have ht : Refines
          (if t.1 then scan a source b (i+1) else TailDrain.drain source b (i+1))
          (FusedAcquisition.scan a source b (i+1) t.1) := by
        cases hc : t.1 with
        | false => simpa [hc] using drain_refines a source b (i+1)
        | true => simpa [hc] using ih (i+1)
      rw [old_byte a source b i x hs]
      simp only [scan,hs]
      exact attach_refines x t.2 _ _ ht

theorem scan_result (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (scan a source b i).result = (FusedAcquisition.scan a source b i true).result :=
  (scan_refines a source b i).1

theorem scan_reads (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (scan a source b i).reads = (ByteSource.receive source b i).reads := by
  rw [(scan_refines a source b i).2.1,FusedAcquisition.scan_reads]

theorem scan_made (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (scan a source b i).made = FusedAcquisition.payloadSize (scan a source b i).result := by
  rw [(scan_refines a source b i).2.2.1,scan_result,FusedAcquisition.scan_made]

theorem scan_work_le (a : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    (scan a source b i).work ≤ (FusedAcquisition.scan a source b i true).work :=
  (scan_refines a source b i).2.2.2

def check (b : ℕ) (a : ByteArray) (source : ByteSource.Source) : Receipt :=
  if a.size ≤ b then
    let r := scan a source b 0
    ⟨r.result,r.reads,r.made,4+r.work⟩
  else ⟨.ok .limited,0,0,3⟩

theorem check_refines (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    Refines (check b a source) (FusedAcquisition.check b a source) := by
  obtain ⟨hv,hr,hm,hw⟩ := scan_refines a source b 0
  by_cases ha : a.size ≤ b
  · simp [Refines,check,FusedAcquisition.check,ha,hv,hr,hm]; omega
  · simp [Refines,check,FusedAcquisition.check,ha]

theorem checked_payload_iff (b : ℕ) (a : ByteArray) (source : ByteSource.Source)
    (bytes : List UInt8) :
    (check b a source).result = .ok (.verified bytes) ↔
      a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList ∧ bytes = a.data.toList := by
  rw [(check_refines b a source).1,FusedAcquisition.checked_payload_iff]

theorem check_made (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).made = FusedAcquisition.payloadSize (check b a source).result := by
  rw [(check_refines b a source).2.2.1,(check_refines b a source).1,FusedAcquisition.check_made]

theorem check_bounds (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).reads ≤ b+1 ∧ (check b a source).made ≤ b ∧
      (check b a source).work ≤ 12*b+13 := by
  obtain ⟨_,hr,hm,hw⟩ := check_refines b a source
  obtain ⟨h1,h2,h3⟩ := FusedAcquisition.check_bounds b a source
  exact ⟨by omega,by omega,by omega⟩

def run (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    Except SourceStatus.Stop GuardedRestore.Outcome × ℕ :=
  let q := check b a source
  match q.result with
  | .error e => (.error e,q.work+1)
  | .ok .limited => (.ok (.refused .limited),q.work+1)
  | .ok .different => (.ok (.refused .different),q.work+1)
  | .ok (.verified bytes) =>
    let r := ByteWire.restore b n d ref xs bytes
    (.ok (.restored r.1),q.work+1+r.2+1)

theorem run_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).1 = (FusedAcquisition.run b n d ref xs a source).1 := by
  simp only [run,(check_refines b a source).1,FusedAcquisition.run]
  cases h : (FusedAcquisition.check b a source).result with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem run_work_le (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ (FusedAcquisition.run b n d ref xs a source).2 := by
  have hw := (check_refines b a source).2.2.2
  cases h : (FusedAcquisition.check b a source).result with
  | error e => simp [run,(check_refines b a source).1,FusedAcquisition.run,h]; omega
  | ok out => cases out <;>
      simp [run,(check_refines b a source).1,FusedAcquisition.run,h] <;> omega

theorem restored_source_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (out : ByteWire.Outcome) :
    (run b n d ref xs a source).1 = .ok (.restored out) ↔
      (a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList) ∧
        (ByteSource.restore b n d ref xs source).1 = .ok out := by
  rw [run_result,FusedAcquisition.run_result,ReusedRestore.restored_source_iff]

theorem run_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ 22*b+n*(6*d+14)+30 :=
  Nat.le_trans (run_work_le b n d ref xs a source) (FusedAcquisition.run_bound b n d ref xs a source)

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (st : ChunkedReference.State)
    (h : (run b n d ref xs a source).1 = .ok (.restored (.checked (some st)))) :
    ChunkedReference.feed st suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  rw [run_result] at h
  exact FusedAcquisition.resume b n d ref xs suffix a source st h

end Nullivance.Recognition.RoutedAcquisition
