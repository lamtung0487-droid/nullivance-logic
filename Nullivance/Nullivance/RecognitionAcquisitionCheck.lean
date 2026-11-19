import Nullivance.RecognitionByteArray

namespace Nullivance.Recognition.AcquisitionCheck

/-- Compare a received list with an indexed buffer suffix, including exhaustion.
Charge list shape, buffer probe, event dispatch, equality and its branch. -/
def same (a : ByteArray) : List UInt8 → ℕ → Bool × ℕ
  | [],i =>
    let p := ByteBuffer.probe a i
    match p.1 with
    | .eof => (true,1+p.2+1)
    | _ => (false,1+p.2+1)
  | x::xs,i =>
    let p := ByteBuffer.probe a i
    match p.1 with
    | .byte y =>
      if x = y then
        let t := same a xs (i+1)
        (t.1,1+p.2+1+1+1+t.2)
      else (false,1+p.2+1+1+1)
    | _ => (false,1+p.2+1)

theorem same_matches (a : ByteArray) (xs : List UInt8) (i : ℕ) :
    (same a xs i).1 = true ↔ ByteSource.Matches (ByteBuffer.source a) i xs := by
  induction xs generalizing i with
  | nil =>
    simp only [same,ByteBuffer.probe_erases,ByteSource.Matches]
    cases ByteBuffer.source a i <;> simp
  | cons x xs ih =>
    simp only [same,ByteBuffer.probe_erases,ByteSource.Matches]
    cases ByteBuffer.source a i with
    | eof => simp
    | pending => simp
    | failed c => simp
    | byte y => by_cases h : x = y <;> simp [h,ih,eq_comm]

theorem same_spec (a : ByteArray) (xs : List UInt8) :
    (same a xs 0).1 = true ↔ xs = a.data.toList := by
  rw [same_matches]
  constructor
  · intro hm
    have hr := (ByteSource.complete_iff (ByteBuffer.source a) xs.length 0 xs).mpr
      ⟨Nat.le_refl _,hm⟩
    rw [ByteBuffer.receive_exact] at hr
    by_cases h : a.size ≤ xs.length <;> simp [h] at hr
    exact hr.symm
  · intro he
    subst xs
    apply ((ByteSource.complete_iff (ByteBuffer.source a) a.size 0 a.data.toList).mp ?_).2
    simp [ByteBuffer.receive_exact]

theorem same_bound (a : ByteArray) (xs : List UInt8) (i : ℕ) :
    (same a xs i).2 ≤ 7*xs.length+5 := by
  induction xs generalizing i with
  | nil =>
    have hp := ByteBuffer.probe_bound a i
    cases h : (ByteBuffer.probe a i).1 <;> simp [same,h] <;> omega
  | cons x xs ih =>
    have hp := ByteBuffer.probe_bound a i
    have ht := ih (i+1)
    cases h : (ByteBuffer.probe a i).1 with
    | eof => simp [same,h]; omega
    | pending => simp [same,h]; omega
    | failed c => simp [same,h]; omega
    | byte y => by_cases he : x = y <;> simp [same,h,he] <;> omega

inductive Verdict where
  | limited
  | different
  | verified
  deriving DecidableEq, Repr

/-- Re-observe a fixed source, then compare its complete payload to the buffer.
The source is NOT synthesized from the candidate buffer by this function. -/
def verify (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    Except SourceStatus.Stop Verdict × ℕ :=
  if a.size ≤ b then
    let r := ByteSource.receive s b 0
    match r.result with
    | .error e => (.error e,3+r.reads+r.made+1)
    | .ok .limited => (.ok .limited,3+r.reads+r.made+1)
    | .ok (.complete xs) =>
      let c := same a xs 0
      (if c.1 then .ok .verified else .ok .different,3+r.reads+r.made+1+c.2+1)
  else (.ok .limited,3)

/-- Positive verification includes the supplied source's EOF at the buffer end. -/
theorem verified_iff (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (verify b a s).1 = .ok .verified ↔
      a.size ≤ b ∧ ByteSource.Matches s 0 a.data.toList := by
  constructor
  · intro h
    by_cases ha : a.size ≤ b
    · refine ⟨ha,?_⟩
      cases hr : (ByteSource.receive s b 0).result with
      | error e => simp [verify,ha,hr] at h
      | ok out => cases out with
        | limited => simp [verify,ha,hr] at h
        | complete xs =>
          have hc : (same a xs 0).1 = true := by
            by_cases hc : (same a xs 0).1 = true
            · exact hc
            · simp [verify,ha,hr,hc] at h
          have he := (same_spec a xs).mp hc
          have hm := ((ByteSource.complete_iff s b 0 xs).mp hr).2
          simpa [he] using hm
    · simp [verify,ha] at h
  · rintro ⟨ha,hm⟩
    have hl : a.data.toList.length ≤ b := by simpa using ha
    have hr := (ByteSource.complete_iff s b 0 a.data.toList).mpr ⟨hl,hm⟩
    have hc := (same_spec a a.data.toList).mpr rfl
    simp [verify,ha,hr,hc]

theorem different_iff (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (verify b a s).1 = .ok .different ↔
      a.size ≤ b ∧ ∃ bytes, bytes.length ≤ b ∧ ByteSource.Matches s 0 bytes ∧
        bytes ≠ a.data.toList := by
  constructor
  · intro h
    by_cases ha : a.size ≤ b
    · refine ⟨ha,?_⟩
      cases hr : (ByteSource.receive s b 0).result with
      | error e => simp [verify,ha,hr] at h
      | ok out => cases out with
        | limited => simp [verify,ha,hr] at h
        | complete bytes =>
          have hc : ¬ (same a bytes 0).1 = true := by
            intro hc
            simp [verify,ha,hr,hc] at h
          have he : bytes ≠ a.data.toList := fun he => hc ((same_spec a bytes).mpr he)
          obtain ⟨hl,hm⟩ := (ByteSource.complete_iff s b 0 bytes).mp hr
          exact ⟨bytes,hl,hm,he⟩
    · simp [verify,ha] at h
  · rintro ⟨ha,bytes,hl,hm,he⟩
    have hr := (ByteSource.complete_iff s b 0 bytes).mpr ⟨hl,hm⟩
    have hc : ¬ (same a bytes 0).1 = true := fun hc => he ((same_spec a bytes).mp hc)
    simp [verify,ha,hr,hc]

/-- Self-comparison certifies only self-consistency, not external acquisition. -/
theorem self_verified (b : ℕ) (a : ByteArray) :
    (verify b a (ByteBuffer.source a)).1 = .ok .verified ↔ a.size ≤ b := by
  rw [verified_iff]
  constructor
  · exact And.left
  · intro ha
    refine ⟨ha,?_⟩
    apply ((ByteSource.complete_iff (ByteBuffer.source a) a.size 0 a.data.toList).mp ?_).2
    simp [ByteBuffer.receive_exact]

theorem verify_bound (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (verify b a s).2 ≤ 9*b+11 := by
  obtain ⟨hr,hm⟩ := ByteSource.bounds s b 0
  by_cases ha : a.size ≤ b
  · cases h : (ByteSource.receive s b 0).result with
    | error e => simp [verify,ha,h]; omega
    | ok out => cases out with
      | limited => simp [verify,ha,h]; omega
      | complete xs =>
        have hl := ((ByteSource.complete_iff s b 0 xs).mp h).1
        have hc := same_bound a xs 0
        simp only [verify,ha,h,ite_true]
        omega
  · simp [verify,ha]

theorem stop_preserved (b : ℕ) (a : ByteArray) (s : ByteSource.Source)
    (ha : a.size ≤ b) (e : SourceStatus.Stop)
    (h : (ByteSource.receive s b 0).result = .error e) :
    verify b a s = (.error e, (ByteSource.receive s b 0).reads+4) := by
  have hm := (ByteSource.stop_origin s b 0 e h).2.2.2
  simp [verify,ha,h,hm,Nat.add_comm]
  omega

/-- Validation of a certified buffer gives exactly the source-based outcome.
This relates results, not the different cost models. -/
theorem restoration_agrees (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (s : ByteSource.Source)
    (h : (verify b a s).1 = .ok .verified) :
    (ByteBuffer.restore b n d ref xs a).1 = (ByteSource.restore b n d ref xs s).1 := by
  obtain ⟨ha,hm⟩ := (verified_iff b a s).mp h
  have hl : a.data.toList.length ≤ b := by simpa using ha
  have hr := (ByteSource.complete_iff s b 0 a.data.toList).mpr ⟨hl,hm⟩
  simp [ByteBuffer.finite_result,ha,ByteSource.restore,hr]

end Nullivance.Recognition.AcquisitionCheck
