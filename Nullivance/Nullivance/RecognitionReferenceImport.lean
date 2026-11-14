import Nullivance.RecognitionSeededImport

namespace Nullivance.Recognition.ReferenceImport

inductive Verdict where
  | invalid
  | mismatch
  | matched
  deriving DecidableEq, Repr

structure Result where
  validation : SeededImport.Result
  verdict : Verdict
  comparisons : ℕ
  deriving DecidableEq, Repr

/-- Validate once before comparing recovered marks to the supplied independent
reference. An invalid suffix cannot be hidden by an earlier matching mark.
One comparison charges one pair of Boolean heads, not two digit reads. -/
def check (seed : List Bool) (xs : List ContactDigitRow) (ref : List Bool) : Result :=
  let r := SeededImport.run seed xs
  match r.answer with
  | none => ⟨r,.invalid,0⟩
  | some bs =>
    let p := DigitImportCost.cmp bs ref
    ⟨r,if p.1 then .matched else .mismatch,p.2⟩

theorem validation_preserved (seed : List Bool) (xs : List ContactDigitRow) (ref : List Bool) :
    (check seed xs ref).validation = SeededImport.run seed xs := by
  unfold check
  dsimp only
  split <;> rfl

theorem matched_iff (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (check (c+1).bits xs ref).verdict = .matched ↔ xs = encodeContactBlock c ref := by
  rw [← SeededImport.accepts]
  unfold check
  dsimp only
  cases h : (SeededImport.run (c+1).bits xs).answer with
  | none => simp
  | some bs =>
    dsimp only
    rw [(DigitImportCost.cmp_spec bs ref).1]
    by_cases e : bs = ref <;> simp [e]

theorem invalid_iff (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (check (c+1).bits xs ref).verdict = .invalid ↔ checkContactBlock c xs = none := by
  have h := congrArg Prod.fst (SeededImport.reference c xs)
  dsimp only at h
  rw [(DigitImportCost.block_spec c xs).1] at h
  rw [← h]
  unfold check
  dsimp only
  cases e : (SeededImport.run (c+1).bits xs).answer with
  | none => simp
  | some bs =>
    dsimp only
    cases hc : (DigitImportCost.cmp bs ref).1 <;> simp

theorem mismatch_iff (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (check (c+1).bits xs ref).verdict = .mismatch ↔
      ∃ bs, xs = encodeContactBlock c bs ∧ bs ≠ ref := by
  simp only [← SeededImport.accepts]
  unfold check
  dsimp only
  cases h : (SeededImport.run (c+1).bits xs).answer with
  | none => simp
  | some bs =>
    dsimp only
    rw [(DigitImportCost.cmp_spec bs ref).1]
    by_cases e : bs = ref <;> simp [e]

/-- Exact matching with a particular finite interval, conditional on the reference
really being the indicated source projection. No provenance oracle is introduced. -/
theorem source_iff (bits : ℕ → Bool) (c n : ℕ) (xs : List ContactDigitRow) :
    (check (c+1).bits xs ((List.range' c n).map bits)).verdict = .matched ↔
      xs = (List.range' c n).map (contactObservationDigits bits) := by
  rw [matched_iff,encodeContactBlock_stream]

theorem comparisons_bound (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (check (c+1).bits xs ref).comparisons ≤ xs.length := by
  unfold check
  dsimp only
  cases h : (SeededImport.run (c+1).bits xs).answer with
  | none => exact Nat.zero_le _
  | some bs =>
    have he := (SeededImport.accepts c xs bs).mp h
    have hl : xs.length = bs.length := by rw [he,SeededImport.encode_length]
    exact (DigitImportCost.cmp_spec bs ref).2.trans (Nat.le_of_eq hl.symm)

theorem matched_comparisons (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool)
    (h : (check (c+1).bits xs ref).verdict = .matched) :
    (check (c+1).bits xs ref).comparisons = xs.length := by
  have he := (matched_iff c xs ref).mp h
  have ha := (SeededImport.accepts c xs ref).mpr he
  simp only [check,ha,DigitImportCost.cmp_self]
  rw [he,SeededImport.encode_length]

/-- Unit-weight sum of the two earlier metrics and Boolean-pair comparisons.
Excluded operations from DR-0163, and acquiring the reference, remain excluded. -/
def charged (r : Result) := r.validation.built+r.validation.reads+r.comparisons

theorem zero_bound (xs : List ContactDigitRow) (ref : List Bool) :
    charged (check [true] xs ref) ≤ (xs.map DigitImportCost.width).sum+6*xs.length := by
  have h := (SeededImport.zero_bound xs).2.2.2
  have b := comparisons_bound 0 xs ref
  change (check [true] xs ref).comparisons ≤ xs.length at b
  unfold charged
  rw [validation_preserved]
  omega

theorem sharp (k : ℕ) :
    let n := 2^k-1
    let bs := List.replicate n false
    let xs := encodeContactBlock 0 bs
    charged (check [true] xs bs) = (xs.map DigitImportCost.width).sum+6*n := by
  dsimp only
  let n := 2^k-1
  let bs := List.replicate n false
  let xs := encodeContactBlock 0 bs
  have he : (check [true] xs bs).verdict = .matched := (matched_iff 0 xs bs).mpr rfl
  have hc := matched_comparisons 0 xs bs he
  change (check [true] xs bs).comparisons = xs.length at hc
  have hl : xs.length = n := by simp [xs,bs,SeededImport.encode_length]
  have hs := SeededImport.sharp k
  change (SeededImport.run [true] xs).built+(SeededImport.run [true] xs).reads =
    (xs.map DigitImportCost.width).sum+5*n at hs
  change charged (check [true] xs bs) = (xs.map DigitImportCost.width).sum+6*n
  unfold charged
  rw [validation_preserved]
  omega

/-- Matching a supplied reference does not establish that it is the real source. -/
theorem matched_not_authentication (c : ℕ) :
    (check (c+1).bits [expectedContactRow c true] [true]).verdict = .matched ∧
    [expectedContactRow c true] ≠ [contactObservationDigits (fun _ => false) c] := by
  refine ⟨(matched_iff c _ _).mpr rfl,?_⟩
  intro h
  exact (validRow_not_provenance c).2 (List.cons.inj h).1

end Nullivance.Recognition.ReferenceImport
