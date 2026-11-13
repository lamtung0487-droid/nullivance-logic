import Nullivance.RecognitionDigitContactTest

namespace Nullivance.Recognition

/-- Construct the unique canonical digit row for a supplied clock and mark,
without assuming any digits or state imported from the caller. -/
def expectedContactRow (i : ℕ) (b : Bool) : ContactDigitRow :=
  let s := (i+1).bits
  let d := false :: s
  (d,selectCoordinateDigits (Nat.bits 1,Nat.bits 2) b s (allowanceInc s).1 d)

theorem expectedContactRow_spec (bits : ℕ → Bool) (i : ℕ) :
    expectedContactRow i (bits i) = contactObservationDigits bits i :=
  markedDigitRow_exact bits i

theorem expectedContactRow_decode (i : ℕ) (b : Bool) :
    (readContactDigits (expectedContactRow i b)).1 = b := by
  exact (congrArg (fun row => (readContactDigits row).1)
    (expectedContactRow_spec (fun _ => b) i)).trans
      (readContactDigits_exact (fun _ => b) i)

/-- The low digits nominate a mark but are not evidence that the row is valid.
Compare all three entire lists to the independently regenerated row. -/
def checkContactRow (i : ℕ) (row : ContactDigitRow) : Option Bool :=
  let b := (readContactDigits row).1
  if row = expectedContactRow i b then some b else none

theorem checkContactRow_iff (i : ℕ) (row : ContactDigitRow) (b : Bool) :
    checkContactRow i row = some b ↔ row = expectedContactRow i b := by
  constructor
  · simp only [checkContactRow]
    split
    · intro e; exact Option.some.inj e ▸ ‹row = _›
    · simp
  · rintro rfl
    simp [checkContactRow,expectedContactRow_decode]

/-- A particular external provider is an additional premise, not established
by membership in the family. -/
theorem checkContactRow_source (bits : ℕ → Bool) (i : ℕ) (row : ContactDigitRow) :
    checkContactRow i row = some (bits i) ↔ row = contactObservationDigits bits i := by
  rw [checkContactRow_iff,expectedContactRow_spec]

def encodeContactBlock (c : ℕ) : List Bool → List ContactDigitRow
  | [] => []
  | b :: bs => expectedContactRow c b :: encodeContactBlock (c+1) bs

/-- Validate all supplied rows, including rows following a positive report. -/
def checkContactBlock (c : ℕ) : List ContactDigitRow → Option (List Bool)
  | [] => some []
  | row :: rows => do
    let b ← checkContactRow c row
    let bs ← checkContactBlock (c+1) rows
    pure (b :: bs)

theorem checkContactBlock_iff (c : ℕ) (rows : List ContactDigitRow) (bs : List Bool) :
    checkContactBlock c rows = some bs ↔ rows = encodeContactBlock c bs := by
  induction rows generalizing c bs with
  | nil => cases bs <;> simp [checkContactBlock,encodeContactBlock]
  | cons row rows ih =>
    cases h : checkContactRow c row with
    | none =>
      cases bs with
      | nil => simp [checkContactBlock,h,encodeContactBlock]
      | cons b bs =>
        have hn : row ≠ expectedContactRow c b := by
          intro he; have := (checkContactRow_iff c row b).mpr he; simp_all
        simp [checkContactBlock,h,encodeContactBlock,hn]
    | some b =>
      have he := (checkContactRow_iff c row b).mp h
      cases ht : checkContactBlock (c+1) rows with
      | none =>
        cases bs with
        | nil => simp [checkContactBlock,h,ht,encodeContactBlock]
        | cons x xs =>
          have hn : rows ≠ encodeContactBlock (c+1) xs := by
            intro eq; have := (ih (c+1) xs).mpr eq; simp_all
          simp [checkContactBlock,h,ht,encodeContactBlock,hn]
      | some tail =>
        have hh := (ih (c+1) tail).mp ht
        cases bs with
        | nil => simp [checkContactBlock,h,ht,encodeContactBlock]
        | cons x xs =>
          simp [checkContactBlock,h,ht,encodeContactBlock]
          constructor
          · rintro ⟨rfl,rfl⟩; exact ⟨he,hh⟩
          · rintro ⟨hx,hxs⟩
            have h1 := (checkContactRow_iff c row x).mpr hx
            have h2 := (ih (c+1) xs).mpr hxs
            exact ⟨Option.some.inj (h.symm.trans h1),Option.some.inj (ht.symm.trans h2)⟩

theorem encodeContactBlock_stream (bits : ℕ → Bool) (c t : ℕ) :
    encodeContactBlock c ((List.range' c t).map bits) =
      (List.range' c t).map (contactObservationDigits bits) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => simp only [List.range'_succ,List.map_cons,encodeContactBlock,
      expectedContactRow_spec,ih]

theorem checkContactBlock_source (bits : ℕ → Bool) (c t : ℕ) (rows : List ContactDigitRow) :
    checkContactBlock c rows = some ((List.range' c t).map bits) ↔
      rows = (List.range' c t).map (contactObservationDigits bits) := by
  rw [checkContactBlock_iff,encodeContactBlock_stream]

theorem checkedContactBlock_scan (bits : ℕ → Bool) (t : ℕ) (rows : List ContactDigitRow)
    (h : checkContactBlock 0 rows = some ((List.range' 0 t).map bits)) :
    (scanContactDigits rows).1 = scanObservedContact (bitContact bits) (1/2) t := by
  rw [(checkContactBlock_source bits 0 t rows).mp h]
  exact scanContactDigits_exact bits 0 t

theorem validRow_not_provenance (i : ℕ) :
    checkContactRow i (expectedContactRow i true) = some true ∧
    expectedContactRow i true ≠ contactObservationDigits (fun _ => false) i := by
  refine ⟨(checkContactRow_iff _ _ _).mpr rfl,?_⟩
  intro h
  have e := congrArg (fun row => (readContactDigits row).1) h
  simp only [expectedContactRow_decode,readContactDigits_exact] at e
  exact Bool.noConfusion e

theorem contactBlock_import_regression :
    let good := expectedContactRow 0 true
    let bad : ContactDigitRow := (Nat.bits 4,Nat.bits 1,Nat.bits 3)
    (readContactDigits bad).1 = true ∧ checkContactRow 1 bad = none ∧
    (scanContactDigits [good,bad]).1 = some 0 ∧ checkContactBlock 0 [good,bad] = none ∧
    checkContactRow 1 good = none ∧ checkContactBlock 5 [] = some [] ∧
    checkContactBlock 0 [expectedContactRow 0 false,expectedContactRow 1 true] =
      some [false,true] := by decide +kernel

end Nullivance.Recognition
