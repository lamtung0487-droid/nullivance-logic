import Nullivance.RecognitionDigitRowContract

namespace Nullivance.Recognition.DigitImportCost

/-- Count Boolean head comparisons, charging a mismatch but not a list-tag test. -/
def cmp : List Bool → List Bool → Bool × ℕ
  | [], [] => (true,0)
  | x::xs, y::ys =>
    if x = y then
      let t := cmp xs ys
      (t.1,t.2+1)
    else (false,1)
  | _, _ => (false,0)

theorem cmp_spec (xs ys : List Bool) :
    (cmp xs ys).1 = decide (xs = ys) ∧ (cmp xs ys).2 ≤ xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [cmp]
  | cons x xs ih =>
    cases ys with
    | nil => simp [cmp]
    | cons y ys =>
      obtain ⟨hs,hb⟩ := ih ys
      by_cases h : x = y <;> simp_all [cmp]

theorem cmp_self (xs : List Bool) : cmp xs xs = (true,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cmp,ih]

def width (x : ContactDigitRow) := x.1.length + x.2.1.length + x.2.2.length

/-- Short-circuit across fields in the fixed order allowance, numerator, denominator. -/
def fields (x y : ContactDigitRow) : Bool × ℕ :=
  let a := cmp x.1 y.1
  if a.1 then
    let b := cmp x.2.1 y.2.1
    if b.1 then
      let d := cmp x.2.2 y.2.2
      (d.1,a.2+b.2+d.2)
    else (false,a.2+b.2)
  else (false,a.2)

theorem fields_spec (x y : ContactDigitRow) :
    (fields x y).1 = decide (x = y) ∧ (fields x y).2 ≤ width x := by
  obtain ⟨a,b⟩ := cmp_spec x.1 y.1
  obtain ⟨c,d⟩ := cmp_spec x.2.1 y.2.1
  obtain ⟨e,f⟩ := cmp_spec x.2.2 y.2.2
  rcases x with ⟨x,xx,xxx⟩
  rcases y with ⟨y,yy,yyy⟩
  simp only [fields,width] at *
  by_cases h : x = y <;> by_cases i : xx = yy <;>
    simp_all <;> omega

theorem fields_self (x : ContactDigitRow) : fields x x = (true,width x) := by
  simp [fields,width,cmp_self]

/-- Unit: inspection of an incoming digit (once per comparison, plus nomination reads).
Expected-row generation, list tags and all trusted-side work are outside this metric. -/
def row (c : ℕ) (x : ContactDigitRow) : Option Bool × ℕ :=
  let p := readContactDigits x
  let q := fields x (expectedContactRow c p.1)
  (if q.1 then some p.1 else none,p.2+q.2)

def budget (x : ContactDigitRow) := (readContactDigits x).2 + width x

theorem row_spec (c : ℕ) (x : ContactDigitRow) :
    (row c x).1 = checkContactRow c x ∧ (row c x).2 ≤ budget x := by
  obtain ⟨h,b⟩ := fields_spec x (expectedContactRow c (readContactDigits x).1)
  simp [row,checkContactRow,budget,h,b]

theorem row_canonical (c : ℕ) (b : Bool) :
    row c (expectedContactRow c b) = (some b,budget (expectedContactRow c b)) := by
  simp [row,budget,expectedContactRow_decode,fields_self]

def block (c : ℕ) : List ContactDigitRow → Option (List Bool) × ℕ
  | [] => (some [],0)
  | x::xs =>
    let r := row c x
    match r.1 with
    | none => (none,r.2)
    | some b =>
      let t := block (c+1) xs
      (t.1.map (b::·),r.2+t.2)

theorem block_spec (c : ℕ) (xs : List ContactDigitRow) :
    (block c xs).1 = checkContactBlock c xs ∧ (block c xs).2 ≤ (xs.map budget).sum := by
  induction xs generalizing c with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨h,b⟩ := row_spec c x
    obtain ⟨e,f⟩ := ih (c+1)
    cases hr : (row c x).1 with
    | none => simp [block,checkContactBlock,hr,← h]; omega
    | some v =>
      cases ht : checkContactBlock (c+1) xs <;>
        simp [block,checkContactBlock,hr,← h,e,ht] <;> omega

theorem block_canonical (c : ℕ) (bs : List Bool) :
    block c (encodeContactBlock c bs) =
      (some bs,((encodeContactBlock c bs).map budget).sum) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [encodeContactBlock,block,row_canonical,ih]

theorem block_linear (c : ℕ) (xs : List ContactDigitRow) :
    (block c xs).2 ≤ (xs.map width).sum + 2*xs.length := by
  refine (block_spec c xs).2.trans ?_
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := readContactDigits_bound x
    simp only [List.map_cons,List.sum_cons,List.length_cons,budget] at *
    omega

/-- A rejected head incurs no charge for any suffix, however long. -/
theorem rejected_head (c : ℕ) (x : ContactDigitRow) (xs : List ContactDigitRow)
    (h : checkContactRow c x = none) : block c (x::xs) = (none,(row c x).2) := by
  simp [block,(row_spec c x).1,h]

/-- The additive two reads per row are attained on every all-unmarked interval. -/
theorem allFalse_sharp (c n : ℕ) :
    let xs := encodeContactBlock c (List.replicate n false)
    (block c xs).2 = (xs.map width).sum + 2*n := by
  simp only [block_canonical]
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,encodeContactBlock,List.map_cons,List.sum_cons]
    have hr : (readContactDigits (expectedContactRow c false)).2 = 2 := rfl
    simp only [budget,hr] at *
    specialize ih (c+1)
    omega

end Nullivance.Recognition.DigitImportCost
