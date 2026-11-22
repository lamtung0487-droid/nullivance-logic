import Nullivance.RecognitionByteTable
import Nullivance.RecognitionAlternativeBoxes

namespace Nullivance.Recognition.IntervalWire
open ByteTable TableHull TableImport FormulaBox PatternChecker

/-- Original file rows; low and high planes each have R endpoint rows. -/
def owner (r k : Nat) := if k < r then k else k-r
def plane (high : Bool) (r i : Nat) := if high then r+i else i

theorem owner_spec {r k : Nat} (h : k < 2*r) :
    owner r k < r ∧ (k = owner r k ∨ k = r+owner r k) := by
  unfold owner
  split <;> omega

abbrev raw (bs : Bytes) (r n : Nat) := table bs (2*r) n
abbrev point (bs : Bytes) (n k : Nat) := liftRow (row n (cells bs n k))

theorem source_endpoint (bs : Bytes) {r n} (i : Fin r) (j : Fin n) (high : Bool)
    (len : bs.size = 3+2*(2*r)*n) :
    let k := plane high r i
    ∃ (h₀ : offset n k j < bs.size) (h₁ : offset n k j + 1 < bs.size),
      row n (cells bs n k) j =
        ((bs[offset n k j]'h₀).toNat/(100:ℚ), (bs[offset n k j+1]'h₁).toNat/(100:ℚ)) := by
  dsimp only
  have hk : plane high r i < 2*r := by cases high <;> simp [plane] <;> omega
  obtain ⟨_,_,h₀,h₁,h⟩ := source_cell bs (2*r) n ⟨_,hk⟩ j len
  exact ⟨h₀,h₁,by simpa [row,j.isLt,table,cells] using h⟩

/-- Count all failures and comparisons, with no early exit. -/
def sweep (f : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | m+1 => let a := f m; let b := sweep f m; (a.1+b.1,a.2+b.2)

theorem sweep_zero (f m) : (sweep f m).1 = 0 ↔ ∀ i < m, (f i).1 = 0 := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    simp only [sweep,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨hm,hs⟩ i hi
      by_cases e : i = m
      · simpa [e] using hm
      · exact hs i (by omega)
    · exact fun h => ⟨h m (by omega),fun i hi => h i (by omega)⟩

theorem sweep_cost (f m c) (h : ∀ i < m, (f i).2 = c) : (sweep f m).2 = m*c := by
  induction m with
  | zero => simp [sweep]
  | succ m ih =>
    change (f m).2 + (sweep f m).2 = _
    rw [h m (by omega), ih (fun i hi => h i (by omega)),Nat.succ_mul,Nat.add_comm]

def compareAt (bs : Bytes) (a b : Nat) := if octet bs a ≤ octet bs b then 0 else 1
def orderScan (bs : Bytes) (r n : Nat) := sweep (fun i => sweep (fun j =>
  let k := offset n i j
  let l := offset n (r+i) j
  (compareAt bs k l + compareAt bs (k+1) (l+1),2)) n) r

theorem order_cost (bs r n) : (orderScan bs r n).2 = r*(n*2) := by
  apply sweep_cost
  intro i hi
  exact sweep_cost _ _ _ (by simp)

theorem order_iff (bs r n) : (orderScan bs r n).1 = 0 ↔
    ∀ i < r, Below (point bs n i) (point bs n (r+i)) := by
  simp only [orderScan,sweep_zero,Nat.add_eq_zero_iff,compareAt,ite_eq_left_iff,
    one_ne_zero,imp_false,not_not]
  constructor
  · intro h i hi j
    by_cases hj : j < n
    · simpa [point,liftRow,row,cells,hj,scalar,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)] using h i hi j hj
    · simp [point,liftRow,row,hj,zero]
  · intro h i hi j hj
    simpa [point,liftRow,row,cells,hj,scalar,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)] using h i hi j

def project (r : Nat) : Answer → Answer
  | .checked (.exactRows i j) => .checked (.exactRows (owner r i) (owner r j))
  | a => a

inductive Result where
  | shortHeader | badLength | badThreshold | inverted | decoded (a : Answer)
  deriving DecidableEq, Repr

def run (bs : Bytes) : Result × Nat :=
  if bs.size < 3 then (.shortHeader,1) else
  let r := octet bs 0
  let n := octet bs 1
  if bs.size ≠ 3+2*(2*r)*n then (.badLength,3) else
  let q := octet bs 2
  if q > 100 then (.badThreshold,4) else
  let s := orderScan bs r n
  if s.1 ≠ 0 then (.inverted,4+3*s.2) else
  let t := execute ((q : ℚ)/100) n (raw bs r n)
  (.decoded (project r t.1),bs.size+3*s.2+total t)

def Framed (bs : Bytes) := bs.size = 3+2*(2*octet bs 0)*octet bs 1 ∧ octet bs 2 ≤ 100

theorem framed_run (bs : Bytes) (h : Framed bs) :
    let r := octet bs 0; let n := octet bs 1
    let t := execute (scalar bs 2) n (raw bs r n)
    run bs = if (orderScan bs r n).1 = 0 then
      (.decoded (project r t.1),bs.size+3*(r*(n*2))+total t)
      else (.inverted,4+3*(r*(n*2))) := by
  dsimp only
  by_cases z : (orderScan bs (octet bs 0) (octet bs 1)).1 = 0 <;>
    simp [run,h.1,Nat.not_lt.mpr h.2,z,order_cost,scalar]

theorem decoded_origin {bs a} (h : (run bs).1 = .decoded a) :
    Framed bs ∧ (orderScan bs (octet bs 0) (octet bs 1)).1 = 0 ∧
    project (octet bs 0) (execute (scalar bs 2) (octet bs 1)
      (raw bs (octet bs 0) (octet bs 1))).1 = a := by
  by_cases len : bs.size = 3+2*(2*octet bs 0)*octet bs 1
  · by_cases cap : octet bs 2 ≤ 100
    · have hf : Framed bs := ⟨len,cap⟩
      rw [framed_run bs hf] at h
      split at h <;> simp_all
    · simp [run,len,Nat.lt_of_not_ge cap] at h
  · by_cases short : bs.size < 3 <;> simp [run,short,len] at h

end Nullivance.Recognition.IntervalWire
