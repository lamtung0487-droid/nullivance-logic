import Nullivance.RecognitionTableImport

namespace Nullivance.Recognition.ByteTable
open TableHull TableImport

/-- In-memory octets, with no filesystem assumption. Header: R, n, threshold.
Payload: row-major truth/falsity pairs, all scalars in units of 1/100. -/
abbrev Bytes := Array UInt8
def octet (bs : Bytes) (k : Nat) : Nat := (bs[k]?.getD 0).toNat
def scalar (bs : Bytes) (k : Nat) : ℚ := (octet bs k : ℚ) / 100

/-- Kernel-checked finite word-size bound on normalized rational components,
including bytes later rejected by the domain check. Not an execution-time bound. -/
private theorem grid_bound (b : Fin 256) :
    ((b.val : ℚ)/100).num.natAbs ≤ 255 ∧ ((b.val : ℚ)/100).den ≤ 100 := by
  have e : (b.val : ℚ)/100 = mkRat (b.val : ℤ) 100 := by simp [Rat.mkRat_eq_div]
  rw [e,Rat.num_mkRat,Rat.den_mkRat]
  simp only [OfNat.ofNat_ne_zero,if_false,Int.natAbs_natCast,← Int.natCast_ediv]
  exact ⟨(Nat.div_le_self ..).trans (by omega),Nat.div_le_self ..⟩

theorem scalar_size (bs : Bytes) (k : Nat) :
    (scalar bs k).num.natAbs ≤ 255 ∧ (scalar bs k).den ≤ 100 :=
  grid_bound (bs[k]?.getD 0).toFin

def offset (n i j : Nat) := 3 + 2*(i*n+j)
def cells (bs : Bytes) (n i : Nat) : Raw := Array.ofFn fun j : Fin n =>
  (scalar bs (offset n i j), scalar bs (offset n i j + 1))
def table (bs : Bytes) (r n : Nat) : List Raw := List.ofFn fun i : Fin r => cells bs n i

theorem table_shape (bs r n) : (table bs r n).length = r ∧ Rect n (table bs r n) := by
  constructor
  · simp [table]
  · intro a ha
    simp [table] at ha
    obtain ⟨i,rfl⟩ := ha
    simp [cells]

theorem payload_offsets {r n i j : Nat} (hi : i < r) (hj : j < n) :
    3 ≤ offset n i j ∧ offset n i j + 1 < 3+2*r*n := by
  have h : (i+1)*n ≤ r*n := Nat.mul_le_mul_right n hi
  rw [Nat.add_mul,one_mul] at h
  simp only [offset, Nat.mul_assoc]
  omega

/-- Even for duplicate rows, the index denotes bytes of THIS occurrence. -/
theorem source_cell (bs : Bytes) (r n : Nat) (i : Fin r) (j : Fin n)
    (sz : bs.size = 3+2*r*n) :
    ∃ (hr : i.val < (table bs r n).length)
      (hc : j.val < ((table bs r n)[i.val]'hr).size)
      (h₀ : offset n i j < bs.size) (h₁ : offset n i j + 1 < bs.size),
      (((table bs r n)[i.val]'hr)[j.val]'hc) =
        ((bs[offset n i j]'h₀).toNat / (100:ℚ),
         (bs[offset n i j + 1]'h₁).toNat / (100:ℚ)) := by
  have h₁ := (payload_offsets i.isLt j.isLt).2
  rw [← sz] at h₁
  have h₀ : offset n i j < bs.size := by omega
  refine ⟨by simp [table],by simp [table,cells],h₀,h₁,?_⟩
  simp [table,cells,scalar,octet,h₀,h₁]

inductive Result where
  | shortHeader | badLength | badThreshold | decoded (a : Answer)
  deriving Repr, DecidableEq

/-- Checks length before allocating rows. Cost = inspected source octets +
one tag on a format error, or + DR-0191 logical cost after successful framing. -/
def run (bs : Bytes) : Result × Nat :=
  if bs.size < 3 then (.shortHeader,1) else
  let r := octet bs 0
  let n := octet bs 1
  if bs.size ≠ 3+2*r*n then (.badLength,3) else
  let q := octet bs 2
  if q > 100 then (.badThreshold,4) else
  let v := execute ((q : ℚ) / 100) n (table bs r n)
  (.decoded v.1,3+2*r*n+total v)

/-- Length agrees exactly; neither missing nor trailing octets are accepted. -/
def Framed (bs : Bytes) := 3 ≤ bs.size ∧ bs.size = 3+2*(octet bs 0)*(octet bs 1) ∧
  octet bs 2 ≤ 100

theorem decoded_iff (bs : Bytes) (a : Answer) :
    (run bs).1 = .decoded a ↔ Framed bs ∧
      (execute (scalar bs 2) (octet bs 1) (table bs (octet bs 0) (octet bs 1))).1 = a := by
  by_cases h : bs.size < 3
  · simp [run,Framed,h,Nat.not_le.mpr h]
  by_cases len : bs.size = 3+2*(octet bs 0)*(octet bs 1)
  · by_cases cap : octet bs 2 ≤ 100
    · simp [run,Framed,len,cap,Nat.not_lt.mpr cap,scalar]
    · simp [run,Framed,len,cap,Nat.lt_of_not_ge cap]
  · simp [run,Framed,h,len]

theorem decoded_spec {bs a} (h : (run bs).1 = .decoded a) :
    Spec (scalar bs 2) (octet bs 1) (table bs (octet bs 0) (octet bs 1)) a := by
  rw [← ((decoded_iff bs a).1 h).2]
  exact execute_spec ..

theorem cost_framed {bs} (h : Framed bs) :
    (run bs).2 = bs.size + total (execute (scalar bs 2) (octet bs 1)
      (table bs (octet bs 0) (octet bs 1))) := by
  simp [run,scalar,h.2.1,Nat.not_lt.mpr h.2.2]

theorem cost_rejections (bs : Bytes) :
    (bs.size < 3 → run bs = (.shortHeader,1)) ∧
    (3 ≤ bs.size → bs.size ≠ 3+2*(octet bs 0)*(octet bs 1) → run bs = (.badLength,3)) ∧
    (3 ≤ bs.size → bs.size = 3+2*(octet bs 0)*(octet bs 1) → 100 < octet bs 2 →
      run bs = (.badThreshold,4)) := by
  refine ⟨fun h => by simp [run,h], fun h h' => by simp [run,Nat.not_lt.mpr h,h'],
    fun _ h' h'' => by simp [run,h',h'']⟩

end Nullivance.Recognition.ByteTable
