import Nullivance.RecognitionIntervalVerdict

namespace Nullivance.Recognition.IntervalWire
open Nullivance.Continuous TableHull TableImport FormulaBox PatternChecker ByteTable

/-- Independent byte-level domain predicate, covering BOTH planes and channels. -/
def InRange (bs : Bytes) (r n : Nat) := ∀ k < 2*r, ∀ j < n,
  octet bs (offset n k j) ≤ 100 ∧ octet bs (offset n k j+1) ≤ 100

theorem good_iff (bs r n) : Good n (raw bs r n) ↔ InRange bs r n := by
  have nonneg (x : Nat) : (0:ℝ) ≤ (x:ℝ)/100 := by positivity
  constructor
  · intro h k hk j hj
    have hm : cells bs n k ∈ raw bs r n := List.mem_ofFn.mpr ⟨⟨k,hk⟩,rfl⟩
    have hh := h _ hm j
    simpa [InSquare,InUnit,liftRow,row,cells,hj,scalar,nonneg,div_le_iff₀ (by norm_num : (0:ℝ)<100)]
      using hh
  · intro h x hx j
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
    by_cases hj : j < n
    · simpa [InSquare,InUnit,liftRow,row,cells,hj,scalar,nonneg,div_le_iff₀ (by norm_num : (0:ℝ)<100)]
        using h k k.isLt j hj
    · simp [InSquare,InUnit,liftRow,row,hj,zero]

def Legal (bs : Bytes) :=
  let r := octet bs 0; let n := octet bs 1
  IntervalWire.Framed bs ∧ 0 < r ∧ InRange bs r n ∧
    ∀ i < r, Below (point bs n i) (point bs n (r+i))

/-- Exact acceptance, not merely conditional safety of a returned verdict. -/
theorem accepts_iff (bs : Bytes) : (∃ v, (IntervalWire.run bs).1 = .decoded (.checked v)) ↔ Legal bs := by
  let r := octet bs 0
  let n := octet bs 1
  let rs := raw bs r n
  let q := scalar bs 2
  have rect : Rect n rs := (table_shape ..).2
  have len : rs.length = 2*r := (table_shape ..).1
  constructor
  · rintro ⟨v,out⟩
    obtain ⟨hf,scan,orig⟩ := decoded_origin out
    obtain ⟨_,_,hr,_,_,_,_⟩ := checked_spec out
    refine ⟨hf,hr,(good_iff ..).1 ?_,(order_iff ..).1 scan⟩
    have sp := execute_spec q n rs
    change project r (execute q n rs).1 = .checked v at orig
    generalize hh : (execute q n rs).1 = a at orig sp
    cases a with
    | empty | badWidth | badValue => simp [project] at orig
    | checked z =>
      obtain ⟨_,_,b,hb,_,_⟩ := sp
      intro x hx j
      exact fits_square b _ (hb _ ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩) j
  · rintro ⟨hf,hr,range,order⟩
    have good := (good_iff ..).2 range
    rw [framed_run bs hf,if_pos ((order_iff ..).2 order)]
    change ∃ v, Result.decoded (project r (execute q n rs).1) = .decoded (.checked v)
    have sp := execute_spec q n rs
    generalize hh : (execute q n rs).1 = a at sp ⊢
    cases a with
    | empty => change rs = [] at sp; rw [sp] at len; simp [r] at len; omega
    | badWidth => exact (sp rect).elim
    | badValue => exact (sp.2 good).elim
    | checked z => cases z <;> exact ⟨_,rfl⟩

theorem legal_bound (bs : Bytes) (h : Legal bs) :
    let r := octet bs 0; let n := octet bs 1
    (IntervalWire.run bs).2 ≤ 2*r+38*n*r+18*n+6 := by
  obtain ⟨hf,hr,hg,ho⟩ := h
  rw [framed_run bs hf,if_pos ((order_iff ..).2 ho)]
  let r := octet bs 0
  let n := octet bs 1
  let rs := raw bs r n
  have hw := (table_shape bs (2*r) n).2
  have gg := (good_iff ..).2 hg
  have len : rs.length = 2*r := (table_shape ..).1
  change bs.size + 3*(r*(n*2)) + total (execute (scalar bs 2) n rs) ≤ _
  change Rect n rs at hw
  change Good n rs at gg
  cases e : rs with
  | nil => rw [e] at len; simp [r] at len; omega
  | cons f tail =>
    rw [e] at hw gg len
    have b := total_bound (scalar bs 2) n f tail hw gg
    simp only [List.length_cons] at len
    rw [len] at b
    have L : bs.size = 3+2*(2*r)*n := hf.1
    change _ ≤ 2*r+38*n*r+18*n+6
    rw [L]
    calc
      _ ≤ _ := Nat.add_le_add_left b _
      _ = _ := by ring

end Nullivance.Recognition.IntervalWire
