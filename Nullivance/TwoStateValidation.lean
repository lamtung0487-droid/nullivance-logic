import Nullivance.RecognitionCompatibleSet
open Nullivance.Syntax Nullivance.Continuous Nullivance.Semantics Nullivance.Recognition.FormulaBox
namespace TwoStateValidation
private def pick (i : Bool) (x y : ℝ) := if i then y else x
private theorem selectors (φ : Formula) : ∃ i j : Bool, ∀ x y : ℝ, x ≤ y →
    evalC (fun _ => (x,y)) φ = (pick i x y, pick j x y) := by
  induction φ with
  | atom a => exact ⟨false,true,fun _ _ _ => rfl⟩
  | neg p ih =>
    obtain ⟨i,j,h⟩ := ih
    exact ⟨j,i,fun x y hxy => by simp [evalC,h x y hxy,neg2]⟩
  | conj p q hp hq | disj p q hp hq | oplus p q hp hq =>
    obtain ⟨i,j,h⟩ := hp
    obtain ⟨k,m,h'⟩ := hq
    first
    | refine ⟨i && k,j || m,?_⟩
      intro x y hxy
      cases i <;> cases j <;> cases k <;> cases m <;> simp [evalC,h x y hxy,h' x y hxy,conj2,pick,min_eq_left hxy,min_eq_right hxy,max_eq_right hxy,max_eq_left hxy]
      done
    | refine ⟨i || k,j && m,?_⟩
      intro x y hxy
      cases i <;> cases j <;> cases k <;> cases m <;> simp [evalC,h x y hxy,h' x y hxy,disj2,pick,min_eq_left hxy,min_eq_right hxy,max_eq_right hxy,max_eq_left hxy]
      done
    | refine ⟨i && k,j && m,?_⟩
      intro x y hxy
      cases i <;> cases j <;> cases k <;> cases m <;> simp [evalC,h x y hxy,h' x y hxy,oplus2,pick,min_eq_left hxy,min_eq_right hxy]
abbrev v (x y : ℝ) : Valuation := fun _ => (x,y)
theorem exact_pair (φ : Formula) (s : Sign) (τ : ℝ) :
    (Holds τ s (evalC (v 0 1) φ) ∧ Holds τ s (evalC (v (1/4) (3/4)) φ)) ↔
      Holds τ s (evalC (match s with
        | .Tpos | .Fpos => v 0 (3/4)
        | .Tneg | .Fneg => v (1/4) 1) φ) := by
  obtain ⟨i,j,h⟩ := selectors φ
  cases s <;> cases i <;> cases j <;>
    simp only [h _ _ (show (0:ℝ) ≤ 1 by norm_num),h _ _ (show (1/4:ℝ) ≤ 3/4 by norm_num),
      h _ _ (show (0:ℝ) ≤ 3/4 by norm_num),h _ _ (show (1/4:ℝ) ≤ 1 by norm_num),pick,Holds,Bool.false_eq_true,if_false,if_true] <;> constructor <;> intro hh
  all_goals first | exact hh.1 | exact hh.2 | constructor <;> linarith

example : ((0,3/4) : ℝ × ℝ) ∉ ({(0,1),(1/4,3/4)} : Set _) ∧
    ((1/4,1) : ℝ × ℝ) ∉ ({(0,1),(1/4,3/4)} : Set _) := by norm_num [Prod.ext_iff]
#print axioms exact_pair
end TwoStateValidation
