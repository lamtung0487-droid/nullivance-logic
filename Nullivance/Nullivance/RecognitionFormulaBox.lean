import Nullivance.Continuous
import Mathlib.Tactic

namespace Nullivance.Recognition.FormulaBox
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous

abbrev Valuation := Nat → TruthObj
def Below (v w : Valuation) : Prop := ∀ a, (v a).1 ≤ (w a).1 ∧ (v a).2 ≤ (w a).2

theorem eval_mono (v w : Valuation) (h : Below v w) (φ : Formula) :
    (evalC v φ).1 ≤ (evalC w φ).1 ∧ (evalC v φ).2 ≤ (evalC w φ).2 := by
  induction φ with
  | atom a => exact h a
  | neg φ ih => exact ⟨ih.2,ih.1⟩
  | conj φ ψ ih jh => exact ⟨min_le_min ih.1 jh.1,max_le_max ih.2 jh.2⟩
  | disj φ ψ ih jh => exact ⟨max_le_max ih.1 jh.1,min_le_min ih.2 jh.2⟩
  | oplus φ ψ ih jh => exact ⟨min_le_min ih.1 jh.1,min_le_min ih.2 jh.2⟩

/-- Feasible rectangular evidence. Both endpoint valuations are possible worlds.
No relation between atom coordinates beyond their intervals is imposed. -/
structure Box where
  lower : Valuation
  upper : Valuation
  lower_mem : ∀ a, InSquare (lower a)
  upper_mem : ∀ a, InSquare (upper a)
  ordered : Below lower upper

def Fits (b : Box) (v : Valuation) : Prop := Below b.lower v ∧ Below v b.upper

theorem lower_fits (b : Box) : Fits b b.lower :=
  ⟨fun _ => ⟨le_refl _,le_refl _⟩,b.ordered⟩
theorem upper_fits (b : Box) : Fits b b.upper :=
  ⟨b.ordered,fun _ => ⟨le_refl _,le_refl _⟩⟩
theorem fits_square (b : Box) (v : Valuation) (h : Fits b v) (a : Nat) : InSquare (v a) :=
  ⟨⟨le_trans (b.lower_mem a).1.1 (h.1 a).1,le_trans (h.2 a).1 (b.upper_mem a).1.2⟩,
   ⟨le_trans (b.lower_mem a).2.1 (h.1 a).2,le_trans (h.2 a).2 (b.upper_mem a).2.2⟩⟩

def Holds (τ : ℝ) (s : Sign) (p : TruthObj) : Prop := match s with
  | .Tpos => τ ≤ p.1
  | .Tneg => p.1 < τ
  | .Fpos => τ ≤ p.2
  | .Fneg => p.2 < τ

def Certifies (b : Box) (τ : ℝ) (s : Sign) (φ : Formula) : Prop :=
  ∀ v, Fits b v → Holds τ s (evalC v φ)

def endpoint (b : Box) (s : Sign) : Valuation := match s with
  | .Tpos | .Fpos => b.lower
  | .Tneg | .Fneg => b.upper

/-- Exact characterization for ALL four signs, including negation and consensus. -/
theorem certifies_iff (b : Box) (τ : ℝ) (s : Sign) (φ : Formula) :
    Certifies b τ s φ ↔ Holds τ s (evalC (endpoint b s) φ) := by
  cases s with
  | Tpos =>
    constructor
    · intro h; exact h b.lower (lower_fits b)
    · intro h v hv; exact le_trans h (eval_mono _ _ hv.1 φ).1
  | Fpos =>
    constructor
    · intro h; exact h b.lower (lower_fits b)
    · intro h v hv; exact le_trans h (eval_mono _ _ hv.1 φ).2
  | Tneg =>
    constructor
    · intro h; exact h b.upper (upper_fits b)
    · intro h v hv; exact lt_of_le_of_lt (eval_mono _ _ hv.2 φ).1 h
  | Fneg =>
    constructor
    · intro h; exact h b.upper (upper_fits b)
    · intro h v hv; exact lt_of_le_of_lt (eval_mono _ _ hv.2 φ).2 h

theorem failed_endpoint_witness (b : Box) (τ : ℝ) (s : Sign) (φ : Formula)
    (h : ¬ Holds τ s (evalC (endpoint b s) φ)) :
    ∃ v, Fits b v ∧ ¬ Holds τ s (evalC v φ) := by
  refine ⟨endpoint b s,?_,h⟩
  cases s <;> first | exact lower_fits b | exact upper_fits b

theorem certificate_sound (b : Box) (τ : ℝ) (s : Sign) (φ : Formula)
    (v : Valuation) (hv : Fits b v) (hc : Certifies b τ s φ) : Holds τ s (evalC v φ) := hc v hv

theorem refinement (b c : Box) (h : ∀ v, Fits c v → Fits b v)
    (τ : ℝ) (s : Sign) (φ : Formula) (hc : Certifies b τ s φ) : Certifies c τ s φ :=
  fun v hv => hc v (h v hv)

/-- Monotone scalar transformations commute with finite formula evaluation.
The current propositional syntax has no truth constants. -/
theorem eval_map (h : ℝ → ℝ) (hm : Monotone h) (v : Valuation) (φ : Formula) :
    evalC (fun a => (h (v a).1,h (v a).2)) φ =
      (h (evalC v φ).1,h (evalC v φ).2) := by
  induction φ with
  | atom a => rfl
  | neg φ ih => simp [evalC,ih,neg2]
  | conj φ ψ ih jh => simp [evalC,ih,jh,conj2,hm.map_min,hm.map_max]
  | disj φ ψ ih jh => simp [evalC,ih,jh,disj2,hm.map_min,hm.map_max]
  | oplus φ ψ ih jh => simp [evalC,ih,jh,oplus2,hm.map_min]

open Filter in
theorem eval_tendsto (v : ℕ → Valuation) (x : Valuation)
    (h : ∀ a, Tendsto (fun n => (v n a).1) atTop (nhds (x a).1) ∧
      Tendsto (fun n => (v n a).2) atTop (nhds (x a).2)) (φ : Formula) :
    Tendsto (fun n => (evalC (v n) φ).1) atTop (nhds (evalC x φ).1) ∧
    Tendsto (fun n => (evalC (v n) φ).2) atTop (nhds (evalC x φ).2) := by
  induction φ with
  | atom a => exact h a
  | neg φ ih => exact ⟨ih.2,ih.1⟩
  | conj φ ψ ih jh => exact ⟨ih.1.min jh.1,ih.2.max jh.2⟩
  | disj φ ψ ih jh => exact ⟨ih.1.max jh.1,ih.2.min jh.2⟩
  | oplus φ ψ ih jh => exact ⟨ih.1.min jh.1,ih.2.min jh.2⟩

def StrictHolds (τ : ℝ) (s : Sign) (p : TruthObj) : Prop := match s with
  | .Tpos => τ < p.1
  | .Tneg => p.1 < τ
  | .Fpos => τ < p.2
  | .Fneg => p.2 < τ

open Filter in
/-- Coordinatewise convergence suffices for each finite formula; no rate or
uniform convergence over infinitely many atoms is assumed. -/
theorem eventually_certifies (b : ℕ → Box) (x : Valuation) (τ : ℝ) (s : Sign) (φ : Formula)
    (h : ∀ a, Tendsto (fun n => (endpoint (b n) s a).1) atTop (nhds (x a).1) ∧
      Tendsto (fun n => (endpoint (b n) s a).2) atTop (nhds (x a).2))
    (hs : StrictHolds τ s (evalC x φ)) : ∀ᶠ n in atTop, Certifies (b n) τ s φ := by
  have hh := eval_tendsto (fun n => endpoint (b n) s) x h φ
  cases s with
  | Tpos =>
    filter_upwards [hh.1.eventually_const_lt hs] with n hn
    exact (certifies_iff _ _ _ _).mpr hn.le
  | Fpos =>
    filter_upwards [hh.2.eventually_const_lt hs] with n hn
    exact (certifies_iff _ _ _ _).mpr hn.le
  | Tneg =>
    filter_upwards [hh.1.eventually_lt_const hs] with n hn
    exact (certifies_iff _ _ _ _).mpr hn
  | Fneg =>
    filter_upwards [hh.2.eventually_lt_const hs] with n hn
    exact (certifies_iff _ _ _ _).mpr hn

end Nullivance.Recognition.FormulaBox
