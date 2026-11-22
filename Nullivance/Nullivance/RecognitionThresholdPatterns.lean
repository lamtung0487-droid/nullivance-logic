import Nullivance.RecognitionCompatibleSet

namespace Nullivance.Recognition.ThresholdPatterns
open Nullivance.Syntax Nullivance.Continuous Nullivance.Semantics FormulaBox

def Uses (A : List Nat) : Formula → Prop
  | .atom a => a ∈ A
  | .neg p => Uses A p
  | .conj p q | .disj p q | .oplus p q => Uses A p ∧ Uses A q

abbrev Lit := Nat × Bool
def lits (A : List Nat) : List Lit := A.flatMap fun a => [(a,false),(a,true)]
theorem mem_lits (A : List Nat) (l : Lit) : l ∈ lits A ↔ l.1 ∈ A := by
  obtain ⟨a,b⟩ := l
  cases b <;> simp [lits]

def literal (l : Lit) : Formula := if l.2 then .neg (.atom l.1) else .atom l.1
def val (v : Valuation) (l : Lit) := (evalC v (literal l)).1
def Match (τ : ℝ) (A : List Nat) (v e : Valuation) :=
  ∀ l ∈ lits A, (τ ≤ val v l ↔ τ ≤ val e l)

def Exact (τ : ℝ) (A : List Nat) (C : Set Valuation) (b : Box) :=
  ∀ φ, Uses A φ → ∀ s, (∀ v ∈ C, Holds τ s (evalC v φ)) ↔ Certifies b τ s φ

private theorem transfer {τ A v e} (h : Match τ A v e) {φ} (hp : Uses A φ) :
    (τ ≤ (evalC v φ).1 ↔ τ ≤ (evalC e φ).1) ∧
    (τ ≤ (evalC v φ).2 ↔ τ ≤ (evalC e φ).2) := by
  induction φ with
  | atom a => exact ⟨h (a,false) ((mem_lits _ _).2 hp),h (a,true) ((mem_lits _ _).2 hp)⟩
  | neg p ih => exact ⟨(ih hp).2,(ih hp).1⟩
  | conj p q ih jh | disj p q ih jh | oplus p q ih jh =>
    obtain ⟨p₁,p₂⟩ := ih hp.1
    obtain ⟨q₁,q₂⟩ := jh hp.2
    simp [evalC,conj2,disj2,oplus2,p₁,p₂,q₁,q₂]

private theorem holds_transfer {τ A v e} (h : Match τ A v e) {φ} (hp : Uses A φ) (s : Sign) :
    Holds τ s (evalC v φ) ↔ Holds τ s (evalC e φ) := by
  obtain ⟨ht,hf⟩ := transfer h hp
  cases s <;> simp [Holds,← not_le,ht,hf]

/-- A test succeeds on the high side by conjunction, on the low side by
disjunction failing to reach threshold. Its seed is itself a required literal. -/
def test (high : Bool) (seed : Lit) : List Lit → Formula
  | [] => literal seed
  | x::xs => if high then .conj (literal x) (test high seed xs)
             else .disj (literal x) (test high seed xs)

def Side (high : Bool) (τ x : ℝ) := if high then τ ≤ x else x < τ

theorem test_spec (hi τ v seed xs) :
    Side hi τ (evalC v (test hi seed xs)).1 ↔
    Side hi τ (val v seed) ∧ ∀ l ∈ xs, Side hi τ (val v l) := by
  induction xs with
  | nil => simp [test,val]
  | cons x xs ih =>
    cases hi <;> simp [test,Side,evalC,conj2,disj2,val] at ih ⊢ <;> tauto

theorem test_uses {A hi seed xs} (h : seed.1 ∈ A) (hs : ∀ l ∈ xs, Prod.fst l ∈ A) :
    Uses A (test hi seed xs) := by
  have hl (l : Lit) (ha : l.1 ∈ A) : Uses A (literal l) := by
    cases hh : l.2 <;> simpa [literal,hh,Uses] using ha
  induction xs with
  | nil => exact hl seed h
  | cons x xs ih =>
    have hx := hl x (hs x (by simp))
    have ht := ih (fun y hy => hs y (by simp [hy]))
    cases hi <;> exact ⟨hx,ht⟩

def corner (b : Box) (hi : Bool) := if hi then b.upper else b.lower

private theorem required_side {τ A C b} (hC : C.Nonempty) (ex : Exact τ A C b)
    (hi : Bool) : ∃ v ∈ C, ∀ l ∈ lits A, Side hi τ (val (corner b hi) l) → Side hi τ (val v l) := by
  classical
  let xs := (lits A).filter fun l => decide (Side hi τ (val (corner b hi) l))
  have mem (l : Lit) : l ∈ xs ↔ l ∈ lits A ∧ Side hi τ (val (corner b hi) l) := by simp [xs]
  by_cases empty : xs = []
  · obtain ⟨v,hv⟩ := hC
    exact ⟨v,hv,fun l hl hh => by have := (mem l).2 ⟨hl,hh⟩; simp [empty] at this⟩
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil xs empty
  let p := test hi k xs
  have hp : Uses A p := test_uses ((mem_lits _ _).1 ((mem k).1 hk).1)
    (fun l hl => (mem_lits _ _).1 ((mem l).1 hl).1)
  have he : Side hi τ (evalC (corner b hi) p).1 :=
    (test_spec ..).2 ⟨((mem k).1 hk).2,fun l hl => ((mem l).1 hl).2⟩
  by_contra! hn
  have no (v) (hv : v ∈ C) : ¬ Side hi τ (evalC v p).1 := by
    intro h
    obtain ⟨l,hl,hh,hnl⟩ := hn v hv
    exact hnl (((test_spec ..).1 h).2 l ((mem l).2 ⟨hl,hh⟩))
  cases hi with
  | false =>
    have hb := (ex p hp .Tpos).1 (fun v hv => le_of_not_gt (no v hv))
    exact (not_le_of_gt he) ((certifies_iff ..).1 hb)
  | true =>
    have hb := (ex p hp .Tneg).1 (fun v hv => lt_of_not_ge (no v hv))
    exact (not_lt_of_ge he) ((certifies_iff ..).1 hb)

theorem exact_iff_patterns {τ A C b} (hC : C.Nonempty) (fits : ∀ v ∈ C, Fits b v) :
    Exact τ A C b ↔
    (∃ v ∈ C, Match τ A v b.lower) ∧ (∃ v ∈ C, Match τ A v b.upper) := by
  constructor
  · intro ex
    obtain ⟨u,hu,low⟩ := required_side hC ex false
    obtain ⟨w,hw,high⟩ := required_side hC ex true
    constructor
    · refine ⟨u,hu,fun l hl => ⟨?_,?_⟩⟩
      · intro h
        by_contra! hn
        exact (not_lt_of_ge h) (low l hl hn)
      · exact fun h => h.trans (eval_mono _ _ (fits u hu).1 (literal l)).1
    · refine ⟨w,hw,fun l hl => ⟨?_,high l hl⟩⟩
      exact fun h => h.trans (eval_mono _ _ (fits w hw).2 (literal l)).1
  · rintro ⟨⟨u,hu,low⟩,⟨w,hw,high⟩⟩ p hp s
    constructor
    · intro hall
      apply (certifies_iff ..).2
      cases s <;> first
        | exact (holds_transfer low hp _).1 (hall u hu)
        | exact (holds_transfer high hp _).1 (hall w hw)
    · exact fun hc v hv => hc v (fits v hv)
end Nullivance.Recognition.ThresholdPatterns
