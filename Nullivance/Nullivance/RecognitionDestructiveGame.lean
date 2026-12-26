import Nullivance.Recognition

/-! DR-0198. A budget counts queries, not arithmetic or tree nodes. -/
namespace Nullivance.Recognition.Destructive

variable {S A Y : Type}

/-- The response may be hostile. Every state-action pair has a possible response. -/
structure Device (S A Y : Type) where
  allows : S → A → Y → Prop
  total : ∀ s a, ∃ y, allows s a y
  step : S → A → S

/-- A leaf can stop with unused budget. Only a past response can select a child. -/
inductive Policy (A Y : Type) : Nat → Type
  | stop {k : Nat} (b : Bool) : Policy A Y k
  | ask {k : Nat} (a : A) (child : Y → Policy A Y k) : Policy A Y (k+1)

abbrev Belief (S : Type) := S → S → Prop
def start (D : S → Prop) : Belief S := fun x s => D x ∧ s = x

variable (M : Device S A Y) (P : S → Prop)

def after (B : Belief S) (a : A) (y : Y) : Belief S :=
  fun x t => ∃ s, B x s ∧ M.allows s a y ∧ t = M.step s a

/-- Path semantics: the target is the ORIGINAL label p, even after erasure. -/
def Correct : {k : Nat} → Policy A Y k → S → Prop → Prop
  | _, .stop b, _, p => b = true ↔ p
  | _, .ask a c, s, p => ∀ y, M.allows s a y → Correct (c y) (M.step s a) p

def Safe {k} (B : Belief S) (t : Policy A Y k) :=
  ∀ x s, B x s → Correct M t s (P x)

def Uniform (B : Belief S) (b : Bool) :=
  ∀ x s, B x s → (b = true ↔ P x)

def Win (B : Belief S) : Nat → Prop
  | 0 => ∃ b, Uniform P B b
  | k+1 => (∃ b, Uniform P B b) ∨ ∃ a, ∀ y, Win (after M B a y) k

/-- Every first action has a bad reply; the reply need not be action-independent. -/
def Lose (B : Belief S) : Nat → Prop
  | 0 => ¬ ∃ b, Uniform P B b
  | k+1 => (¬ ∃ b, Uniform P B b) ∧ ∀ a, ∃ y, Lose (after M B a y) k

theorem branch_iff {B : Belief S} {k a} {c : Y → Policy A Y k} :
    Safe M P B (.ask a c) ↔ ∀ y, Safe M P (after M B a y) (c y) := by
  constructor
  · rintro h y x t ⟨s,hs,hy,rfl⟩
    exact h x s hs y hy
  · intro h x s hs y hy
    exact h y x _ ⟨s,hs,hy,rfl⟩

theorem win_iff (B : Belief S) (k : Nat) :
    Win M P B k ↔ ∃ t : Policy A Y k, Safe M P B t := by
  induction k generalizing B with
  | zero =>
    constructor
    · rintro ⟨b,h⟩
      exact ⟨.stop b,h⟩
    · rintro ⟨t,h⟩
      cases t with
      | stop b => exact ⟨b,h⟩
  | succ k ih =>
    rw [Win]
    constructor
    · rintro (⟨b,h⟩ | ⟨a,h⟩)
      · exact ⟨.stop b,h⟩
      · have H := fun y => (ih _).mp (h y)
        obtain ⟨c,hc⟩ := Classical.axiomOfChoice H
        exact ⟨.ask a c,(branch_iff M P).mpr hc⟩
    · rintro ⟨t,h⟩
      cases t with
      | stop b => exact Or.inl ⟨b,h⟩
      | ask a c => exact Or.inr ⟨a,fun y => (ih _).mpr ⟨c y,(branch_iff M P).mp h y⟩⟩

theorem lose_iff (B : Belief S) (k : Nat) : Lose M P B k ↔ ¬ Win M P B k := by
  induction k generalizing B with
  | zero => rfl
  | succ k ih =>
    rw [Lose, Win, not_or]
    simp only [not_exists, not_forall, ih]

theorem loss_feasible {B : Belief S} {k} (h : Lose M P B k) : ∃ x s, B x s := by
  by_contra hn
  exact (lose_iff M P B k).mp h ((win_iff M P B k).mpr
    ⟨.stop false,fun x s hs => False.elim (hn ⟨x,s,hs⟩)⟩)

/-- A genuine verdict also requires a feasible belief, unlike universal safety. -/
theorem honest {B : Belief S} {b : Bool} (h : ∃ x s, B x s) (u : Uniform P B b) :
    ¬ Uniform P B (!b) := by
  obtain ⟨x,s,hx⟩ := h
  intro v
  have e := (u x s hx).trans (v x s hx).symm
  cases b <;> simp at e

theorem incompatible {k : Nat} (t : Policy A Y k) (s : S) :
    ¬ (Correct M t s True ∧ Correct M t s False) := by
  induction t generalizing s with
  | stop b =>
    rintro ⟨h,g⟩
    exact g.mp (h.mpr trivial)
  | ask a c ih =>
    rintro ⟨h,g⟩
    obtain ⟨y,hy⟩ := M.total s a
    exact ih y _ ⟨h y hy,g y hy⟩

/-- A schedule fixes all actions in advance, allowing early stopping and
    arbitrary response-dependent output at any leaf. -/
inductive Follows : {k : Nat} → List A → Policy A Y k → Prop
  | leaf {k b l} : Follows (k := k) l (.stop b)
  | node {k a l} {c : Y → Policy A Y k} :
      (∀ y, Follows l (c y)) → Follows (a :: l) (.ask a c)

end Nullivance.Recognition.Destructive
