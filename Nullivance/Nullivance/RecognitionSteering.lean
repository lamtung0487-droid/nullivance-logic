import Nullivance.RecognitionDestructiveAlpha

/-! DR-0200. Safe steering is relative to the original label and the observed history. -/
namespace Nullivance.Recognition.Destructive.Steering

variable {S A : Type}

structure Sensor (S A : Type) where
  signal : S → A → ℝ
  step : S → A → S
  ε : ℝ
  noise : 0 ≤ ε

variable (M : Sensor S A) (P : S → Prop)

noncomputable def dev : Device S A ℝ where
  allows s a y := |y - M.signal s a| ≤ M.ε
  total s a := ⟨M.signal s a,by simpa using M.noise⟩
  step := M.step

/-- At a fixed history, current states cannot alias two opposite original labels. -/
def Intact (B : Belief S) := ∀ x z s, B x s → B z s → P x → P z

def Gap (B : Belief S) (a : A) :=
  ∀ x s z t, B x s → B z t → P x → ¬ P z →
    2*M.ε < |M.signal s a - M.signal t a|

noncomputable def Mid (s t : S) (a : A) := (M.signal s a + M.signal t a)/2

theorem overlap (s t : S) (a : A) :
    (∃ y, (dev M).allows s a y ∧ (dev M).allows t a y) ↔
      |M.signal s a - M.signal t a| ≤ 2*M.ε := by
  simp only [dev,abs_le]
  constructor
  · rintro ⟨y,⟨l,h⟩,⟨p,q⟩⟩
    constructor <;> linarith
  · rintro ⟨l,h⟩
    exact ⟨Mid M s t a,by unfold Mid; constructor <;> linarith,
      by unfold Mid; constructor <;> linarith⟩

/-- A one-step check for irreversible mergers. Equal successors are permitted
    exactly when the observed response already resolves their disagreement. -/
theorem preserves_iff (B : Belief S) (a : A) :
    (∀ y, Intact P (after (dev M) B a y)) ↔
      ∀ x s z t, B x s → B z t → P x → ¬ P z → M.step s a = M.step t a →
        2*M.ε < |M.signal s a - M.signal t a| := by
  constructor
  · intro h x s z t hs ht hx hz e
    by_contra! bad
    obtain ⟨y,l,r⟩ := (overlap M s t a).mpr bad
    exact hz (h y x z _ ⟨s,hs,l,rfl⟩ ⟨t,ht,r,e⟩ hx)
  · rintro h y x z _ ⟨s,hs,l,rfl⟩ ⟨t,ht,r,e⟩ hx
    by_contra hz
    exact (h x s z t hs ht hx hz e).not_ge ((overlap M s t a).mp ⟨y,l,r⟩)

theorem intact_of_win {B : Belief S} {k} (w : Win (dev M) P B k) : Intact P B := by
  obtain ⟨t,ht⟩ := (win_iff _ _ _ _).mp w
  intro x z s xs zs hx
  by_contra hz
  have a := ht x s xs
  have b := ht z s zs
  rw [eq_true hx] at a
  rw [eq_false hz] at b
  exact incompatible _ _ _ ⟨a,b⟩

theorem gap_iff (B : Belief S) (a : A) :
    Gap M P B a ↔ ∀ y, ∃ b, Uniform P (after (dev M) B a y) b := by
  classical
  constructor
  · intro h y
    let yes := ∃ x s, after (dev M) B a y x s ∧ P x
    refine ⟨decide yes,?_⟩
    intro z t ht
    rw [decide_eq_true_eq]
    refine ⟨?_,fun hz => ⟨z,t,ht,hz⟩⟩
    rintro ⟨x,_,⟨s,hs,l,_⟩,hx⟩
    obtain ⟨v,hv,r,_⟩ := ht
    by_contra hz
    exact (h x s z v hs hv hx hz).not_ge ((overlap M s v a).mp ⟨y,l,r⟩)
  · intro h x s z t hs ht hx hz
    by_contra! bad
    obtain ⟨y,l,r⟩ := (overlap M s t a).mpr bad
    obtain ⟨b,u⟩ := h y
    exact hz ((u z _ ⟨t,ht,r,rfl⟩).mp ((u x _ ⟨s,hs,l,rfl⟩).mpr hx))

/-- Already uniform or one last robust read away. -/
def Ready (B : Belief S) := (∃ b, Uniform P B b) ∨ ∃ a, Gap M P B a

def Guide (B : Belief S) : Nat → Prop
  | 0 => Ready M P B
  | k+1 => Ready M P B ∨ ∃ a, ∀ y,
      Intact P (after (dev M) B a y) ∧ Guide (after (dev M) B a y) k

theorem guide_iff (B : Belief S) (k : Nat) :
    Guide M P B k ↔ Win (dev M) P B (k+1) := by
  induction k generalizing B with
  | zero => simp only [Guide, Ready, gap_iff, Win]
  | succ k ih =>
    rw [Guide,Win]
    constructor
    · rintro ((h | ⟨a,h⟩) | ⟨a,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,fun y => by rw [Win]; exact Or.inl ((gap_iff M P B a).mp h y)⟩
      · exact Or.inr ⟨a,fun y => (ih _).mp (h y).2⟩
    · rintro (h | ⟨a,h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨a,fun y => ⟨intact_of_win M P (h y),(ih _).mpr (h y)⟩⟩

end Nullivance.Recognition.Destructive.Steering
