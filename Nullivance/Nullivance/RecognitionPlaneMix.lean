import Nullivance.RecognitionPlaneDecision

/-! DR-0201. Full-rank simultaneous mixing, not just a port permutation.
    Transfer via nested sets of admissible successors. -/
namespace Nullivance.Recognition.Destructive.Plane
noncomputable section

structure Mixing where
  w : ℝ
  pos : 0 < w
  small : w < 1/2

variable (r : Config) (m : Mixing)

def blend (x y : V) : V :=
  ⟨(1-m.w)*x.val + m.w*y.val, by
    have p := m.pos
    have h := m.small
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) x.property.1) (mul_nonneg p.le y.property.1)
    · nlinarith [mul_le_mul_of_nonneg_left x.property.2 (show 0 ≤ 1-m.w by linarith),
        mul_le_mul_of_nonneg_left y.property.2 p.le]⟩

def mixed (s : Point) (q : Bool) : Point :=
  fun i => blend m (nominal s q i) (nominal s q (!i))

theorem blend_inverse (x y : V) :
    (1-m.w)*(blend m x y).val - m.w*(blend m y x).val = (1-2*m.w)*x.val := by
  unfold blend
  dsimp only
  ring

theorem mixed_inj (q : Bool) : Function.Injective (fun s => mixed m s q) := by
  intro s t e
  apply (plane_bijective q).1
  funext i
  apply Subtype.ext
  apply mul_left_cancel₀ (show 1-2*m.w ≠ 0 by linarith [m.small])
  have a := congrFun e i
  have b := congrFun e (!i)
  simp only [mixed,Bool.not_not] at a b
  rw [← blend_inverse m (nominal s q i) (nominal s q (!i)),
      ← blend_inverse m (nominal t q i) (nominal t q (!i)), a,b]

/-- The nominal image contains a square, with no reliance on process noise.
    In particular it cannot be a graph of one coordinate over the other. -/
theorem square (q : Bool) (z : Point)
    (lo : ∀ i, m.w/2 ≤ (z i).val) (hi : ∀ i, (z i).val ≤ (1-m.w)/2) :
    ∃ s, mixed m s q = z := by
  have den : 0 < 1-2*m.w := by linarith [m.small]
  let inv (i : Bool) : V :=
    ⟨((1-m.w)*(z i).val - m.w*(z (!i)).val)/(1-2*m.w), by
      have a := mul_le_mul_of_nonneg_left (lo i) (show 0 ≤ 1-m.w by linarith [m.small])
      have b := mul_le_mul_of_nonneg_left (hi (!i)) m.pos.le
      have c := mul_le_mul_of_nonneg_left (hi i) (show 0 ≤ 1-m.w by linarith [m.small])
      have d := mul_le_mul_of_nonneg_left (lo (!i)) m.pos.le
      exact ⟨(le_div_iff₀ den).mpr (by linarith),(div_le_iff₀ den).mpr (by linarith)⟩⟩
  obtain ⟨s,e⟩ := (plane_bijective q).2 inv
  change nominal s q = inv at e
  refine ⟨s,?_⟩
  funext i
  apply Subtype.ext
  simp only [mixed,e,inv,blend,Bool.not_not]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff den.ne']
  ring

theorem perturb (x y : V) : |(blend m x y).val - x.val| ≤ m.w/2 := by
  change |(1-m.w)*x.val + m.w*y.val - x.val| ≤ _
  have p := m.pos.le
  have a := mul_le_mul_of_nonneg_left (show -(1/2:ℝ) ≤ y.val-x.val by
    linarith [y.property.1,x.property.2]) p
  have b := mul_le_mul_of_nonneg_left (show y.val-x.val ≤ (1/2:ℝ) by
    linarith [y.property.2,x.property.1]) p
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def outer : Config := {r with ρ := r.ρ + m.w/2, proc := by linarith [r.proc,m.pos]}
def inner (h : m.w/2 ≤ r.ρ) : Config :=
  {r with ρ := r.ρ - m.w/2, proc := sub_nonneg.mpr h}

def MixedNext (s : Point) (q : Bool) (t : Point) :=
  ∀ i, |(t i).val - (mixed m s q i).val| ≤ r.ρ

theorem outer_step {s q t} (h : MixedNext r m s q t) : Next (outer r m) s q t := by
  intro i
  obtain ⟨a,b⟩ := abs_le.mp (h i)
  have e : |(mixed m s q i).val - (nominal s q i).val| ≤ m.w/2 :=
    perturb m (nominal s q i) (nominal s q (!i))
  exact abs_le.mpr ⟨by dsimp [outer]; linarith [(abs_le.mp e).1],
    by dsimp [outer]; linarith [(abs_le.mp e).2]⟩

theorem inner_step (g : m.w/2 ≤ r.ρ) {s q t}
    (h : Next (inner r m g) s q t) : MixedNext r m s q t := by
  intro i
  obtain ⟨a,b⟩ := abs_le.mp (h i)
  dsimp only [inner] at a b
  have e : |(mixed m s q i).val - (nominal s q i).val| ≤ m.w/2 :=
    perturb m (nominal s q i) (nominal s q (!i))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp e).2],by linarith [(abs_le.mp e).1]⟩
def MixedRobust : {k : Nat} → Policy Bool ℝ k → Point → Prop → Prop
  | _, .stop b, _, p => b = true ↔ p
  | _, .ask q c, s, p => ∀ y, allows r s q y → ∀ t, MixedNext r m s q t →
      MixedRobust (c y) t p

def MixedGoal (k : Nat) := ∃ t : Policy Bool ℝ k,
  ∀ s, prior r s → MixedRobust r m t s (target s)

theorem transfer {k} {t : Policy Bool ℝ k} {s p}
    (h : Robust (outer r m) t s p) : MixedRobust r m t s p := by
  induction t generalizing s with
  | stop => exact h
  | ask q c ih =>
    intro y hy z hz
    exact ih _ (h _ hy z (outer_step r m hz))

theorem restrict (g : m.w/2 ≤ r.ρ) {k} {t : Policy Bool ℝ k} {s p}
    (h : MixedRobust r m t s p) : Robust (inner r m g) t s p := by
  induction t generalizing s with
  | stop => exact h
  | ask q c ih =>
    intro y hy z hz
    exact ih _ (h _ hy z (inner_step r m g hz))

theorem sufficient {k} (w : Window (outer r m) k) : MixedGoal r m k := by
  obtain ⟨t,h⟩ := (exact_budget _ _).mpr w
  exact ⟨t,fun s hs => transfer r m (h s hs)⟩

theorem required (g : m.w/2 ≤ r.ρ) {k} (w : MixedGoal r m k) :
    Window (inner r m g) k := by
  obtain ⟨t,h⟩ := w
  exact necessary (inner r m g) (t := t) fun s hs => restrict r m g (h s hs)

def MixedApart : {k : Nat} → Policy Bool ℝ k → Point → Point → Prop
  | _, .stop _, s, z => s ≠ z
  | _, .ask q c, s, z => s ≠ z ∧ ∀ y, allows r s q y → allows r z q y →
      ∀ t w, MixedNext r m s q t → MixedNext r m z q w → MixedApart (c y) t w

def MixedStrong (k : Nat) := ∃ t : Policy Bool ℝ k,
  (∀ s, prior r s → MixedRobust r m t s (target s)) ∧
  ∀ s z, prior r s → prior r z → s ≠ z → MixedApart r m t s z

theorem mixed_label {k} {t : Policy Bool ℝ k} {s z : Point}
    (a : MixedRobust r m t s True) (b : MixedRobust r m t z False) :
    MixedApart r m t s z := by
  induction t generalizing s z with
  | stop => exact False.elim (b.mp (a.mpr trivial))
  | ask q c ih =>
    constructor
    · rintro rfl
      have l : allows r s q (s q).val := by simp [allows,r.obs]
      have v : MixedNext r m s q (mixed m s q) := fun _ => by simpa using r.proc
      have g := ih _ (a _ l _ v) (b _ l _ v)
      generalize c (s q).val = child at g
      cases child with
      | stop => exact g rfl
      | ask => exact g.1 rfl
    · exact fun y l v t w ht hw => ih y (a _ l _ ht) (b _ v _ hw)

theorem apart_inner (g : m.w/2 ≤ r.ρ) {k} {t : Policy Bool ℝ k} {s z}
    (h : MixedApart r m t s z) : Apart (inner r m g) t s z := by
  induction t generalizing s z with
  | stop => exact h
  | ask q c ih =>
    exact ⟨h.1,fun y l v t w ht hw =>
      ih y (h.2 y l v t w (inner_step r m g ht) (inner_step r m g hw))⟩

theorem strong_required (g : m.w/2 ≤ r.ρ) {k} (w : MixedStrong r m k) :
    Strong (inner r m g) k := by
  obtain ⟨t,h,j⟩ := w
  exact ⟨t,fun s hs => restrict r m g (h s hs),
    fun s z hs hz ne => apart_inner r m g (j s z hs hz ne)⟩

theorem apart_outer {k} {t : Policy Bool ℝ k} {s z}
    (h : Apart (outer r m) t s z) : MixedApart r m t s z := by
  induction t generalizing s z with
  | stop => exact h
  | ask q c ih =>
    exact ⟨h.1,fun y l v t w ht hw =>
      ih y (h.2 y l v t w (outer_step r m ht) (outer_step r m hw))⟩

theorem strong_sufficient {k} (w : Strong (outer r m) k) : MixedStrong r m k := by
  obtain ⟨t,h,j⟩ := w
  exact ⟨t,fun s hs => transfer r m (h s hs),
    fun s z hs hz ne => apart_outer r m (j s z hs hz ne)⟩

/-- A nonzero mixing coefficient, sensor error and process error.
    The inner and outer tests give exactly the same minimum here. -/
def demo : Config := ⟨⟨1/16,by norm_num⟩,by norm_num,1/16,by norm_num,1/64,by norm_num⟩
def weight : Mixing := ⟨1/128,by norm_num,by norm_num⟩

theorem demo_exact (k : Nat) : MixedGoal demo weight k ↔ 4 ≤ k := by
  have g : weight.w/2 ≤ demo.ρ := by norm_num [weight,demo]
  have neg : ¬ Window (inner demo weight g) 3 := by
    rw [← exact_budget,← (check_spec (inner demo weight g) (1/16) (1/16) (3/256) 3
      (by norm_num [inner,demo]) (by norm_num [inner,demo])
      (by norm_num [inner,demo,weight])).1]
    norm_num [check,scan,boost,min_def,max_def]
  have pos : Window (outer demo weight) 4 := by
    rw [← exact_budget,← (check_spec (outer demo weight) (1/16) (1/16) (5/256) 4
      (by norm_num [outer,demo]) (by norm_num [outer,demo])
      (by norm_num [outer,demo,weight])).1]
    norm_num [check,scan,boost,min_def,max_def]
  constructor
  · intro h
    obtain ⟨i,j,l,u,a,b⟩ := required _ _ g h
    by_contra! bad
    exact neg ⟨i,j,l,by omega,a,b⟩
  · intro h
    obtain ⟨i,j,l,u,a,b⟩ := pos
    exact sufficient _ _ ⟨i,j,l,by omega,a,b⟩

theorem demo_not_full (k : Nat) : ¬ MixedStrong demo weight k := by
  intro h
  have g : weight.w/2 ≤ demo.ρ := by norm_num [weight,demo]
  have a := ((strong_iff _ _).mp (strong_required _ _ g h)).2
  norm_num [inner,demo,weight] at a

end
end Nullivance.Recognition.Destructive.Plane
