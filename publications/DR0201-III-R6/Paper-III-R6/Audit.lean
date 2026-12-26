import Search

/- Paper III R6. Separate the rectangle obstruction from the cost of
   exact cuts, and separate the bit oracle from metric observation. -/
namespace Nullivance.PaperIII
open Generative Continuous Recognition FoundationsI
noncomputable section

variable (E : Set ℝ)

/-- Preserve the first structure reading of y, take all other readings from w. -/
def splice (y w : Report) : Report := fun i => if i = (true,false) then y i else w i

theorem splice_rim (x z : ℝ) :
    splice (xy x (mirror x)) (xy z (mirror z)) = xy x (mirror z) := by
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> rfl

/-- Boxes may include impossible inputs. Their positive soundness is only
    required on the promise, not on the ambient product. -/
def BoxCover (I : Type) (B : I → Set Report) :=
  (∀ i y w, y ∈ B i → w ∈ B i → splice y w ∈ B i) ∧
  ∀ s w, near (1/10) w (viewE E s) → (labelE E s ↔ ∃ i, w ∈ B i)

theorem cross_negative {x z : ℝ} (l : 1/5 < x) (lt : x < z) (u : z < 3/10) :
    ∃ s : Allowed E, near (1/10) (splice (xy x (mirror x)) (xy z (mirror z))) (viewE E s)
      ∧ ¬ labelE E s := by
  rw [splice_rim]
  exact belowE E l.le (by unfold mirror; linarith) (by unfold mirror; linarith)

theorem cover_injection {I : Type} {B : I → Set Report}
    (hi : E ⊆ Set.Ioo (1/5) (3/10)) (h : BoxCover E I B) :
    ∃ f : E → I, Function.Injective f := by
  have hit (x : E) : ∃ i, xy x.val (mirror x.val) ∈ B i := by
    obtain ⟨s,hw,p⟩ := edge_reportE E x.property (hi x.property).1 (hi x.property).2
    exact (h.2 s _ hw).mp p
  choose f hf using hit
  have sep (x z : E) (lt : x.val < z.val) (e : f x = f z) : False := by
    obtain ⟨s,hw,hn⟩ := cross_negative E (hi x.property).1 lt (hi z.property).2
    exact hn ((h.2 s _ hw).mpr ⟨f z,h.1 _ _ _ (e ▸ hf x) (hf z)⟩)
  refine ⟨f,fun x z eq => Subtype.ext ?_⟩
  exact le_antisymm (le_of_not_gt (fun lt => sep z x lt eq.symm))
    (le_of_not_gt (fun lt => sep x z lt eq))


/-- A matching cover: one upper orthant for each rim point, including
    the empty family when the target is always false. -/
def orthant (x : E) : Set Report :=
  {w | x.val ≤ w (true,false) ∧ mirror x.val ≤ w (false,false)}

theorem exact_cover : BoxCover E E (orthant E) := by
  constructor
  · intro i y w hy hw
    exact ⟨hy.1,hw.2⟩
  · intro s w hw
    constructor
    · intro p
      obtain ⟨hx,a,b⟩ := edgeE E s w hw p
      exact ⟨⟨_,hx⟩,a,b⟩
    · rintro ⟨i,h⟩
      exact (linkE E s w hw).mpr (posE h.1 h.2)

theorem countable_cover_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) :
    (∃ (I : Type) (B : I → Set Report), Countable I ∧ BoxCover E I B) ↔ E.Countable := by
  constructor
  · rintro ⟨I,B,hI,h⟩
    obtain ⟨f,hf⟩ := cover_injection E hi h
    exact Set.countable_coe_iff.mp (Function.Injective.countable hf)
  · exact fun h => ⟨E,orthant E,Set.countable_coe_iff.mpr h,exact_cover E⟩

/-- One bit of an arbitrary function of a single port; not necessarily a cut.
    Only acceptance is needed: failure to halt on negative reports is allowed. -/
inductive LocalStep (A : Type)
  | accept
  | reject
  | ask (i : Port) (query : ℝ → Bool) (next : Bool → A)

variable {A : Type} (p : A → LocalStep A)

def acceptsVia : A → List Bool → Report → Prop
  | a, [], _ => match p a with
    | .accept => True
    | _ => False
  | a, b :: bs, w => match p a with
    | .ask i q next => q (w i) = b ∧ acceptsVia (next b) bs w
    | _ => False

theorem word_closed (a : A) (bs : List Bool) (y w : Report)
    (hy : acceptsVia p a bs y) (hw : acceptsVia p a bs w) :
    acceptsVia p a bs (splice y w) := by
  induction bs generalizing a with
  | nil => cases h : p a <;> simp_all [acceptsVia]
  | cons b bs ih =>
    cases h : p a with
    | reject | accept => simp [acceptsVia,h] at hy
    | ask i q next =>
      simp only [acceptsVia,h] at hy hw ⊢
      refine ⟨?_,ih _ hy.2 hw.2⟩
      unfold splice
      split
      · exact hy.1
      · exact hw.1

theorem local_protocol_lower (hi : E ⊆ Set.Ioo (1/5) (3/10)) (a : A)
    (h : ∀ s w, near (1/10) w (viewE E s) →
      (labelE E s ↔ ∃ bs, acceptsVia p a bs w)) : E.Countable := by
  apply (countable_cover_iff E hi).mp
  exact ⟨List Bool,fun bs => {w | acceptsVia p a bs w},inferInstance,
    fun bs y w => word_closed p a bs y w,h⟩


theorem two_bit_export (y : Report) (f : ℕ → ℝ) (k n j : ℕ) (b : Bool)
    (hit : scan (fun i => reply (f i) y) k n = some (j,b)) :
    ∀ t w, near (1/10) w (viewE E t) → reply (f j) y = reply (f j) w →
      (b = true ↔ labelE E t) := by
  intro t w hw e
  apply trial_sound E t w hw (f j) b
  unfold trial
  rw [← e]
  exact ((first_hit _ _ _ _ _).mp hit).2.2.1

theorem two_bit_local (s : Allowed E) (y : Report) (hy : near (1/10) y (viewE E s)) :
    ∃ q, ∀ t w, near (1/10) w (viewE E t) → reply q y = reply q w →
      (labelE E s ↔ labelE E t) := by
  have h : ∃ q b, trial q y = some b := by
    by_cases hp : labelE E s
    · obtain ⟨_,a,b⟩ := edgeE E s y hy hp
      exact ⟨_,true,(trial_true _ _).mpr ⟨a,b⟩⟩
    · have lt := lt_of_not_ge (mt (linkE E s y hy).mpr hp)
      unfold sumRead at lt
      exact ⟨(y (true,false)+(1/2-y (false,false)))/2,false,
        (trial_false _ _).mpr ⟨by linarith,by unfold mirror; linarith⟩⟩
  obtain ⟨q,b,hb⟩ := h
  refine ⟨q,fun t w hw he => (trial_sound E s y hy q b hb).symm.trans ?_⟩
  apply trial_sound E t w hw q b
  unfold trial
  rw [← he]
  exact hb


theorem one_port_fails {x : ℝ} (l : 1/5 < x) (u : x < 3/10) (i : Port) :
    ∃ t w, near (1/10) w (viewE E t) ∧ ¬labelE E t ∧ w i = xy x (mirror x) i := by
  obtain ⟨a,ha,na⟩ := belowE E l.le (le_refl (1/5)) (by linarith)
  obtain ⟨b,hb,nb⟩ := belowE E (le_refl (1/5))
    (show 1/5 ≤ mirror x by unfold mirror; linarith) (by unfold mirror; linarith)
  rcases i with ⟨_|_,j⟩
  · exact ⟨b,_,hb,nb,by cases j <;> rfl⟩
  · exact ⟨a,_,ha,na,by cases j <;> rfl⟩

def StableE := ∀ s y, near (1/10) y (viewE E s) → labelE E s →
  ∃ δ : ℝ, 0 < δ ∧ ∀ t w, near (1/10) w (viewE E t) → near δ w y →
    (labelE E s ↔ labelE E t)

theorem metric_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) : StableE E ↔ E = ∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s,hw,p⟩ := edge_reportE E hx (hi hx).1 (hi hx).2
    obtain ⟨δ,hd,hl⟩ := h s _ hw p
    let z := max (1/5 : ℝ) (x-δ)
    have hz : z < x := max_lt (hi hx).1 (by linarith)
    have le : x-δ ≤ z := le_max_right _ _
    obtain ⟨t,ht,neg⟩ := belowE E (show 1/5 ≤ z from le_max_left _ _)
      (show 1/5 ≤ mirror x by unfold mirror; linarith [(hi hx).2])
      (by unfold mirror; linarith)
    apply neg
    apply (hl t _ ht ?_).mp p
    rintro ⟨_|_,_|_⟩ <;> apply abs_le.mpr <;> simp only [xy, Bool.false_eq_true, if_false, if_true] <;> constructor <;> linarith
  · intro e
    have no : ∀ s : Allowed E, ¬labelE E s := by
      intro s p
      have he := s.property ((tri_label _).mp p)
      exact Set.eq_empty_iff_forall_notMem.mp e _ he
    intro s y _ _
    exact ⟨1,by norm_num,fun t w _ _ => iff_of_false (no s) (no t)⟩


/-- Fast rational names. Require correctness on *every* valid name.
    A finite affirmative answer is modelled by a prefix cylinder. -/
abbrev Approx := ℕ → Port → ℚ
def tol (n : ℕ) : ℝ := (1/2 : ℝ)^n
def Names (g : Approx) (y : Report) :=
  ∀ n i, |(g n i : ℝ) - y i| ≤ tol n

theorem slack_name (y : Report) :
    ∃ g : Approx, ∀ n i, |(g n i : ℝ) - y i| ≤ tol n / 2 := by
  have h (n : ℕ) (i : Port) : ∃ q : ℚ, |(q : ℝ) - y i| ≤ tol n / 2 := by
    have hp : 0 < tol n := by unfold tol; positivity
    obtain ⟨q,l,u⟩ := exists_rat_btwn (show y i - tol n/2 < y i + tol n/2 by linarith)
    exact ⟨q,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  choose g hg using h
  exact ⟨g,hg⟩

theorem extend_name {y : Report} {g : Approx}
    (h : ∀ n i, |(g n i : ℝ) - y i| ≤ tol n / 2) (k : ℕ)
    {w : Report} (hw : near (tol k / 2) w y) :
    ∃ f, Names f w ∧ ∀ n < k, f n = g n := by
  obtain ⟨r,hr⟩ := slack_name w
  refine ⟨fun n => if n < k then g n else r n,?_,fun n hn => if_pos hn⟩
  intro n i
  have hp : 0 < tol n := by unfold tol; positivity
  by_cases hn : n < k
  · simp only [if_pos hn]
    have lt : tol k ≤ tol n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
    obtain ⟨a,b⟩ := abs_le.mp (h n i)
    obtain ⟨c,d⟩ := abs_le.mp (hw i)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp only [if_neg hn]
    linarith [hr n i]

def PrefixYes := ∀ s y, near (1/10) y (viewE E s) → labelE E s →
  ∀ g, Names g y → ∃ k : ℕ, ∀ t w, near (1/10) w (viewE E t) →
    ∀ f, Names f w → (∀ n < k, f n = g n) → labelE E t

theorem prefix_yes_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) : PrefixYes E ↔ E = ∅ := by
  constructor
  · intro h
    apply (metric_iff E hi).mp
    intro s y hy p
    obtain ⟨g,hg⟩ := slack_name y
    have gn : Names g y := by
      intro n i
      have hp : 0 < tol n := by unfold tol; positivity
      linarith [hg n i]
    obtain ⟨k,hk⟩ := h s y hy p g gn
    refine ⟨tol k / 2,by unfold tol; positivity,?_⟩
    intro t w hw d
    obtain ⟨f,hf,eq⟩ := extend_name hg k d
    exact iff_of_true p (hk t w hw f hf eq)
  · intro e s y _ p
    exact (Set.eq_empty_iff_forall_notMem.mp e _ (s.property ((tri_label _).mp p))).elim

#print axioms splice_rim
#print axioms cross_negative
#print axioms cover_injection
#print axioms exact_cover
#print axioms countable_cover_iff
#print axioms word_closed
#print axioms local_protocol_lower
#print axioms two_bit_export
#print axioms two_bit_local
#print axioms one_port_fails
#print axioms metric_iff
#print axioms slack_name
#print axioms extend_name
#print axioms prefix_yes_iff
end
end Nullivance.PaperIII
