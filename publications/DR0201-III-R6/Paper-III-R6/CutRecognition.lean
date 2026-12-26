import FoundationProfile

/- Paper III. Cuts are applied to the SAME noisy report, never to new samples. -/
namespace Nullivance.PaperIII
open Generative Continuous Recognition FoundationsI
noncomputable section

variable {S I : Type}

def bits (D : Set ℝ) (y : I → ℝ) : I → D → Prop := fun i r => r.val ≤ y i

def Decodes (o : S → I → ℝ) (P : S → Prop) (ε : ℝ) (D : Set ℝ) :=
  ∃ d : (I → D → Prop) → Prop, ∀ s y, near ε y (o s) → (d (bits D y) ↔ P s)

def Hit (D : Set ℝ) (ε x z : ℝ) :=
  ∃ r ∈ D, x + ε < r ∧ r ≤ z - ε

def Split (D : Set ℝ) (ε x z : ℝ) := Hit D ε x z ∨ Hit D ε z x

/-- Nearest point of the closed error interval centred at x to the other centre z.
When boxes overlap use the same midpoint on both sides. -/
def facing (ε x z : ℝ) :=
  if x + ε < z - ε then x + ε else if z + ε < x - ε then x - ε else (x + z)/2

theorem facing_near {ε : ℝ} (he : 0 ≤ ε) (x z : ℝ) : |facing ε x z - x| ≤ ε := by
  unfold facing
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem facing_eq {ε x z : ℝ} {D : Set ℝ} (he : 0 ≤ ε) (h : ¬ Split D ε x z)
    (r : D) : r.val ≤ facing ε x z ↔ r.val ≤ facing ε z x := by
  have f : x + ε < r.val → ¬ r.val ≤ z - ε := fun a b =>
    h (.inl ⟨_, r.property, a,b⟩)
  have g : z + ε < r.val → ¬ r.val ≤ x - ε := fun a b =>
    h (.inr ⟨_, r.property, a,b⟩)
  unfold facing
  split_ifs <;> constructor <;> intro hr <;> by_contra hn <;> first
    | linarith
    | exact f (by linarith) (by linarith)
    | exact g (by linarith) (by linarith)

theorem hit_diff {D : Set ℝ} {ε x z y w : ℝ} (h : Hit D ε x z)
    (a : |y-x| ≤ ε) (b : |w-z| ≤ ε)
    (eq : ∀ r : D, r.val ≤ y ↔ r.val ≤ w) : False := by
  obtain ⟨r,hr,hx,hz⟩ := h
  have t : r ≤ y := (eq ⟨r,hr⟩).mpr (show r ≤ w by linarith [(abs_le.mp b).1])
  linarith [(abs_le.mp a).2]

theorem cuts_iff (o : S → I → ℝ) (P : S → Prop) {ε : ℝ} (he : 0 ≤ ε) (D : Set ℝ) :
    Decodes o P ε D ↔ ∀ s t, P s → ¬ P t → ∃ i, Split D ε (o s i) (o t i) := by
  constructor
  · rintro ⟨d,hd⟩ s t hs ht
    by_contra! bad
    let a := fun i => facing ε (o s i) (o t i)
    let b := fun i => facing ε (o t i) (o s i)
    have eq : bits D a = bits D b := by
      funext i r
      exact propext (facing_eq he (bad i) r)
    have yes := (hd s a (fun _ => facing_near he _ _)).mpr hs
    rw [eq] at yes
    exact ht ((hd t b (fun _ => facing_near he _ _)).mp yes)
  · intro h
    refine ⟨fun c => ∃ s y, P s ∧ near ε y (o s) ∧ bits D y = c, fun t w hw =>
      ⟨?_, fun ht => ⟨t,w,ht,hw,rfl⟩⟩⟩
    rintro ⟨s,y,hs,hy,eq⟩
    by_contra ht
    obtain ⟨i,hi⟩ := h s t hs ht
    have e : ∀ r : D, r.val ≤ y i ↔ r.val ≤ w i :=
      fun r => Iff.of_eq (congrFun (congrFun eq i) r)
    rcases hi with h|h
    · exact hit_diff h (hy i) (hw i) e
    · exact hit_diff h (hw i) (hy i) (fun r => (e r).symm)

/-- Upper endpoint of the lower report interval is excluded.
A finite menu that works against a fixed lower level has a first usable cut. -/
theorem first_cut {D : Set ℝ} (hd : D.Finite) (ε x : ℝ) :
    ∃ r, x + ε < r ∧ ∀ z, Hit D ε x z → r ≤ z - ε := by
  classical
  let T := D ∩ Set.Ioi (x + ε)
  have ht : T.Finite := hd.inter_of_left _
  by_cases h : T.Nonempty
  · obtain ⟨r,hr,hm⟩ := Set.exists_min_image T (fun u => u) ht h
    refine ⟨r,hr.2,?_⟩
    rintro z ⟨u,hu,hx,hz⟩
    exact le_trans (hm u ⟨hu,hx⟩) hz
  · refine ⟨x + ε + 1,by linarith,?_⟩
    rintro z ⟨u,hu,hx,_⟩
    exact (h ⟨u,hu,hx⟩).elim

def Gap (ε c : ℝ) (X : Set ℝ) :=
  (∀ x ∈ X, x < c → x + ε < c - ε) ∧
  ∃ r, c + ε < r ∧ ∀ x ∈ X, c ≤ x → r ≤ x - ε

theorem finite_gap {ε c : ℝ} (he : 0 ≤ ε) (X : Set ℝ) :
    (∃ D : Set ℝ, D.Finite ∧ ∀ x ∈ X, Split D ε c x) ↔ Gap ε c X := by
  constructor
  · rintro ⟨D,hd,hs⟩
    obtain ⟨r,hr,hu⟩ := first_cut hd ε c
    refine ⟨?_,r,hr,?_⟩
    · intro x hx hl
      rcases hs x hx with ⟨u,_,h,k⟩ | ⟨u,_,h,k⟩ <;> linarith
    · intro x hx hl
      rcases hs x hx with h | ⟨u,_,h,k⟩
      · exact hu x h
      · linarith
  · rintro ⟨hl,r,hr,hu⟩
    refine ⟨{c-ε,r},by simp,?_⟩
    intro x hx
    rcases lt_or_ge x c with h|h
    · exact Or.inr ⟨c-ε,by simp,hl x hx h,le_rfl⟩
    · exact Or.inl ⟨r,by simp,hr,hu x hx h⟩

theorem univ_iff (o : S → I → ℝ) (P : S → Prop) {ε : ℝ} (he : 0 ≤ ε) :
    Decodes o P ε Set.univ ↔ robust o P ε := by
  rw [cuts_iff o P he, noise_iff o P ε he]
  have e (x y : ℝ) : Split Set.univ ε x y ↔ 2*ε < |x-y| := by
    rw [lt_abs]
    constructor
    · rintro (⟨r,_,a,b⟩ | ⟨r,_,a,b⟩)
      · right; linarith
      · left; linarith
    · rintro (h|h)
      · exact Or.inr ⟨x-ε,Set.mem_univ _,by linarith,le_rfl⟩
      · exact Or.inl ⟨y-ε,Set.mem_univ _,by linarith,le_rfl⟩
  simp only [e]


theorem no_self {ε : ℝ} (he : 0 ≤ ε) (D : Set ℝ) (x : ℝ) :
    ¬ Split D ε x x := by
  rintro (⟨r,_,a,b⟩|⟨r,_,a,b⟩) <;> linarith

structure Grid (F : GenFrame) where
  A : Set ℝ
  X : Set (Shape F)
  ha : ∀ a ∈ A, InUnit a
  hx : ∀ x ∈ X, FitsShape F x
  zero : 0 ∈ A
  base : neutralΘ F ∈ X
  alt : ∃ x ∈ X, x ≠ neutralΘ F

variable {F : GenFrame} (G : Grid F)
abbrev Rows := Bool → G.A × G.X

def chan (p : G.A × G.X) : Channel F :=
  ⟨p.1.val,p.2.val,G.ha _ p.1.property,G.hx _ p.2.property⟩

def state (s : Rows G) : GenState F := ⟨chan G (s true),chan G (s false)⟩

def obs (s : Rows G) := readings (state G s)
def target (s : Rows G) := (state G s).Quasivant

theorem obs_eq (s : Rows G) (i j : Bool) :
    obs G s (i,j) = if j then (s i).1.val else g F (s i).2.val := by
  cases i <;> rfl

theorem target_eq (s : Rows G) :
    target G s ↔ ∀ i, (s i).1.val = 0 ∧ (s i).2.val ≠ neutralΘ F := by
  constructor
  · intro h i; cases i
    · exact h.2
    · exact h.1
  · exact fun h => ⟨h true,h false⟩

def levels := {z : ℝ | ∃ x ∈ G.X, x ≠ neutralΘ F ∧ g F x = z}

theorem grid_iff {ε : ℝ} (he : 0 ≤ ε) (D : Set ℝ) :
    Decodes (obs G) (target G) ε D ↔
    (∀ a ∈ G.A, a ≠ 0 → Hit D ε 0 a) ∧
    (∀ z ∈ levels G, Split D ε (g F (neutralΘ F)) z) := by
  rw [cuts_iff _ _ he]
  let a₀ : G.A := ⟨0,G.zero⟩
  let n : G.X := ⟨neutralΘ F,G.base⟩
  constructor
  · intro h
    constructor
    · intro a ha hne
      obtain ⟨x,hx,hn⟩ := G.alt
      obtain ⟨⟨i,j⟩,hi⟩ := h (fun _ => (a₀,⟨x,hx⟩)) (fun _ => (⟨a,ha⟩,⟨x,hx⟩))
        ⟨⟨rfl,hn⟩,⟨rfl,hn⟩⟩ (fun q => hne q.1.1)
      rw [obs_eq,obs_eq] at hi
      cases j
      · exact (no_self he D (g F x) hi).elim
      · change Split D ε 0 a at hi
        rcases hi with k | ⟨r,_,l,u⟩
        · exact k
        · linarith [(G.ha a ha).1]
    · rintro _ ⟨x,hx,hn,rfl⟩
      obtain ⟨⟨i,j⟩,hi⟩ := h (fun _ => (a₀,⟨x,hx⟩)) (fun _ => (a₀,n))
        ⟨⟨rfl,hn⟩,⟨rfl,hn⟩⟩ (fun q => q.1.2 rfl)
      rw [obs_eq,obs_eq] at hi
      cases j
      · exact Or.symm hi
      · exact (no_self he D 0 hi).elim
  · rintro ⟨ha,hx⟩ s t hs ht
    rw [target_eq] at hs ht
    by_contra! bad
    apply ht
    intro i
    constructor
    · by_contra hne
      apply bad (i,true)
      rw [obs_eq,obs_eq, (hs i).1]
      exact Or.inl (ha _ (t i).1.property hne)
    · intro eq
      apply bad (i,false)
      rw [obs_eq,obs_eq,eq]
      exact Or.symm (hx _ ⟨_,(s i).2.property,(hs i).2,rfl⟩)


def Supply (ε : ℝ) :=
  (∃ u, 0 + ε < u ∧ ∀ a ∈ G.A, a ≠ 0 → u ≤ a - ε) ∧
  Gap ε (g F (neutralΘ F)) (levels G)

def FiniteRead (ε : ℝ) :=
  ∃ D : Set ℝ, D.Finite ∧ Decodes (obs G) (target G) ε D

theorem supply_needed {ε : ℝ} (he : 0 ≤ ε) (h : FiniteRead G ε) : Supply G ε := by
  obtain ⟨D,hd,hs⟩ := h
  obtain ⟨ha,hx⟩ := (grid_iff G he D).mp hs
  obtain ⟨u,hu,hh⟩ := first_cut hd ε 0
  exact ⟨⟨u,hu,fun a h₁ h₂ => hh a (ha a h₁ h₂)⟩,
    (finite_gap he _).mp ⟨D,hd,hx⟩⟩

theorem three_cuts {ε : ℝ} (he : 0 ≤ ε) (h : Supply G ε) :
    ∃ u r : ℝ, Decodes (obs G) (target G) ε {u,g F (neutralΘ F)-ε,r} := by
  obtain ⟨⟨u,hu,ha⟩,hl,r,hr,hx⟩ := h
  refine ⟨u,r,(grid_iff G he _).mpr ⟨?_,?_⟩⟩
  · exact fun a h₁ h₂ => ⟨u,by simp,hu,ha a h₁ h₂⟩
  · intro z hz
    rcases lt_or_ge z (g F (neutralΘ F)) with h|h
    · exact Or.inr ⟨g F (neutralΘ F)-ε,by simp,hl z hz h,le_rfl⟩
    · exact Or.inl ⟨r,by simp,hr,hx z hz h⟩

theorem grid_finite {ε : ℝ} (he : 0 ≤ ε) : FiniteRead G ε ↔ Supply G ε := by
  refine ⟨supply_needed G he,?_⟩
  intro h
  obtain ⟨u,r,h⟩ := three_cuts G he h
  exact ⟨{u,g F (neutralΘ F)-ε,r},by simp,h⟩

def scalar (x : ℝ) : Shape scalarProbeFrame := fun _ => x

theorem scalar_eq (x : ℝ) : scalar x = neutralΘ scalarProbeFrame ↔ x = 1/2 :=
  ⟨fun e => congrFun e ⟨0,one_pos⟩, fun e => by rw [e]; rfl⟩

theorem scalar_g (x : ℝ) (hx : InUnit x) : g scalarProbeFrame (scalar x) = x := by
  have h := structureProbe_response (zeroSide (scalar x) (fun _ => hx))
  simp only [Channel.eff,structureProbe,zeroSide,one_mul] at h
  exact h

def band (X : Set ℝ) (hx : ∀ x ∈ X, InUnit x) (hn : ∀ x ∈ X, x ≠ 1/2)
    (ht : X.Nonempty) : Grid scalarProbeFrame where
  A := {0}
  X := insert (neutralΘ scalarProbeFrame) (scalar '' X)
  ha := by simp [InUnit]
  hx := by
    rintro x (rfl|⟨y,hy,rfl⟩) i
    · norm_num [neutralΘ,InUnit]
    · exact hx y hy
  zero := rfl
  base := Set.mem_insert _ _
  alt := by
    obtain ⟨x,h⟩ := ht
    exact ⟨scalar x,Or.inr ⟨x,h,rfl⟩,mt (scalar_eq x).mp (hn x h)⟩

theorem band_levels (X : Set ℝ) (hx hn ht) : levels (band X hx hn ht) = X := by
  ext z
  constructor
  · rintro ⟨x,h,ne,rfl⟩
    rcases h with h | ⟨y,hy,rfl⟩
    · exact (ne h).elim
    · rwa [scalar_g _ (hx y hy)]
  · intro h
    exact ⟨scalar z,Or.inr ⟨z,h,rfl⟩,mt (scalar_eq z).mp (hn z h),scalar_g _ (hx z h)⟩


theorem center : g scalarProbeFrame (neutralΘ scalarProbeFrame) = 1/2 :=
  scalar_g (1/2) (by norm_num [InUnit])

def high : Grid scalarProbeFrame :=
  band (Set.Ioc (7/10) 1) (fun x h => ⟨by linarith [h.1],h.2⟩)
    (fun x h => by linarith [h.1]) ⟨1,by norm_num⟩

def low : Grid scalarProbeFrame :=
  band (Set.Ico 0 (3/10)) (fun x h => ⟨h.1,by linarith [h.2]⟩)
    (fun x h => by linarith [h.2]) ⟨0,by norm_num⟩

theorem low_one : Decodes (obs low) (target low) (1/10) {2/5} := by
  rw [grid_iff _ (by norm_num),center]
  unfold low
  rw [band_levels]
  constructor
  · intro a ha ne; exact (ne ha).elim
  · intro z hz
    exact Or.inr ⟨2/5,rfl,by linarith [hz.2],by norm_num⟩

theorem high_real : robust (obs high) (target high) (1/10) := by
  rw [← univ_iff _ _ (by norm_num),grid_iff _ (by norm_num),center]
  unfold high
  rw [band_levels]
  constructor
  · intro a ha ne; exact (ne ha).elim
  · intro z hz
    exact Or.inl ⟨z-1/10,Set.mem_univ _,by linarith [hz.1],le_rfl⟩

theorem high_impossible : ¬ FiniteRead high (1/10) := by
  intro h
  have hh := (supply_needed high (by norm_num) h).2
  unfold high at hh
  rw [band_levels,center] at hh
  obtain ⟨r,hr,hu⟩ := hh.2
  let z := min 1 ((r+4/5)/2)
  have hz : z ∈ Set.Ioc (7/10 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by linarith),min_le_left _ _⟩
  have h₁ := hu z hz (by linarith [hz.1])
  have h₂ : z ≤ (r+4/5)/2 := min_le_right _ _
  linarith


/-- The same two states, not their Cartesian completion. -/
def pair (b : Bool) : GenState scalarProbeFrame :=
  let c : Channel scalarProbeFrame := if b then zeroSide (scalar 0) (fun _ => by norm_num [scalar,InUnit])
    else ⟨1/10,scalar 1,by norm_num [InUnit],fun _ => by norm_num [scalar,InUnit]⟩
  ⟨c,c⟩

theorem correlated :
    Decodes (fun b => readings (pair b)) (fun b => (pair b).Quasivant) (1/10) {1/2} ∧
    ¬ margin (1/10) (pair false).pos := by
  have yes : (pair true).Quasivant := by
    have h : scalar 0 ≠ neutralΘ scalarProbeFrame := mt (scalar_eq _).mp (by norm_num)
    exact ⟨⟨rfl,h⟩,⟨rfl,h⟩⟩
  have no : ¬ (pair false).Quasivant := fun h => (show (1/10:ℝ) ≠ 0 by norm_num) h.1.1
  constructor
  · rw [cuts_iff _ _ (by norm_num)]
    intro b d h k
    cases b
    · exact (no h).elim
    cases d
    · refine ⟨(true,false),Or.inl ?_⟩
      change Hit _ _ (g scalarProbeFrame (scalar 0)) (g scalarProbeFrame (scalar 1))
      rw [scalar_g 0 (by norm_num [InUnit]),scalar_g 1 (by norm_num [InUnit])]
      exact ⟨1/2,rfl,by norm_num,by norm_num⟩
    · exact (k yes).elim
  · intro h
    have hh : (2:ℝ)*(1/10) < 1/10 := h.1 (show (1/10:ℝ) ≠ 0 by norm_num)
    norm_num at hh

def tight : Grid scalarProbeFrame where
  A := {0,1/10}
  ha := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> norm_num [InUnit]
  zero := by simp
  X := {neutralΘ scalarProbeFrame,scalar (2/5),scalar (3/5)}
  hx := by
    intro x hx i
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> norm_num [scalar,neutralΘ,InUnit]
  base := by simp
  alt := ⟨scalar (2/5),by simp,mt (scalar_eq _).mp (by norm_num)⟩

theorem tight_levels : levels tight = {(2/5:ℝ),3/5} := by
  ext z
  constructor
  · rintro ⟨x,h,n,rfl⟩
    simp only [tight,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact (n rfl).elim
    · exact Or.inl (scalar_g _ (by norm_num [InUnit]))
    · exact Or.inr (scalar_g _ (by norm_num [InUnit]))
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (rfl|rfl)
    · exact ⟨scalar (2/5),by simp [tight],mt (scalar_eq _).mp (by norm_num),
        scalar_g _ (by norm_num [InUnit])⟩
    · exact ⟨scalar (3/5),by simp [tight],mt (scalar_eq _).mp (by norm_num),
        scalar_g _ (by norm_num [InUnit])⟩

theorem sharp :
    Decodes (obs tight) (target tight) (1/50) {1/20,9/20,11/20} ∧
    ∀ D, Decodes (obs tight) (target tight) (1/50) D →
      ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a < b ∧ b < c := by
  simp only [grid_iff tight (show (0:ℝ) ≤ 1/50 by norm_num),tight_levels,center]
  constructor
  · constructor
    · intro a h hn
      simp [tight,hn] at h
      subst a
      exact ⟨1/20,by simp,by norm_num,by norm_num⟩
    · intro z hz
      simp at hz
      rcases hz with rfl|rfl
      · exact Or.inr ⟨9/20,by simp,by norm_num,by norm_num⟩
      · exact Or.inl ⟨11/20,by simp,by norm_num,by norm_num⟩
  · rintro D ⟨ha,hx⟩
    obtain ⟨a,ha,_,ua⟩ := ha (1/10) (by simp [tight]) (by norm_num)
    rcases hx (2/5) (by simp) with ⟨b,_,l,u⟩ | ⟨b,hb,lb,ub⟩
    · linarith
    rcases hx (3/5) (by simp) with ⟨c,hc,lc,_⟩ | ⟨c,_,l,u⟩
    · exact ⟨a,ha,b,hb,c,hc,by linarith,by linarith⟩
    · linarith

/-- Even if the finite certificate may depend on the entire report. -/
def LocalRead (o : S → I → ℝ) (P : S → Prop) (ε : ℝ) :=
  ∀ s y, near ε y (o s) → ∃ D : Set ℝ, D.Finite ∧
    ∀ t w, near ε w (o t) → bits D y = bits D w → (P s ↔ P t)

theorem local_real {o : S → I → ℝ} {P : S → Prop} {ε : ℝ}
    (h : LocalRead o P ε) : robust o P ε := by
  refine ⟨fun y => ∃ s, P s ∧ near ε y (o s),fun t y ht =>
    ⟨?_,fun p => ⟨t,p,ht⟩⟩⟩
  rintro ⟨s,p,hs⟩
  obtain ⟨D,_,hc⟩ := h s y hs
  exact (hc t y ht rfl).mp p

theorem slide {ε c z : ℝ} {D : Set ℝ} (he : 0 ≤ ε) (hz : c ≤ z)
    (h : ¬ Hit D ε c z) :
    ∃ w, |w-z| ≤ ε ∧ ∀ r : D, r.val ≤ c + ε ↔ r.val ≤ w := by
  rcases lt_or_ge (c+ε) (z-ε) with k|k
  · refine ⟨z-ε,abs_le.mpr ⟨by linarith,by linarith⟩,fun r => ⟨fun a => a.trans k.le,?_⟩⟩
    exact fun a => le_of_not_gt (fun b => h ⟨_,r.property,b,a⟩)
  · exact ⟨c+ε,abs_le.mpr ⟨by linarith,by linarith⟩,fun _ => Iff.rfl⟩

theorem local_supply {ε : ℝ} (he : 0 ≤ ε)
    (h : LocalRead (obs G) (target G) ε) : Supply G ε := by
  let a₀ : G.A := ⟨0,G.zero⟩
  let n : G.X := ⟨neutralΘ F,G.base⟩
  let c := g F (neutralΘ F)
  have near0 : |(0:ℝ)-0| ≤ ε := by simpa using he
  have edge (x : ℝ) : |x + ε - x| ≤ ε := by simp [abs_of_nonneg he]
  constructor
  · obtain ⟨x,hx,hn⟩ := G.alt
    let p : Rows G := fun _ => (a₀,⟨x,hx⟩)
    let y := fun i : Bool × Bool => if i.2 then (0:ℝ)+ε else g F x
    have hy : near ε y (obs G p) := by
      rintro ⟨i,j⟩
      rw [obs_eq]
      cases j
      · change |g F x - g F x| ≤ ε
        simpa using he
      · exact edge 0
    obtain ⟨D,hd,hc⟩ := h p y hy
    obtain ⟨u,hu,k⟩ := first_cut hd ε 0
    refine ⟨u,hu,?_⟩
    intro a ha ne
    apply k
    by_contra bad
    obtain ⟨w,hw,eq⟩ := slide he (G.ha a ha).1 bad
    let t : Rows G := fun _ => (⟨a,ha⟩,⟨x,hx⟩)
    let v := fun i : Bool × Bool => if i.2 then w else g F x
    have hv : near ε v (obs G t) := by
      rintro ⟨i,j⟩
      rw [obs_eq]
      cases j
      · change |g F x - g F x| ≤ ε
        simpa using he
      · exact hw
    have same : bits D y = bits D v := by
      funext i r
      rcases i with ⟨i,_|_⟩
      · rfl
      · exact propext (eq r)
    exact ne ((hc t v hv same).mp ⟨⟨rfl,hn⟩,⟨rfl,hn⟩⟩).1.1
  constructor
  · intro z hz hl
    have hreal := (univ_iff _ _ he).mpr (local_real h)
    rcases (grid_iff G he _).mp hreal |>.2 z hz with ⟨_,_,a,b⟩|⟨_,_,a,b⟩ <;> linarith
  · let p : Rows G := fun _ => (a₀,n)
    let y := fun i : Bool × Bool => if i.2 then 0 else c+ε
    have hy : near ε y (obs G p) := by
      rintro ⟨i,j⟩
      rw [obs_eq]
      cases j
      · exact edge c
      · exact near0
    obtain ⟨D,hd,hc⟩ := h p y hy
    obtain ⟨r,hr,k⟩ := first_cut hd ε c
    refine ⟨r,hr,?_⟩
    rintro _ ⟨x,hx,hn,rfl⟩ hz
    apply k
    by_contra bad
    obtain ⟨w,hw,eq⟩ := slide he hz bad
    let t : Rows G := fun _ => (a₀,⟨x,hx⟩)
    let v := fun i : Bool × Bool => if i.2 then 0 else w
    have hv : near ε v (obs G t) := by
      rintro ⟨i,j⟩
      rw [obs_eq]
      cases j
      · exact hw
      · exact near0
    have same : bits D y = bits D v := by
      funext i r
      rcases i with ⟨i,_|_⟩
      · exact propext (eq r)
      · rfl
    exact ((hc t v hv same).mpr ⟨⟨rfl,hn⟩,⟨rfl,hn⟩⟩).1.2 rfl

theorem local_global {ε : ℝ} (he : 0 ≤ ε) :
    LocalRead (obs G) (target G) ε ↔ FiniteRead G ε := by
  constructor
  · exact fun h => (grid_finite G he).mpr (local_supply G he h)
  · rintro ⟨D,hd,d,h⟩ s y hy
    refine ⟨D,hd,fun t w hw eq => ?_⟩
    rw [← h s y hy,← h t w hw,eq]

theorem high_no_local : ¬ LocalRead (obs high) (target high) (1/10) :=
  fun h => high_impossible ((local_global high (by norm_num)).mp h)

/-- Correlated, no positive lower bound on the nonzero intensity. -/
abbrev Small := {x : ℝ // x ∈ Set.Ioc (0:ℝ) (1/4)}

def coupled (p : Small × Bool) : GenState scalarProbeFrame :=
  let x := p.1.val
  have hx : InUnit x := ⟨p.1.property.1.le,by linarith [p.1.property.2]⟩
  let c : Channel scalarProbeFrame :=
    ⟨if p.2 then 0 else x,scalar x,by split; exact ⟨le_rfl,zero_le_one⟩; exact hx,fun _ => hx⟩
  ⟨c,c⟩

def signal (p : Small × Bool) := readings (coupled p)
def label (p : Small × Bool) := (coupled p).Quasivant

theorem label_eq (x : Small) (b : Bool) : label (x,b) ↔ b = true := by
  have ne := mt (scalar_eq x.val).mp (show x.val ≠ 1/2 by linarith [x.property.2])
  cases b
  · exact ⟨fun p => (x.property.1.ne' p.1.1).elim,fun h => by cases h⟩
  · exact ⟨fun _ => rfl,fun _ => ⟨⟨rfl,ne⟩,⟨rfl,ne⟩⟩⟩

theorem signal_eq (x : Small) (b i j : Bool) :
    signal (x,b) (i,j) = if j then (if b then 0 else x.val) else x.val := by
  have hx : InUnit x.val := ⟨x.property.1.le,by linarith [x.property.2]⟩
  cases j
  · cases i <;> exact scalar_g _ hx
  · cases i <;> rfl

theorem near_zero {v w : I → ℝ} (h : near 0 v w) : v = w := by
  funext i
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h i))

theorem coupled_local : LocalRead signal label 0 := by
  rintro ⟨x,b⟩ y hy
  rw [near_zero hy]
  refine ⟨{x.val},by simp,?_⟩
  rintro ⟨z,d⟩ w hw eq
  rw [near_zero hw] at eq
  have test (j : Bool) := Iff.of_eq (congrFun (congrFun eq (true,j)) ⟨x.val,rfl⟩)
  have t (j : Bool) : x.val ≤ signal (x,b) (true,j) ↔ x.val ≤ signal (z,d) (true,j) :=
    test j
  have h := t true
  have k := t false
  simp only [signal_eq, if_true, Bool.false_eq_true, if_false, le_refl, true_iff] at h k
  rw [label_eq,label_eq]
  cases b <;> cases d <;> simp_all [not_le.mpr x.property.1]

theorem coupled_no_menu :
    ¬ ∃ D : Set ℝ, D.Finite ∧ Decodes signal label 0 D := by
  rintro ⟨D,hd,h⟩
  obtain ⟨u,hu,hh⟩ := first_cut hd 0 0
  let x : Small := ⟨min (1/4) (u/2),lt_min (by norm_num) (by linarith),min_le_left _ _⟩
  obtain ⟨⟨i,j⟩,hi⟩ := (cuts_iff _ _ le_rfl _).mp h (x,true) (x,false)
    ((label_eq _ _).mpr rfl) (fun p => Bool.false_ne_true ((label_eq _ _).mp p))
  rw [signal_eq,signal_eq] at hi
  cases j
  · exact no_self le_rfl D x.val hi
  · change Split D 0 0 x.val at hi
    rcases hi with k | ⟨r,_,l,v⟩
    · have ub : x.val ≤ u/2 := min_le_right _ _
      linarith [hh _ k]
    · linarith [x.property.1]

/-- Read the structure until a positive reciprocal cut passes, then use
the very same cut on the intensity. -/
def cutAt (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem scan_correct (s : Small × Bool) (y : Bool × Bool → ℝ) (h : near 0 y (signal s)) :
    (∃ n, cutAt n ≤ y (true,false)) ∧
    ∀ n, cutAt n ≤ y (true,false) → (¬ cutAt n ≤ y (true,true) ↔ label s) := by
  rw [near_zero h]
  obtain ⟨x,b⟩ := s
  simp only [signal_eq,if_true,Bool.false_eq_true,if_false,label_eq]
  constructor
  · obtain ⟨n,hn⟩ := exists_nat_gt (1/x.val)
    refine ⟨n,le_of_lt ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr ?_)⟩
    rw [mul_comm]
    exact (div_lt_iff₀ x.property.1).mp (by linarith)
  · intro n hn
    have hp : 0 < cutAt n := by unfold cutAt; positivity
    cases b <;> simp [hn,not_le.mpr hp]

#print axioms facing_near
#print axioms facing_eq
#print axioms hit_diff
#print axioms cuts_iff
#print axioms first_cut
#print axioms finite_gap
#print axioms univ_iff
#print axioms no_self
#print axioms obs_eq
#print axioms target_eq
#print axioms grid_iff
#print axioms supply_needed
#print axioms three_cuts
#print axioms grid_finite
#print axioms scalar_eq
#print axioms scalar_g
#print axioms band_levels
#print axioms center
#print axioms low_one
#print axioms high_real
#print axioms high_impossible
#print axioms correlated
#print axioms tight_levels
#print axioms sharp
#print axioms local_real
#print axioms slide
#print axioms local_supply
#print axioms local_global
#print axioms high_no_local
#print axioms label_eq
#print axioms signal_eq
#print axioms near_zero
#print axioms coupled_local
#print axioms coupled_no_menu
#print axioms scan_correct
end
end Nullivance.PaperIII
