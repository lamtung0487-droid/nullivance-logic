import Review
import SearchKernel

/- Paper III R5: one experiment, three different quantifiers on certificates. -/
namespace Nullivance.PaperIII
open Generative Continuous Recognition FoundationsI

noncomputable section

variable (E : Set ℝ)

/-- Keep every strictly sub-rim point, but only the specified points of the rim. -/
abbrev Allowed := {t : Tri // rim t → t.x ∈ E}
def viewE (s : Allowed E) := triObs s.val
def labelE (s : Allowed E) := triQ s.val
def mirror (x : ℝ) : ℝ := 1/2-x
def needed (E : Set ℝ) := E ∪ mirror '' E

def xy (a b : ℝ) : Report := fun i => if i.2 then 0 else if i.1 then a else b

def Cert (D : Set ℝ) (y : Report) (p : Prop) :=
  ∀ t w, near (1/10) w (viewE E t) → bits D y = bits D w → (p ↔ labelE E t)

theorem linkE (s : Allowed E) (w : Report) (hw : near (1/10) w (viewE E s)) :
    labelE E s ↔ 1/2 ≤ sumRead w := tri_rule _ _ hw

theorem edgeE (s : Allowed E) (w : Report) (hw : near (1/10) w (viewE E s))
    (h : labelE E s) : s.val.x ∈ E ∧ s.val.x ≤ w (true,false) ∧
      mirror s.val.x ≤ w (false,false) := by
  have ht := (tri_label s.val).mp h
  have a := abs_le.mp (hw (true,false))
  have b := abs_le.mp (hw (false,false))
  simp [viewE,tri_read,shapeLevel,ht,axis] at a b
  exact ⟨s.property ht,a.1,by unfold mirror; unfold rim at ht; linarith⟩


theorem edge_reportE {x : ℝ} (hx : x ∈ E) (l : 1/5 < x) (u : x < 3/10) :
    ∃ s : Allowed E, near (1/10) (xy x (mirror x)) (viewE E s) ∧ labelE E s := by
  let t : Tri := ⟨x,mirror x,l.le,by unfold mirror; linarith,by unfold mirror; linarith⟩
  have ht : rim t := by change x+(1/2-x)=1/2; ring
  exact ⟨⟨t,fun _ => hx⟩,corner_near t,(tri_label t).mpr ht⟩

theorem belowE {a b : ℝ} (ha : 1/5 ≤ a) (hb : 1/5 ≤ b) (h : a+b < 1/2) :
    ∃ s : Allowed E, near (1/10) (xy a b) (viewE E s) ∧ ¬labelE E s := by
  let t : Tri := ⟨a,b,ha,hb,h.le⟩
  have ht : ¬rim t := ne_of_lt h
  exact ⟨⟨t,fun k => (ht k).elim⟩,corner_near t,mt (tri_label t).mp ht⟩

/-- Every finite certifying menu at the rim must contain both exact thresholds. -/
theorem mandatory {x : ℝ} {D : Set ℝ} (hd : D.Finite) (l : 1/5 < x) (u : x < 3/10)
    (hc : Cert E D (xy x (mirror x)) True) : x ∈ D ∧ mirror x ∈ D := by
  have hm : 1/5 < mirror x := by unfold mirror; linarith
  constructor
  · by_contra hn
    obtain ⟨z,hz,hlt,he⟩ := slideLeft hd l hn
    obtain ⟨s,hs,neg⟩ := belowE E hz hm.le (by unfold mirror; linarith)
    apply neg
    apply (hc s _ hs ?_).mp trivial
    funext i r
    rcases i with ⟨_|_,_|_⟩ <;> first | rfl | exact propext (he r)
  · by_contra hn
    obtain ⟨z,hz,hlt,he⟩ := slideLeft hd hm hn
    obtain ⟨s,hs,neg⟩ := belowE E l.le hz (by unfold mirror at hlt; linarith)
    apply neg
    apply (hc s _ hs ?_).mp trivial
    funext i r
    rcases i with ⟨_|_,_|_⟩ <;> first | rfl | exact propext (he r)


theorem posE {w : Report} {q : ℝ} (a : q ≤ w (true,false))
    (b : mirror q ≤ w (false,false)) : 1/2 ≤ sumRead w := by
  unfold mirror at b
  unfold sumRead
  linarith

theorem least_menu {D : Set ℝ} (hd : D.Finite)
    (hi : E ⊆ Set.Ioo (1/5) (3/10)) :
    Decodes (viewE E) (labelE E) (1/10) D ↔ needed E ⊆ D := by
  constructor
  · rintro ⟨d,ok⟩
    have both (x : ℝ) (hx : x ∈ E) : x ∈ D ∧ mirror x ∈ D := by
      obtain ⟨s,h,pos⟩ := edge_reportE E hx (hi hx).1 (hi hx).2
      apply mandatory E hd (hi hx).1 (hi hx).2
      intro t w hw eq
      have yes := (ok s _ h).mpr pos
      rw [eq] at yes
      exact iff_of_true trivial ((ok t w hw).mp yes)
    rintro _ (hx|⟨x,hx,rfl⟩)
    · exact (both _ hx).1
    · exact (both x hx).2
  · intro h
    refine ⟨fun c => ∃ q : D, ∃ z : D, z.val = mirror q.val ∧
      c (true,false) q ∧ c (false,false) z,?_⟩
    intro s w hw
    constructor
    · rintro ⟨q,z,e,a,b⟩
      change z.val ≤ w (false,false) at b
      rw [e] at b
      exact (linkE E s w hw).mpr (posE a b)
    · intro p
      obtain ⟨hx,a,b⟩ := edgeE E s w hw p
      exact ⟨⟨_,h (Or.inl hx)⟩,⟨_,h (Or.inr ⟨_,hx,rfl⟩)⟩,rfl,a,b⟩


theorem finite_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) :
    MenuRead (viewE E) (labelE E) (1/10) ↔ E.Finite := by
  constructor
  · rintro ⟨D,hd,h⟩
    exact hd.subset (fun _ hx => (least_menu E hd hi).mp h (Or.inl hx))
  · intro h
    have hd : (needed E).Finite := h.union (h.image mirror)
    exact ⟨_,hd,(least_menu E hd hi).mpr (Set.Subset.rfl)⟩

theorem search_needs (hi : E ⊆ Set.Ioo (1/5) (3/10))
    (h : Adaptive (viewE E) (labelE E) (1/10)) : E.Countable := by
  obtain ⟨D,hd,hc⟩ := (schedule_iff _ _ _).mp h
  have cnt : (⋃ n, D n).Countable := Set.countable_iUnion fun n => (hd n).countable
  apply cnt.mono
  intro x hx
  obtain ⟨s,h,pos⟩ := edge_reportE E hx (hi hx).1 (hi hx).2
  obtain ⟨n,k⟩ := hc s _ h
  refine Set.mem_iUnion.mpr ⟨n,(mandatory E (hd n) (hi hx).1 (hi hx).2 ?_).1⟩
  exact fun t w hw eq => iff_of_true trivial ((k t w hw eq).mp pos)

theorem localE : LocalRead (viewE E) (labelE E) (1/10) := by
  intro s w hw
  obtain ⟨D,hd,h⟩ := tri_local s.val w hw
  exact ⟨D,hd,fun t => h t.val⟩
end


noncomputable section
variable (E : Set ℝ)

def reply (q : ℝ) (w : Report) : Bool × Bool :=
  (decide (q ≤ w (true,false)), decide (mirror q ≤ w (false,false)))

def trial (q : ℝ) : Stage := fun w => agree (reply q w)

theorem trial_bits (q : ℝ) : Determined {q,mirror q} (trial q) := by
  intro y w eq
  have a := bit_agree eq (true,false) q (by simp)
  have b := bit_agree eq (false,false) (mirror q) (by simp)
  unfold trial reply
  simp only [a,b]

theorem trial_true (q : ℝ) (w : Report) :
    trial q w = some true ↔ q ≤ w (true,false) ∧ mirror q ≤ w (false,false) := by
  unfold trial agree reply
  by_cases a : q ≤ w (true,false) <;> by_cases b : mirror q ≤ w (false,false) <;> simp [a,b]

theorem trial_false (q : ℝ) (w : Report) :
    trial q w = some false ↔ w (true,false) < q ∧ w (false,false) < mirror q := by
  unfold trial agree reply
  by_cases a : q ≤ w (true,false) <;> by_cases b : mirror q ≤ w (false,false) <;>
    simp [a,b,← not_le]


theorem trial_sound (s : Allowed E) (y : Report) (hy : near (1/10) y (viewE E s))
    (q : ℝ) (b : Bool) (h : trial q y = some b) : b = true ↔ labelE E s := by
  rw [linkE E s y hy]
  cases b
  · obtain ⟨a,c⟩ := (trial_false _ _).mp h
    unfold mirror at c
    exact iff_of_false (by decide) (by unfold sumRead; linarith)
  · obtain ⟨a,c⟩ := (trial_true _ _).mp h
    exact iff_of_true rfl (posE a c)

def Between (f : ℕ → ℝ) :=
  ∀ a b : ℝ, 1/5 ≤ a → a < b → b ≤ 3/10 → ∃ n, a < f n ∧ f n < b

def Finds (f : ℕ → ℝ) :=
  ∀ s y, near (1/10) y (viewE E s) → ∃ n b, trial (f n) y = some b

theorem below_bounds (s : Allowed E) (w : Report) (hw : near (1/10) w (viewE E s))
    (hn : ¬labelE E s) : w (true,false) < 3/10 ∧ w (false,false) < 3/10 := by
  have ht : ¬rim s.val := mt (tri_label _).mpr hn
  have a := abs_le.mp (hw (true,false))
  have b := abs_le.mp (hw (false,false))
  simp [viewE,tri_read,shapeLevel,ht,axis] at a b
  have h := lt_of_le_of_ne s.val.sum ht
  constructor <;> linarith [s.val.lo,s.val.hi]

theorem finds_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) (f : ℕ → ℝ) :
    Finds E f ↔ E ⊆ Set.range f ∧ Between f := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨s,hs,hp⟩ := edge_reportE E hx (hi hx).1 (hi hx).2
      obtain ⟨n,b,hb⟩ := h s _ hs
      rw [(trial_sound E s _ hs _ b hb).mpr hp] at hb
      obtain ⟨a,c⟩ := (trial_true _ _).mp hb
      change f n ≤ x at a
      change 1/2-f n ≤ 1/2-x at c
      exact ⟨n,by linarith⟩
    · intro a b la lt ub
      obtain ⟨s,hs,hp⟩ := belowE E la (show 1/5 ≤ 1/2-b by linarith) (by linarith)
      obtain ⟨n,c,hc⟩ := h s _ hs
      have ne := mt (trial_sound E s _ hs _ c hc).mp hp
      cases c with
      | true => exact (ne rfl).elim
      | false =>
        obtain ⟨p,q⟩ := (trial_false _ _).mp hc
        change 1/2-b < 1/2-f n at q
        exact ⟨n,p,by linarith⟩
  · rintro ⟨covers,dense⟩ s w hw
    by_cases p : labelE E s
    · obtain ⟨hx,a,b⟩ := edgeE E s w hw p
      obtain ⟨n,e⟩ := covers hx
      exact ⟨n,true,(trial_true _ _).mpr (by rw [e]; exact ⟨a,b⟩)⟩
    · have lt := lt_of_not_ge (mt (linkE E s w hw).mpr p)
      obtain ⟨l,r⟩ := below_bounds E s w hw p
      unfold sumRead at lt
      obtain ⟨n,a,b⟩ := dense (max (1/5) (w (true,false)))
        (min (3/10) (1/2-w (false,false))) (le_max_left _ _)
        (max_lt (lt_min (by norm_num) (by linarith)) (lt_min l (by linarith))) (min_le_left _ _)
      exact ⟨n,false,(trial_false _ _).mpr
        ⟨(max_lt_iff.mp a).2,by unfold mirror; linarith [(lt_min_iff.mp b).2]⟩⟩


theorem schedule_exists (hi : E ⊆ Set.Ioo (1/5) (3/10)) (he : E.Countable) :
    ∃ f, Finds E f := by
  let R := Set.range (fun q : ℚ => (q : ℝ))
  have h : (E ∪ R).Countable := he.union (Set.countable_range _)
  obtain ⟨f,hf⟩ := h.exists_eq_range ⟨_,Or.inr ⟨0,rfl⟩⟩
  refine ⟨f,(finds_iff E hi f).mpr ⟨?_,?_⟩⟩
  · rw [← hf]; exact Set.subset_union_left
  · intro a b _ lt _
    obtain ⟨q,l,u⟩ := exists_rat_btwn lt
    have hin : (q:ℝ) ∈ Set.range f := by rw [← hf]; exact Or.inr ⟨q,rfl⟩
    obtain ⟨n,eq⟩ := hin
    exact ⟨n,by rw [eq]; exact l,by rw [eq]; exact u⟩

theorem search_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) :
    Adaptive (viewE E) (labelE E) (1/10) ↔ E.Countable := by
  refine ⟨search_needs E hi,?_⟩
  intro he
  obtain ⟨f,h⟩ := schedule_exists E hi he
  refine ⟨fun n => trial (f n),fun n => ⟨_,by simp,trial_bits (f n)⟩,?_⟩
  exact fun s w hw => ⟨h s w hw,fun n => trial_sound E s w hw (f n)⟩

theorem controller_iff (hi : E ⊆ Set.Ioo (1/5) (3/10)) :
    (∃ (A : Type) (p : A → Instruction A) (a : A),
      Solves (viewE E) (labelE E) (1/10) p a) ↔ E.Countable := by
  rw [← search_iff E hi]
  exact ⟨fun ⟨_,_,_,h⟩ => ⟨_,online_stage _ _ _ h⟩, compile_adaptive _ _ _⟩


/-- The returned index gives the two thresholds. The actual observation
    establishes feasibility; every alternative with matching bits agrees. -/
theorem exported (s : Allowed E) (y : Report) (hy : near (1/10) y (viewE E s))
    (f : ℕ → ℝ) (k n j : ℕ) (b : Bool)
    (hit : scan (fun i => reply (f i) y) k n = some (j,b)) :
    (b = true ↔ labelE E s) ∧
    Cert E {f j,mirror (f j)} y (b = true) := by
  have a : trial (f j) y = some b := ((first_hit _ _ _ _ _).mp hit).2.2.1
  refine ⟨trial_sound E s _ hy _ _ a,?_⟩
  intro t w hw eq
  exact trial_sound E t w hw _ _ ((trial_bits (f j) y w eq).symm.trans a)

theorem scan_complete (f : ℕ → ℝ) :
    (∀ s y, near (1/10) y (viewE E s) →
      ∃ n j b, scan (fun i => reply (f i) y) 0 n = some (j,b)) ↔ Finds E f := by
  constructor
  · intro h s y hy
    obtain ⟨n,j,b,e⟩ := h s y hy
    exact ⟨j,b,((first_hit _ _ _ _ _).mp e).2.2.1⟩
  · intro h s y hy
    obtain ⟨j,b,hb⟩ := h s y hy
    refine ⟨j+1,?_⟩
    cases e : scan (fun i => reply (f i) y) 0 (j+1) with
    | some p => exact ⟨p.1,p.2,rfl⟩
    | none =>
      have k : trial (f j) y = none := (scan_until _ _ _).mp e j (by omega) (by omega)
      rw [hb] at k
      contradiction
end


noncomputable section
variable {A : Type} (p : A → Instruction A)

/-- The actual queries, not the union of the two hypothetical subtrees. -/
def pathCuts : ℕ → A → Report → Set ℝ
  | 0, _, _ => ∅
  | n+1, a, w =>
    match p a with
    | .halt _ => ∅
    | .ask i q u v => insert q (pathCuts n (if q ≤ w i then u else v) w)

def Uses (R : Set ℝ) := ∀ a i q u v, p a = .ask i q u v → q ∈ R

theorem path_spec (n : ℕ) (a : A) (w : Report) :
    (pathCuts p n a w).Finite ∧
    (∀ R, Uses p R → pathCuts p n a w ⊆ R) ∧
    ∀ y, bits (pathCuts p n a w) w = bits (pathCuts p n a w) y →
      execute p n a w = execute p n a y := by
  induction n generalizing a with
  | zero => simp [pathCuts,execute]
  | succ n ih =>
    cases h : p a with
    | halt b => simp [pathCuts,execute,h]
    | ask i q u v =>
      have ee : pathCuts p (n+1) a w =
          insert q (pathCuts p n (if q ≤ w i then u else v) w) := by rw [pathCuts,h]
      rw [ee]
      obtain ⟨hd,sub,eq⟩ := ih (if q ≤ w i then u else v)
      refine ⟨hd.insert _,fun R hr => Set.insert_subset (hr _ _ _ _ _ h) (sub R hr),?_⟩
      intro y e
      have k := bit_agree e i q (Set.mem_insert _ _)
      simp only [execute,h,← k]
      apply eq
      funext j r
      exact congrFun (congrFun e j) ⟨_,Or.inr r.property⟩

variable (E : Set ℝ)

theorem path_lower {a : A} (sol : Solves (viewE E) (labelE E) (1/10) p a)
    (hi : E ⊆ Set.Ioo (1/5) (3/10)) {x : ℝ} (hx : x ∈ E) :
    ∃ n, let D := pathCuts p n a (xy x (mirror x))
         execute p n a (xy x (mirror x)) = some true ∧ x ∈ D ∧ mirror x ∈ D := by
  obtain ⟨s,hw,hp⟩ := edge_reportE E hx (hi hx).1 (hi hx).2
  obtain ⟨n,b,h⟩ := (sol s _ hw).1
  rw [((sol s _ hw).2 _ _ h).mpr hp] at h
  obtain ⟨hd,_,same⟩ := path_spec p n a (xy x (mirror x))
  refine ⟨n,h,mandatory E hd (hi hx).1 (hi hx).2 ?_⟩
  intro t y hy e
  exact iff_of_true trivial (((sol t _ hy).2 n true ((same y e).symm.trans h)).mp rfl)

theorem palette_barrier {R : Set ℝ} (hr : R.Countable) :
    ∃ x ∈ Set.Ioo (1/5:ℝ) (3/10),
      MenuRead (viewE {x}) (labelE {x}) (1/10) ∧
      ¬ ∃ (B : Type) (m : B → Instruction B) (a : B), Uses m R ∧
          Solves (viewE {x}) (labelE {x}) (1/10) m a := by
  have hn : ¬ Set.Ioo (1/5:ℝ) (3/10) ⊆ R := by
    intro sub
    have bad := Cardinal.Real.Ioo_countable_iff.mp (hr.mono sub)
    norm_num at bad
  obtain ⟨x,hx,hm⟩ := Set.not_subset.mp hn
  have hi : ({x} : Set ℝ) ⊆ Set.Ioo (1/5) (3/10) := Set.singleton_subset_iff.mpr hx
  refine ⟨x,hx,(finite_iff _ hi).mpr (Set.finite_singleton _),?_⟩
  rintro ⟨B,m,a,uses,sol⟩
  obtain ⟨n,_,h,_⟩ := path_lower m {x} sol hi (Set.mem_singleton x)
  exact hm ((path_spec m n a _).2.1 R uses h)

/-- One pair always suffices locally, without choosing a common list. -/
theorem short_cert (s : Allowed E) (w : Report) (hw : near (1/10) w (viewE E s)) :
    ∃ q, Cert E {q,mirror q} w (labelE E s) := by
  have exists_hit : ∃ q b, trial q w = some b := by
    by_cases h : labelE E s
    · obtain ⟨_,a,b⟩ := edgeE E s w hw h
      exact ⟨_,true,(trial_true _ _).mpr ⟨a,b⟩⟩
    · have lt := lt_of_not_ge (mt (linkE E s w hw).mpr h)
      unfold sumRead at lt
      exact ⟨(w (true,false)+(1/2-w (false,false)))/2,false,
        (trial_false _ _).mpr ⟨by linarith,by unfold mirror; linarith⟩⟩
  obtain ⟨q,b,hit⟩ := exists_hit
  refine ⟨q,?_⟩
  intro t y hy eq
  exact (trial_sound E s w hw q b hit).symm.trans
    (trial_sound E t y hy q b ((trial_bits q w y eq).symm.trans hit))
end

#print axioms linkE
#print axioms edgeE
#print axioms edge_reportE
#print axioms belowE
#print axioms mandatory
#print axioms posE
#print axioms least_menu
#print axioms finite_iff
#print axioms search_needs
#print axioms localE
#print axioms trial_bits
#print axioms trial_true
#print axioms trial_false
#print axioms trial_sound
#print axioms below_bounds
#print axioms finds_iff
#print axioms schedule_exists
#print axioms search_iff
#print axioms controller_iff
#print axioms exported
#print axioms scan_complete
#print axioms path_spec
#print axioms path_lower
#print axioms palette_barrier
#print axioms short_cert
end Nullivance.PaperIII
