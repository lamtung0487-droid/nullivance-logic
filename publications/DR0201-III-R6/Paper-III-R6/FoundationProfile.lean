import Nullivance

/- Supplement to Foundations I. Profiles contain FOUR answers to every
   propositional formula at every cut in D, not a finite query algorithm. -/
namespace Nullivance.FoundationsI

open Syntax Semantics Continuous Generative Recognition
abbrev Val := Nat → TruthObj

def Bounded (v : Val) : Prop := ∀ n, InSquare (v n)
def Separates (D : Set ℝ) : Prop :=
  ∀ x y : ℝ, InUnit x → InUnit y → x < y → ∃ r ∈ D, x < r ∧ r ≤ y

noncomputable def profile (D : Set ℝ) (v : Val) (r : D) (p : Formula) : V4 :=
  proj r.val (evalC v p)

theorem profile_eq_iff (D : Set ℝ) (v w : Val) :
    profile D v = profile D w ↔
      ∀ r ∈ D, ∀ n, proj r (v n) = proj r (w n) := by
  constructor
  · intro h r hr n
    exact congrFun (congrFun h ⟨r, hr⟩) (.atom n)
  · intro h
    funext r p
    unfold profile
    rw [exact_projection, exact_projection, funext (h r.val r.property)]

theorem recover_scalar {D : Set ℝ} (hd : Separates D) {x y : ℝ}
    (hx : InUnit x) (hy : InUnit y)
    (h : ∀ r ∈ D, (r ≤ x ↔ r ≤ y)) : x = y := by
  rcases lt_trichotomy x y with hl | he | hg
  · obtain ⟨r, hr, hxr, hry⟩ := hd x y hx hy hl
    exact False.elim ((not_le.mpr hxr) ((h r hr).mpr hry))
  · exact he
  · obtain ⟨r, hr, hyr, hrx⟩ := hd y x hy hx hg
    exact False.elim ((not_le.mpr hyr) ((h r hr).mp hrx))

theorem faithful_iff (D : Set ℝ) :
    (∀ v w : Val, Bounded v → Bounded w → profile D v = profile D w → v = w)
      ↔ Separates D := by
  constructor
  · intro hf x y hx hy hxy
    by_contra hn
    have h : ∀ r ∈ D, (r ≤ x ↔ r ≤ y) := by
      intro r hr
      exact ⟨fun a => le_trans a hxy.le, fun b =>
        le_of_not_gt (fun a => hn ⟨r, hr, a, b⟩)⟩
    have eq : profile D (fun _ => (x,x)) = profile D (fun _ => (y,y)) := by
      apply (profile_eq_iff ..).mpr
      intro r hr n
      simp only [proj, h r hr]
    have hv := hf _ _ (fun _ => ⟨hx,hx⟩) (fun _ => ⟨hy,hy⟩) eq
    exact hxy.ne (congrArg Prod.fst (congrFun hv 0))
  · intro hd v w hv hw he
    have h := (profile_eq_iff ..).mp he
    funext n
    apply Prod.ext
    · apply recover_scalar hd (hv n).1 (hw n).1
      intro r hr
      change SatC r (v n) .Tpos ↔ SatC r (w n) .Tpos
      rw [← sat_proj, ← sat_proj, h r hr n]
    · apply recover_scalar hd (hv n).2 (hw n).2
      intro r hr
      change SatC r (v n) .Fpos ↔ SatC r (w n) .Fpos
      rw [← sat_proj, ← sat_proj, h r hr n]

theorem allCuts : Separates (Set.Ioc (0 : ℝ) 1) := by
  intro x y hx hy hxy
  exact ⟨y, ⟨lt_of_le_of_lt hx.1 hxy, hy.2⟩, hxy, le_rfl⟩

theorem rationalCuts : Separates {r : ℝ | r ∈ Set.Ioc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = r} := by
  intro x y hx hy hxy
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hxy
  exact ⟨q, ⟨⟨lt_of_le_of_lt hx.1 hq, hq'.le.trans hy.2⟩, q, rfl⟩, hq, hq'.le⟩

noncomputable def passive (F : GenFrame) (D : Set ℝ) (s : Nat → GenState F) :=
  profile D (fun n => (s n).init)

theorem passive_iff (F : GenFrame) {D : Set ℝ} (hd : Separates D)
    (s t : Nat → GenState F) :
    passive F D s = passive F D t ↔ ∀ n, (s n).init = (t n).init := by
  constructor
  · intro he
    exact congrFun ((faithful_iff D).mpr hd _ _ (fun n => (s n).init_mem)
      (fun n => (t n).init_mem) he)
  · intro h
    exact congrArg (profile D) (funext h)

theorem latent_loss (F : GenFrame) (D : Set ℝ) (k : Nat) :
    ¬ Recognizable (passive F D) (fun s => (s k).Quasivant) := by
  obtain ⟨s,t,hs,ht,eq⟩ := every_frame_silent_ambiguity F
  apply not_recognizable_of_indistinguishable _ _ (fun _ => s) (fun _ => t) _ hs ht
  simp only [passive, eq]

theorem finite_loss {D : Set ℝ} (hf : D.Finite) : ¬ Separates D := by
  intro hs
  have unit0 : InUnit 0 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨r, hr, hpos, hle⟩ := hs 0 1 unit0 ⟨zero_le_one,le_rfl⟩ zero_lt_one
  let H := hf.inter_of_left (Set.Ioc 0 1)
  let T := H.toFinset
  have mem (x : ℝ) : x ∈ T ↔ x ∈ D ∩ Set.Ioc 0 1 := H.mem_toFinset
  have hn : T.Nonempty := ⟨r, (mem r).mpr ⟨hr, hpos, hle⟩⟩
  let m := T.min' hn
  have hm := (mem m).mp (T.min'_mem hn)
  have least : ∀ {q}, q ∈ D ∩ Set.Ioc 0 1 → m ≤ q :=
    fun {q} hq => T.min'_le q ((mem q).mpr hq)
  have hp : 0 < m := hm.2.1
  have hu : m ≤ 1 := hm.2.2
  have hhalf : InUnit (m/2) := by constructor <;> linarith
  obtain ⟨q, hq, hqp, hqm⟩ := hs 0 (m/2) unit0 hhalf (by linarith)
  have hmq : m ≤ q := least ⟨hq, hqp, hqm.trans hhalf.2⟩
  linarith

theorem complementary_obstruction (τ x y : ℝ) :
    ¬ ((τ ≤ x ∧ τ ≤ 1-x) ∧ (y < τ ∧ 1-y < τ)) := by
  rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
  linarith

end Nullivance.FoundationsI

namespace Nullivance.FoundationsI
open Generative Continuous Recognition
noncomputable section

variable {F : GenFrame}

theorem silent {s : GenState F} (h : s.Quasivant) : s.init = (0,0) :=
  Prod.ext (Channel.eff_of_quasivant h.1) (Channel.eff_of_quasivant h.2)

/-- Exact local classification at any actual profile, even for an empty cut family. -/
theorem local_passive (D : Set ℝ) (k : Nat) (s : Nat → GenState F) :
    (¬ Known (passive F D) (fun u => (u k).Quasivant) s) ∧
    (Known (passive F D) (fun u => ¬ (u k).Quasivant) s ↔
      ¬ ∀ r ∈ D, proj r (s k).init = proj r (0,0)) := by
  obtain ⟨a,b,ha,hb,hab⟩ := every_frame_silent_ambiguity F
  have swap (x : GenState F) (hx : x.init = (0,0))
      (h : ∀ r ∈ D, proj r (s k).init = proj r (0,0)) :
      passive F D (Function.update s k x) = passive F D s := by
    apply (profile_eq_iff ..).mpr
    intro r hr n
    by_cases hnk : n = k
    · subst n
      rw [Function.update_self, hx, h r hr]
    · rw [Function.update_of_ne hnk]
  constructor
  · intro h
    have hs := silent (h s rfl)
    have h' := h _ (swap b (hab.symm.trans (silent ha)) (by simp [hs]))
    exact hb (by simpa using h')
  · constructor
    · intro h hz
      exact h _ (swap a (silent ha) hz) (by simpa using ha)
    · intro h u hu hq
      apply h
      intro r hr
      rw [← ((profile_eq_iff ..).mp hu r hr k), silent hq]

/-- The actual intervention is admissible in every dimension. -/
def half (c : Channel F) : Channel F where
  α := 1
  Θ := fun i => c.Θ i / 2
  α_mem := ⟨zero_le_one,le_rfl⟩
  Θ_mem i := by
    obtain ⟨l,h⟩ := c.Θ_mem i
    constructor <;> linarith

abbrev Shape (F : GenFrame) := Fin F.d → ℝ
def FitsShape (F : GenFrame) (x : Shape F) := ∀ i, InUnit (x i)
def g (F : GenFrame) (x : Shape F) := F.stab (fun i => x i / 2)
def readSide (c : Channel F) := (c.α, g F c.Θ)
def readBoth (s : GenState F) := (readSide s.pos, readSide s.neg)

theorem probe_eq (c : Channel F) :
    ((intensityProbe c).eff, (half c).eff) = readSide c := by
  rw [intensityProbe_response]
  simp [readSide, Channel.eff, half, g]

def neutralOnly (F : GenFrame) :=
  ∀ x, FitsShape F x → g F x = g F (neutralΘ F) → x = neutralΘ F

def zeroSide (x : Shape F) (h : FitsShape F x) : Channel F :=
  ⟨0,x,⟨le_rfl,zero_le_one⟩,h⟩

theorem active_iff (F : GenFrame) :
    Recognizable (readBoth (F := F)) GenState.Quasivant ↔ neutralOnly F := by
  constructor
  · intro hr x hx he
    by_contra hn
    let c := zeroSide (F := F) x hx
    let n := zeroSide (F := F) (neutralΘ F) (by intro i; norm_num [neutralΘ, InUnit])
    have hc : c.Quasivant := ⟨rfl,hn⟩
    have eq : readBoth (GenState.mk c c) = readBoth (GenState.mk n n) := by
      simp only [readBoth, readSide, c, n, zeroSide, he]
    have hq := ((recognizable_iff_fiber_constant ..).mp hr _ _ eq).mp ⟨hc,hc⟩
    exact hq.1.2 rfl
  · intro h
    have test (c : Channel F) : c.Quasivant ↔
        (readSide c).1 = 0 ∧ (readSide c).2 ≠ g F (neutralΘ F) := by
      exact and_congr_right' (not_congr ⟨fun e => congrArg (g F) e, h _ c.Θ_mem⟩)
    exact ⟨fun v => (v.1.1 = 0 ∧ v.1.2 ≠ g F (neutralΘ F)) ∧
      (v.2.1 = 0 ∧ v.2.2 ≠ g F (neutralΘ F)), fun s =>
        (and_congr (test s.pos) (test s.neg)).symm⟩

theorem full_iff (F : GenFrame) :
    Function.Injective (readBoth (F := F)) ↔ Set.InjOn (g F) {x | FitsShape F x} := by
  constructor
  · intro hi x hx y hy he
    let a := zeroSide (F := F) x hx
    let b := zeroSide (F := F) y hy
    have e : readBoth (GenState.mk a a) = readBoth (GenState.mk b b) := by
      simp only [readBoth, readSide, a, b, zeroSide, he]
    exact congrArg (fun s : GenState F => s.pos.Θ) (hi e)
  · intro hi
    have one : Function.Injective (readSide (F := F)) := by
      rintro ⟨a,x,ha,hx⟩ ⟨b,y,hb,hy⟩ e
      obtain ⟨rfl,he⟩ := Prod.mk.inj e
      have eq := hi (show FitsShape F x from hx) (show FitsShape F y from hy) he
      subst y
      rfl
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    obtain ⟨e,f⟩ := Prod.mk.inj he
    exact congrArg₂ GenState.mk (one e) (one f)

def flat : GenFrame where
  d := 1
  d_pos := one_pos
  stab _ := 1
  stab_mem _ _ := ⟨zero_le_one,le_rfl⟩
  stab_flip _ := rfl
  stab_neutral := rfl

theorem flat_fails : ¬ Recognizable (readBoth (F := flat)) GenState.Quasivant := by
  intro h
  have e := (active_iff flat).mp h (fun _ => 0) (fun _ => ⟨le_rfl,zero_le_one⟩) rfl
  have h0 := congrFun e ⟨0, flat.d_pos⟩
  norm_num [neutralΘ] at h0

/-- Double tent: a continuous admissible frame with no global inverse. -/
def folded : GenFrame where
  d := 1
  d_pos := one_pos
  stab x := |2 * fstab (x 0) - 1|
  stab_mem x hx := by
    obtain ⟨a,b⟩ := fstab_mem (hx 0)
    exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  stab_flip x := by rw [fstab_flip]
  stab_neutral := by rw [fstab_neutral]; norm_num

theorem folded_read (x : Shape folded) (hx : FitsShape folded x) :
    g folded x = |2 * x ⟨0,folded.d_pos⟩ - 1| := by
  change |2 * fstab (x ⟨0,folded.d_pos⟩ / 2) - 1| = _
  rw [scalar_half_stability _ (hx _)]

theorem strict_gap :
    Recognizable (readBoth (F := folded)) GenState.Quasivant ∧
    ¬ Function.Injective (readBoth (F := folded)) := by
  constructor
  · apply (active_iff folded).mpr
    intro x hx e
    rw [folded_read x hx, folded_read _ (by intro i; norm_num [neutralΘ, InUnit])] at e
    norm_num [neutralΘ] at e
    funext i
    have hi : i = ⟨0, folded.d_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    unfold neutralΘ
    linarith
  · intro h
    have e := (full_iff folded).mp h
    have ha : FitsShape folded (fun _ => 0) := fun _ => ⟨le_rfl,zero_le_one⟩
    have hb : FitsShape folded (fun _ => 1) := fun _ => ⟨zero_le_one,le_rfl⟩
    have eq := e ha hb (by rw [folded_read _ ha, folded_read _ hb]; norm_num)
    exact zero_ne_one (congrFun eq ⟨0,folded.d_pos⟩)

variable {S I : Type}

def near (ε : ℝ) (y z : I → ℝ) := ∀ i, |y i - z i| ≤ ε
def robust (o : S → I → ℝ) (P : S → Prop) (ε : ℝ) :=
  ∃ d : (I → ℝ) → Prop, ∀ s y, near ε y (o s) → (d y ↔ P s)

theorem noise_iff (o : S → I → ℝ) (P : S → Prop) (ε : ℝ) (_he : 0 ≤ ε) :
    robust o P ε ↔ ∀ s t, P s → ¬ P t → ∃ i, 2 * ε < |o s i - o t i| := by
  constructor
  · rintro ⟨d,hd⟩ s t hs ht
    by_contra! bad
    let y := fun i => (o s i + o t i) / 2
    have h₁ : near ε y (o s) := by
      intro i
      obtain ⟨a,b⟩ := abs_le.mp (bad i)
      dsimp [y]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h₂ : near ε y (o t) := by
      intro i
      obtain ⟨a,b⟩ := abs_le.mp (bad i)
      dsimp [y]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact ht ((hd t y h₂).mp ((hd s y h₁).mpr hs))
  · intro gap
    refine ⟨fun y => ∃ s, P s ∧ near ε y (o s), fun t y hy => ⟨?_, fun ht => ⟨t,ht,hy⟩⟩⟩
    rintro ⟨s,hs,hs'⟩
    by_contra hn
    obtain ⟨i,hi⟩ := gap s t hs hn
    obtain ⟨a,b⟩ := abs_le.mp (hy i)
    obtain ⟨c,d⟩ := abs_le.mp (hs' i)
    exact (not_le.mpr hi) (abs_le.mpr ⟨by linarith, by linarith⟩)

def readings (s : GenState F) (i : Bool × Bool) : ℝ :=
  let c := if i.1 then s.pos else s.neg
  if i.2 then (readSide c).1 else (readSide c).2

theorem noisy_fails (F : GenFrame) (ε : ℝ) (hε : 0 < ε) :
    ¬ robust (readings (F := F)) GenState.Quasivant ε := by
  intro h
  obtain ⟨s,_,hs,_,_⟩ := every_frame_silent_ambiguity F
  let a := s.pos
  have ha : a.Quasivant := hs.1
  let δ := min ε 1
  have hp : 0 < δ := lt_min hε zero_lt_one
  have le : δ ≤ ε := min_le_left ..
  let b : Channel F := ⟨δ,a.Θ,⟨hp.le,min_le_right ..⟩,a.Θ_mem⟩
  have hn : ¬ (GenState.mk b b).Quasivant := fun hb => hp.ne' hb.1.1
  obtain ⟨⟨i,j⟩,hi⟩ := (noise_iff _ _ _ hε.le).mp h ⟨a,a⟩ ⟨b,b⟩ ⟨ha,ha⟩ hn
  cases j <;> simp [readings, readSide, b, ha.1, abs_of_pos hp] at hi <;> linarith

/-- A finite adaptive experiment may branch on every bit already read.
    After the first reading all states are reset to the same A. -/
inductive Hidden where
  | A | B | C
  deriving DecidableEq
open Hidden

def reply (s : Hidden) (q : Bool) : Bool :=
  match s with
  | A => false
  | B => q
  | C => !q

inductive Plan where
  | stop (b : Bool)
  | ask (q : Bool) (left right : Plan)

def runPlan (step : Hidden → Bool → Hidden) : Plan → Hidden → Bool
  | .stop b, _ => b
  | .ask q l r, s =>
    if reply s q then runPlan step r (step s q) else runPlan step l (step s q)

def solves (step : Hidden → Bool → Hidden) (p : Plan) :=
  ∀ s, runPlan step p s = true ↔ s = A

theorem pairwise : ∀ s t : Hidden, s ≠ t → ∃ q, reply s q ≠ reply t q := by
  intro s t
  cases s <;> cases t <;> decide

theorem erased : ¬ ∃ p, solves (fun _ _ => A) p := by
  rintro ⟨p,h⟩
  have a := (h A).mpr rfl
  cases p with
  | stop b => exact absurd ((h B).mp a) (by decide)
  | ask q l r =>
    cases q
    · exact absurd ((h B).mp a) (by decide)
    · exact absurd ((h C).mp a) (by decide)

theorem preserved : ∃ p, solves (fun s _ => s) p := by
  refine ⟨.ask true (.ask false (.stop true) (.stop false)) (.stop false), ?_⟩
  intro s
  cases s <;> decide

theorem init_range (F : GenFrame) (v : Val) :
    Bounded v ↔ ∃ s : Nat → GenState F, ∀ n, (s n).init = v n := by
  constructor
  · intro h
    exact Classical.axiomOfChoice (fun n => init_surjective F (v n) (h n))
  · rintro ⟨s,hs⟩ n
    rw [← hs n]
    exact (s n).init_mem

open FormulaBox Syntax

def truncateV (v : Val) (m n : Nat) : TruthObj := if n < m then v n else (0,0)

theorem local_eval (v : Val) (p : Formula) :
    ∃ N : Nat, ∀ m ≥ N, evalC (truncateV v m) p = evalC v p := by
  induction p with
  | atom a => exact ⟨a+1,fun m h => if_pos (show a < m from h)⟩
  | neg p ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n,fun m hm => by simp only [evalC,hn m hm]⟩
  | conj p q ih jh | disj p q ih jh | oplus p q ih jh =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨k,hk⟩ := jh
    refine ⟨max n k,fun m hm => ?_⟩
    simp only [evalC, hn m ((le_max_left ..).trans hm), hk m ((le_max_right ..).trans hm)]

def cube : Box where
  lower _ := (0,0)
  upper _ := (1,0)
  lower_mem _ := by norm_num [InSquare, InUnit]
  upper_mem _ := by norm_num [InSquare, InUnit]
  ordered _ := ⟨zero_le_one,le_rfl⟩

def finiteTail : Set Val := {v | Fits cube v ∧ ∃ m, ∀ n ≥ m, v n = (0,0)}

theorem infinite_gap (τ : ℝ) (hp : 0 < τ) (hu : τ ≤ 1) :
    (∀ p s, (∀ v ∈ finiteTail, Holds τ s (evalC v p)) ↔ Certifies cube τ s p) ∧
    ¬ ∃ v ∈ finiteTail, ∀ n, (τ ≤ (v n).1 ↔ τ ≤ (cube.upper n).1) := by
  constructor
  · intro p s
    refine ⟨?_,fun h v hv => h v hv.1⟩
    intro h v hv
    obtain ⟨m,hm⟩ := local_eval v p
    rw [← hm m le_rfl]
    apply h
    refine ⟨⟨?_,?_⟩,m,fun n hn => if_neg (not_lt_of_ge hn)⟩
    · intro n
      unfold truncateV
      split
      · exact hv.1 n
      · exact (lower_fits cube).1 n
    · intro n
      unfold truncateV
      split
      · exact hv.2 n
      · exact cube.ordered n
  · rintro ⟨v,⟨_,m,hm⟩,hv⟩
    have e := (hv m).mpr hu
    rw [hm m le_rfl] at e
    exact hp.not_ge e

/-- A state register with only init cannot reproduce the exact active responses. -/
theorem no_simulation (F : GenFrame) (h : neutralOnly F) :
    ¬ ∃ f : TruthObj → (ℝ × ℝ) × (ℝ × ℝ), ∀ s : GenState F, f s.init = readBoth s := by
  rintro ⟨f,hf⟩
  obtain ⟨d,hd⟩ := (active_iff F).mpr h
  apply quasivance_not_recognizable F
  exact ⟨fun x => d (f x), fun s => by simpa only [hf s] using hd s⟩

def margin (ε : ℝ) (c : Channel F) :=
  (c.α ≠ 0 → 2*ε < c.α) ∧
  (c.Θ ≠ neutralΘ F → 2*ε < |g F c.Θ - g F (neutralΘ F)|)

def guarded (F : GenFrame) (ε : ℝ) :=
  {s : GenState F // margin ε s.pos ∧ margin ε s.neg}

theorem side_gap {ε : ℝ} {a b : Channel F} (ma : margin ε a) (mb : margin ε b)
    (ha : a.Quasivant) (hb : ¬ b.Quasivant) :
    2*ε < |a.α - b.α| ∨ 2*ε < |g F a.Θ - g F b.Θ| := by
  by_cases h : b.α = 0
  · have e : b.Θ = neutralΘ F := by
      by_contra hn
      exact hb ⟨h,hn⟩
    right
    rw [e]
    exact ma.2 ha.2
  · left
    rw [ha.1, zero_sub, abs_neg, abs_of_nonneg b.α_mem.1]
    exact mb.1 h

theorem margin_suffices (F : GenFrame) (ε : ℝ) (he : 0 ≤ ε) :
    robust (fun s : guarded F ε => readings s.val) (fun s => s.val.Quasivant) ε := by
  apply (noise_iff _ _ ε he).mpr
  intro a b ha hb
  by_cases hp : b.val.pos.Quasivant
  · have hn : ¬ b.val.neg.Quasivant := fun h => hb ⟨hp,h⟩
    rcases side_gap a.property.2 b.property.2 ha.2 hn with h | h
    · exact ⟨(false,true),h⟩
    · exact ⟨(false,false),h⟩
  · rcases side_gap a.property.1 b.property.1 ha.1 hp with h | h
    · exact ⟨(true,true),h⟩
    · exact ⟨(true,false),h⟩

end
end Nullivance.FoundationsI

#check Nullivance.Continuous.eval_mem
#print axioms Nullivance.Continuous.eval_mem
#check Nullivance.Continuous.exact_projection
#print axioms Nullivance.Continuous.exact_projection
#check Nullivance.Continuous.sat_projection
#print axioms Nullivance.Continuous.sat_projection
#check Nullivance.Continuous.latent_collapse
#print axioms Nullivance.Continuous.latent_collapse
#check Nullivance.Metatheory.derives_iff_consequence4
#print axioms Nullivance.Metatheory.derives_iff_consequence4
#check Nullivance.Metatheory.derives_iff_consequenceC
#print axioms Nullivance.Metatheory.derives_iff_consequenceC
#check Nullivance.Metatheory.consequenceCAt_iff_consequence4
#print axioms Nullivance.Metatheory.consequenceCAt_iff_consequence4
#check Nullivance.Metatheory.compactness_consequenceC_set
#print axioms Nullivance.Metatheory.compactness_consequenceC_set
#check Nullivance.Metatheory.non_explosion
#print axioms Nullivance.Metatheory.non_explosion
#check Nullivance.Metatheory.signs_not_internalizable
#print axioms Nullivance.Metatheory.signs_not_internalizable
#check Nullivance.Metatheory.oplus_not_definable
#print axioms Nullivance.Metatheory.oplus_not_definable
#check Nullivance.Metatheory.nd_incomplete
#print axioms Nullivance.Metatheory.nd_incomplete
#check Nullivance.Metatheory.NDO.complete
#print axioms Nullivance.Metatheory.NDO.complete
#check Nullivance.Metatheory.consequence4OnClassical_iff_bool
#print axioms Nullivance.Metatheory.consequence4OnClassical_iff_bool
#check Nullivance.FDE.consequence_iff_npl
#print axioms Nullivance.FDE.consequence_iff_npl
#check Nullivance.FDE.signedConsequence_iff_npl
#print axioms Nullivance.FDE.signedConsequence_iff_npl
#check Nullivance.Dtau_prime
#print axioms Nullivance.Dtau_prime
#check Nullivance.Tneg_not_prime
#print axioms Nullivance.Tneg_not_prime
#check Nullivance.Fneg_not_prime
#print axioms Nullivance.Fneg_not_prime
#check Nullivance.Generative.init_surjective
#print axioms Nullivance.Generative.init_surjective
#check Nullivance.Generative.init_flip
#print axioms Nullivance.Generative.init_flip
#check Nullivance.Generative.quasivant_projects_N
#print axioms Nullivance.Generative.quasivant_projects_N
#check Nullivance.Generative.polar_kills_intensity
#print axioms Nullivance.Generative.polar_kills_intensity
#check Nullivance.Recognition.recognizable_iff_fiber_constant
#print axioms Nullivance.Recognition.recognizable_iff_fiber_constant
#check Nullivance.Recognition.every_frame_silent_ambiguity
#print axioms Nullivance.Recognition.every_frame_silent_ambiguity
#check Nullivance.Recognition.quasivance_not_recognizable_after_processing
#print axioms Nullivance.Recognition.quasivance_not_recognizable_after_processing
#check Nullivance.Recognition.stable_history_no_recognition
#print axioms Nullivance.Recognition.stable_history_no_recognition
#check Nullivance.Recognition.passive_impossible_active_possible
#print axioms Nullivance.Recognition.passive_impossible_active_possible
#check Nullivance.Recognition.activeProbeSignature_injective
#print axioms Nullivance.Recognition.activeProbeSignature_injective
#check Nullivance.Recognition.sequential_neutralization_erases_structure
#print axioms Nullivance.Recognition.sequential_neutralization_erases_structure
#check Nullivance.Recognition.historyForces_iff_exists_known
#print axioms Nullivance.Recognition.historyForces_iff_exists_known
#check Nullivance.Recognition.classifyHistory_complete
#print axioms Nullivance.Recognition.classifyHistory_complete
#check Nullivance.Recognition.stream_zero_clamp_iff_attained
#print axioms Nullivance.Recognition.stream_zero_clamp_iff_attained
#check Nullivance.Recognition.boundary_ready_iff_contact
#print axioms Nullivance.Recognition.boundary_ready_iff_contact
#check Nullivance.Recognition.scanObservedContact_boundary
#print axioms Nullivance.Recognition.scanObservedContact_boundary
#check Nullivance.Recognition.scanObservedContact_cutoff_sharp
#print axioms Nullivance.Recognition.scanObservedContact_cutoff_sharp
#check Nullivance.FiniteFO.qDerivesExtCore_iff_qconsequence4Sig
#print axioms Nullivance.FiniteFO.qDerivesExtCore_iff_qconsequence4Sig
#check Nullivance.FiniteFO.ReplayGroundBoundary.unrestricted_ground_soundness_refuted
#print axioms Nullivance.FiniteFO.ReplayGroundBoundary.unrestricted_ground_soundness_refuted
#check Nullivance.InfiniteFO.formula_projection_counterexample
#print axioms Nullivance.InfiniteFO.formula_projection_counterexample
#check Nullivance.InfiniteFO.checkedFiniteOpenEquality_sound
#print axioms Nullivance.InfiniteFO.checkedFiniteOpenEquality_sound
#check Nullivance.Recognition.FormulaBox.certifies_iff
#print axioms Nullivance.Recognition.FormulaBox.certifies_iff
#check Nullivance.Recognition.ThresholdPatterns.exact_iff_patterns
#print axioms Nullivance.Recognition.ThresholdPatterns.exact_iff_patterns
#check Nullivance.Recognition.PatternChecker.run_valid
#print axioms Nullivance.Recognition.PatternChecker.run_valid
#check Nullivance.Recognition.TableHull.least
#print axioms Nullivance.Recognition.TableHull.least
#check Nullivance.Recognition.JointMeasurements.run_spec
#print axioms Nullivance.Recognition.JointMeasurements.run_spec
#check Nullivance.Recognition.JointAppend.update_rebuild
#print axioms Nullivance.Recognition.JointAppend.update_rebuild
#check Nullivance.Recognition.JointSnapshot.save_inj
#print axioms Nullivance.Recognition.JointSnapshot.save_inj
#check Nullivance.Recognition.JointSnapshot.restore_resume
#print axioms Nullivance.Recognition.JointSnapshot.restore_resume
#check Nullivance.Recognition.ArchiveHistory.feasible_collision
#print axioms Nullivance.Recognition.ArchiveHistory.feasible_collision
#check Nullivance.Recognition.ArchiveHistory.no_decoder
#print axioms Nullivance.Recognition.ArchiveHistory.no_decoder
#check Nullivance.Recognition.ArchiveHistory.accepted_iff
#print axioms Nullivance.Recognition.ArchiveHistory.accepted_iff
#check Nullivance.FoundationsI.profile_eq_iff
#print axioms Nullivance.FoundationsI.profile_eq_iff
#check Nullivance.FoundationsI.recover_scalar
#print axioms Nullivance.FoundationsI.recover_scalar
#check Nullivance.FoundationsI.faithful_iff
#print axioms Nullivance.FoundationsI.faithful_iff
#check Nullivance.FoundationsI.allCuts
#print axioms Nullivance.FoundationsI.allCuts
#check Nullivance.FoundationsI.rationalCuts
#print axioms Nullivance.FoundationsI.rationalCuts
#check Nullivance.FoundationsI.passive_iff
#print axioms Nullivance.FoundationsI.passive_iff
#check Nullivance.FoundationsI.latent_loss
#print axioms Nullivance.FoundationsI.latent_loss
#check Nullivance.FoundationsI.finite_loss
#print axioms Nullivance.FoundationsI.finite_loss
#check Nullivance.FoundationsI.complementary_obstruction
#print axioms Nullivance.FoundationsI.complementary_obstruction
#check Nullivance.Metatheory.NDO.truthCore_equiv
#print axioms Nullivance.Metatheory.NDO.truthCore_equiv
#check Nullivance.Metatheory.truthCore_oplusFree
#print axioms Nullivance.Metatheory.truthCore_oplusFree
#check Nullivance.Recognition.boxWitnessCandidates_length
#print axioms Nullivance.Recognition.boxWitnessCandidates_length
#check Nullivance.Recognition.ArchiveHistory.byte_spec
#print axioms Nullivance.Recognition.ArchiveHistory.byte_spec
#check Nullivance.Recognition.ArchiveHistory.history_spec
#print axioms Nullivance.Recognition.ArchiveHistory.history_spec
#check Nullivance.FoundationsI.silent
#print axioms Nullivance.FoundationsI.silent
#check Nullivance.FoundationsI.local_passive
#print axioms Nullivance.FoundationsI.local_passive
#check Nullivance.FoundationsI.probe_eq
#print axioms Nullivance.FoundationsI.probe_eq
#check Nullivance.FoundationsI.active_iff
#print axioms Nullivance.FoundationsI.active_iff
#check Nullivance.FoundationsI.full_iff
#print axioms Nullivance.FoundationsI.full_iff
#check Nullivance.FoundationsI.flat_fails
#print axioms Nullivance.FoundationsI.flat_fails
#check Nullivance.FoundationsI.folded_read
#print axioms Nullivance.FoundationsI.folded_read
#check Nullivance.FoundationsI.strict_gap
#print axioms Nullivance.FoundationsI.strict_gap
#check Nullivance.FoundationsI.noise_iff
#print axioms Nullivance.FoundationsI.noise_iff
#check Nullivance.FoundationsI.noisy_fails
#print axioms Nullivance.FoundationsI.noisy_fails
#check Nullivance.FoundationsI.pairwise
#print axioms Nullivance.FoundationsI.pairwise
#check Nullivance.FoundationsI.erased
#print axioms Nullivance.FoundationsI.erased
#check Nullivance.FoundationsI.preserved
#print axioms Nullivance.FoundationsI.preserved
#check Nullivance.FoundationsI.init_range
#print axioms Nullivance.FoundationsI.init_range
#check Nullivance.FoundationsI.local_eval
#print axioms Nullivance.FoundationsI.local_eval
#check Nullivance.FoundationsI.infinite_gap
#print axioms Nullivance.FoundationsI.infinite_gap
#check Nullivance.FoundationsI.no_simulation
#print axioms Nullivance.FoundationsI.no_simulation
#check Nullivance.FoundationsI.side_gap
#print axioms Nullivance.FoundationsI.side_gap
#check Nullivance.FoundationsI.margin_suffices
#print axioms Nullivance.FoundationsI.margin_suffices
