import Nullivance.RecognitionDestructiveGame
import Nullivance.RecognitionProbes

/-! DR-0198: a destructive scalar probe, targeting the initial state. -/
namespace Nullivance.Recognition.Destructive.Alpha
open Generative Continuous

noncomputable section

abbrev State := GenState scalarProbeFrame
abbrev Side := Channel scalarProbeFrame
def θ (c : Side) : ℝ := c.Θ ⟨0,by decide⟩

inductive Test where
  | tag | power | shape
  deriving DecidableEq, Repr
open Test

/-- The exposed signal is the scalar DR-0028 probe response. The spent side
    is then discarded, not kept as the temporary probe state. -/
def signal (s : State) : Test → ℝ
  | tag => θ s.pos
  | power => s.neg.α
  | shape => θ s.neg

theorem signal_eq (s : State) :
    signal s tag = (structureProbe s.pos).eff ∧
    signal s power = (intensityProbe s.neg).eff ∧
    signal s shape = (structureProbe s.neg).eff :=
  ⟨(structureProbe_response _).symm,(intensityProbe_response _).symm,
    (structureProbe_response _).symm⟩

def spent : Side := ⟨0, neutralΘ _, ⟨le_rfl,zero_le_one⟩,
  fun _ => by norm_num [neutralΘ, InUnit]⟩

def erase (s : State) : Test → State
  | tag => ⟨spent,s.neg⟩
  | power | shape => ⟨s.pos,spent⟩

structure Setting where
  δ : ℝ
  ε : ℝ
  pos : 0 < δ
  bound : δ ≤ 1/2
  noise : 0 ≤ ε

variable (r : Setting)

def meter : Device State Test ℝ where
  allows s a y := |y - signal s a| ≤ r.ε
  total s a := ⟨signal s a, by simpa using r.noise⟩
  step := erase

def low (s : State) :=
  θ s.pos ≤ 1/2 - r.δ ∧ θ s.neg ≠ 1/2 ∧ (s.neg.α = 0 ∨ r.δ ≤ s.neg.α)
def high (s : State) :=
  1/2 + r.δ ≤ θ s.pos ∧ s.neg.α = 0 ∧
    (θ s.neg = 1/2 ∨ r.δ ≤ |θ s.neg - 1/2|)

def domain (s : State) := s.pos.α = 0 ∧ (low r s ∨ high r s)

abbrev Q : State → Prop := GenState.Quasivant
def Wins {k} (p : Policy Test ℝ k) := Safe (meter r) Q (start (domain r)) p

theorem scalarQ (s : State) :
    Q s ↔ (s.pos.α = 0 ∧ θ s.pos ≠ 1/2) ∧
      (s.neg.α = 0 ∧ θ s.neg ≠ 1/2) := by
  have one (c : Side) : c.Θ = neutralΘ _ ↔ θ c = 1/2 := by
    constructor
    · intro h
      unfold θ
      rw [h]; rfl
    · intro h
      funext i
      have e : i = ⟨0,by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      rw [e]
      exact h
  simp only [Q, GenState.Quasivant, Channel.Quasivant, ne_eq, one]

/-- Branch on the observed tag, never on the latent channel. -/
def strategy (k : Nat) : Policy Test ℝ (k+2) :=
  .ask tag (fun y =>
    if y < 1/2 then .ask power (fun z => .stop (decide (z < r.δ/2)))
    else .ask shape (fun z => .stop (decide (r.δ/2 < |z - 1/2|))))

theorem strategy_wins (gap : 2*r.ε < r.δ) (k : Nat) : Wins r (strategy r k) := by
  rintro x s ⟨⟨hp,h⟩,he⟩ y hy
  subst s
  change |y - θ x.pos| ≤ r.ε at hy
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  simp only [meter, erase]
  rcases h with ⟨ht,hn,ha⟩ | ⟨ht,hn,ha⟩
  · rw [if_pos (by linarith : y < 1/2)]
    intro z hz
    change |z - x.neg.α| ≤ r.ε at hz
    obtain ⟨zl,zu⟩ := abs_le.mp hz
    change decide (z < r.δ/2) = true ↔ Q x
    rw [decide_eq_true_eq, scalarQ]
    constructor
    · intro h
      exact ⟨⟨hp,by linarith⟩,ha.resolve_right (by linarith),hn⟩
    · rintro ⟨_,e,_⟩
      linarith
  · rw [if_neg (by linarith : ¬ y < 1/2)]
    intro z hz
    change |z - θ x.neg| ≤ r.ε at hz
    obtain ⟨zl,zu⟩ := abs_le.mp hz
    change decide (r.δ/2 < |z - 1/2|) = true ↔ Q x
    rw [decide_eq_true_eq, scalarQ]
    constructor
    · intro h
      refine ⟨⟨hp,by linarith⟩,hn,fun e => ?_⟩
      exact h.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
    · rintro ⟨_,_,hne⟩
      have ht' := ha.resolve_left hne
      by_contra! hh
      obtain ⟨a,b⟩ := abs_le.mp hh
      exact ht'.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- Label-preserving pairs: first is initially positive, second negative.
    They now have the same positive side, which need not be the original one. -/
def Split {k} (t : Policy Test ℝ k) (c a b : Side) :=
  Correct (meter r) t ⟨c,a⟩ True ∧ Correct (meter r) t ⟨c,b⟩ False

theorem pair_split {k} {t : Policy Test ℝ k} {c a b : Side}
    (h : Wins r t)
    (ha : domain r ⟨c,a⟩ ∧ Q ⟨c,a⟩)
    (hb : domain r ⟨c,b⟩ ∧ ¬ Q ⟨c,b⟩) :
    Split r t c a b := by
  have u := h _ _ ⟨ha.1,rfl⟩
  have v := h _ _ ⟨hb.1,rfl⟩
  rw [eq_true ha.2] at u
  rw [eq_false hb.2] at v
  exact ⟨u,v⟩

theorem exact_allowed (s : State) (a : Test) :
    (meter r).allows s a (signal s a) := by
  change |signal s a - signal s a| ≤ r.ε
  simpa using r.noise

theorem tag_split {k} {t : ℝ → Policy Test ℝ k} {c a b : Side}
    (h : Split r (.ask tag t) c a b) :
    Split r (t (θ c)) spent a b :=
  ⟨h.1 _ (exact_allowed r ⟨c,a⟩ tag),h.2 _ (exact_allowed r ⟨c,b⟩ tag)⟩

theorem required {k} {t : ℝ → Policy Test ℝ k} {c a b : Side} {q : Test}
    (hq : q ≠ tag) (h : Split r (.ask q t) c a b) :
    2*r.ε < |signal ⟨c,a⟩ q - signal ⟨c,b⟩ q| := by
  by_contra! bad
  obtain ⟨hl,hu⟩ := abs_le.mp bad
  let y := (signal ⟨c,a⟩ q + signal ⟨c,b⟩ q)/2
  have left := h.1 y (show |y - signal ⟨c,a⟩ q| ≤ r.ε from
    abs_le.mpr ⟨by unfold y; linarith, by unfold y; linarith⟩)
  have right := h.2 y (show |y - signal ⟨c,b⟩ q| ≤ r.ε from
    abs_le.mpr ⟨by unfold y; linarith, by unfold y; linarith⟩)
  have eq : (meter r).step ⟨c,a⟩ q = (meter r).step ⟨c,b⟩ q := by
    cases q <;> first | rfl | contradiction
  rw [eq] at left
  exact incompatible (meter r) (t y) _ ⟨left,right⟩

theorem leaf_false {k} {d : Bool} {c a b : Side} :
    ¬ Split r (.stop (k := k) d) c a b :=
  fun h => h.2.mp (h.1.mpr trivial)

def firstTest : List Test → Option Test
  | [] => none
  | tag :: l => firstTest l
  | power :: _ => some power
  | shape :: _ => some shape

theorem fixed_requires {k l} {t : Policy Test ℝ k} {c a b : Side}
    (f : Follows l t) (h : Split r t c a b) :
    (firstTest l = some power ∧ 2*r.ε < |a.α - b.α|) ∨
    (firstTest l = some shape ∧ 2*r.ε < |θ a - θ b|) := by
  induction f generalizing c with
  | leaf => exact False.elim (leaf_false r h)
  | @node k q l t hf ih =>
    cases q with
    | tag => exact ih (θ c) (tag_split r h)
    | power => exact Or.inl ⟨rfl,required r (by decide) h⟩
    | shape => exact Or.inr ⟨rfl,required r (by decide) h⟩

theorem adaptive_requires {k} {t : Policy Test ℝ k} {c a b : Side}
    (h : Split r t c a b) :
    2*r.ε < |a.α - b.α| ∨ 2*r.ε < |θ a - θ b| := by
  induction t generalizing c with
  | stop => exact False.elim (leaf_false r h)
  | ask q t ih =>
    cases q with
    | tag => exact ih (θ c) (tag_split r h)
    | power => exact Or.inl (required r (by decide) h)
    | shape => exact Or.inr (required r (by decide) h)

def pole (x : ℝ) (hx : InUnit x) : Side := ⟨0,fun _ => x,⟨le_rfl,zero_le_one⟩,fun _ => hx⟩
def leftTag := pole 0 ⟨le_rfl,zero_le_one⟩
def rightTag := pole 1 ⟨zero_le_one,le_rfl⟩
def live : Side := ⟨1,fun _ => 0,⟨zero_le_one,le_rfl⟩,fun _ => ⟨le_rfl,zero_le_one⟩⟩
def edge := pole (1/2-r.δ) ⟨by linarith [r.bound], by linarith [r.pos]⟩

theorem witnesses {k} {t : Policy Test ℝ k} (h : Wins r t) :
    Split r t leftTag leftTag live ∧ Split r t rightTag (edge r) spent := by
  have bd := r.bound
  have hp := r.pos
  constructor
  · apply pair_split r h
    · rw [scalarQ]
      norm_num [domain, low, high, θ, leftTag, pole]
      all_goals grind
    · rw [scalarQ]
      norm_num [domain, low, high, θ, leftTag, pole, live]
      all_goals grind
  · apply pair_split r h
    · rw [scalarQ]
      norm_num [domain, low, high, θ, rightTag, edge, pole, abs_of_pos hp]
      all_goals grind
    · rw [scalarQ]
      norm_num [domain, low, high, θ, rightTag, pole, spent, neutralΘ]
      all_goals linarith

theorem no_fixed {k} {t : Policy Test ℝ k} (l : List Test) (f : Follows l t) :
    ¬ Wins r t := by
  intro h
  obtain ⟨hl,hh⟩ := witnesses r h
  have z : ¬ 2*r.ε < |(0 : ℝ) - 0| := by simp; linarith [r.noise]
  have a := ((fixed_requires r f hl).resolve_right (fun u => z u.2)).1
  have b := ((fixed_requires r f hh).resolve_left (fun u => z u.2)).1
  rw [a] at b
  contradiction

theorem budget_necessary {k} {t : Policy Test ℝ k} (h : Wins r t) : 2 ≤ k := by
  cases k with
  | zero =>
    cases t with
    | stop => exact False.elim (no_fixed r [] .leaf h)
  | succ k =>
    cases k with
    | succ => omega
    | zero =>
      cases t with
      | stop => exact False.elim (no_fixed r [] .leaf h)
      | ask q c =>
        apply False.elim
        apply no_fixed r [q] _ h
        apply Follows.node
        intro y
        cases c y
        exact .leaf

theorem gap_necessary {k} {t : Policy Test ℝ k} (h : Wins r t) :
    2*r.ε < r.δ := by
  have v := adaptive_requires r (witnesses r h).2
  change 2*r.ε < |(0 : ℝ) - 0| ∨ 2*r.ε < |1/2 - r.δ - 1/2| at v
  rw [show (1:ℝ)/2 - r.δ - 1/2 = -r.δ by ring, abs_neg, abs_of_pos r.pos] at v
  exact v.resolve_left (by simp; linarith [r.noise])

theorem exact_budget (k : Nat) :
    (∃ t : Policy Test ℝ k, Wins r t) ↔ 2 ≤ k ∧ 2*r.ε < r.δ := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨budget_necessary r h,gap_necessary r h⟩
  · rintro ⟨hk,hg⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm]
    exact ⟨strategy r n,strategy_wins r hg n⟩

/-- Removing prior correlation: no choice of the second-side test can serve
    both pairs now sharing the very same tag, at ANY budget. -/
theorem blocked {k} (t : Policy Test ℝ k) (c : Side)
    (hl : Split r t c leftTag live)
    (hh : Split r t c (edge r) spent) : False := by
  induction t generalizing c with
  | stop => exact leaf_false r hl
  | ask a child ih =>
    have z : ¬ 2*r.ε < |(0 : ℝ) - 0| := by simp; linarith [r.noise]
    cases a with
    | tag => exact ih (θ c) spent (tag_split r hl) (tag_split r hh)
    | power => exact z (required r (by decide) hh)
    | shape => exact z (required r (by decide) hl)

theorem unrestricted (k : Nat) :
    ¬ ∃ t : Policy Test ℝ k, Safe (meter r) Q (start (fun _ => True)) t := by
  rintro ⟨t,h⟩
  have w : Wins r t := fun x s hx => h x s ⟨trivial,hx.2⟩
  apply blocked r t leftTag (witnesses r w).1
  have u := h ⟨leftTag,edge r⟩ _ ⟨trivial,rfl⟩
  have v := h ⟨leftTag,spent⟩ _ ⟨trivial,rfl⟩
  have e : Q ⟨leftTag,edge r⟩ := by
    rw [scalarQ]
    norm_num [leftTag, pole, θ, edge]
    all_goals linarith [r.pos]
  have f : ¬ Q ⟨leftTag,spent⟩ := fun hq => hq.2.2 rfl
  rw [eq_true e] at u
  rw [eq_false f] at v
  exact ⟨u,v⟩

/- Normal form for ANY prior and ANY initial yes/no question for this meter.
   Simulate a hostile but legal continuation: use the announced tag once,
   then exact spent readings. No actual state is reset. -/
def finish : {k : Nat} → Policy Test ℝ k → ℝ → Bool
  | _, .stop b, _ => b
  | _, .ask q c, y => match q with
    | tag => finish (c y) (θ spent)
    | power => finish (c spent.α) y
    | shape => finish (c (θ spent)) y

theorem finish_ok {p : Prop} {k} {t : Policy Test ℝ k} {x : Side} {y : ℝ}
    (h : Correct (meter r) t ⟨x,spent⟩ p) (hy : |y - θ x| ≤ r.ε) :
    finish t y = true ↔ p := by
  induction t generalizing x y with
  | stop => exact h
  | ask q c ih =>
    cases q with
    | tag => exact ih y (x := spent) (y := θ spent) (h y hy) (by simpa using r.noise)
    | power => exact ih spent.α (h _ (exact_allowed r ⟨x,spent⟩ power)) hy
    | shape => exact ih (θ spent) (h _ (exact_allowed r ⟨x,spent⟩ shape)) hy

def second (b : Bool) : Test := if b then power else shape

def reduce : {k : Nat} → Policy Test ℝ k → ℝ → Bool × (ℝ → Bool)
  | _, .stop b, _ => (true,fun _ => b)
  | _, .ask q c, y => match q with
    | tag => reduce (c y) (θ spent)
    | power => (true,fun z => finish (c z) y)
    | shape => (false,fun z => finish (c z) y)

theorem reduce_ok {p : Prop} {k} {t : Policy Test ℝ k} {x u : Side} {y z : ℝ}
    (h : Correct (meter r) t ⟨x,u⟩ p) (hy : |y - θ x| ≤ r.ε)
    (hz : (meter r).allows ⟨spent,u⟩ (second (reduce t y).1) z) :
    (reduce t y).2 z = true ↔ p := by
  induction t generalizing x y with
  | stop => exact h
  | ask q c ih =>
    cases q with
    | tag => exact ih y (x := spent) (y := θ spent) (h y hy) (by simpa using r.noise) hz
    | power => exact finish_ok r (t := c z) (x := x) (h z hz) hy
    | shape => exact finish_ok r (t := c z) (x := x) (h z hz) hy

def compress {k} (t : Policy Test ℝ k) : Policy Test ℝ 2 :=
  .ask tag fun y => .ask (second (reduce t y).1) fun z => .stop ((reduce t y).2 z)

theorem compress_safe {P : State → Prop} {B : Belief State} {k} {t : Policy Test ℝ k}
    (h : Safe (meter r) P B t) : Safe (meter r) P B (compress t) := by
  intro x s hs y hy z hz
  exact reduce_ok r (x := s.pos) (u := s.neg) (t := t) (y := y) (z := z) (h x s hs) hy hz

def Compatible (B : Belief State) (x s : State) (y : ℝ) :=
  B x s ∧ |y - θ s.pos| ≤ r.ε

def value (s : State) (b : Bool) := signal ⟨spent,s.neg⟩ (second b)

def Separates (P : State → Prop) (B : Belief State) :=
  ∀ y, ∃ b, ∀ x s x' s', Compatible r B x s y → Compatible r B x' s' y →
    P x → ¬ P x' → 2*r.ε < |value s b - value s' b|

/-- Quantifiers matter: one choice must separate ALL conflicting pairs left
    by the same noisy tag. No compactness or computable real oracle assumed. -/
theorem separator_iff (P : State → Prop) (B : Belief State) :
    (∃ k, Win (meter r) P B k) ↔ Separates r P B := by
  classical
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,ht⟩ := (win_iff _ _ _ _).mp h
    intro y
    let b := (reduce t y).1
    refine ⟨b,?_⟩
    rintro x s x' s' ⟨hs,hy⟩ ⟨hs',hy'⟩ hx hx'
    by_contra! bad
    obtain ⟨hl,hu⟩ := abs_le.mp bad
    let z := (value s b + value s' b)/2
    have hlz : |z - value s b| ≤ r.ε :=
      abs_le.mpr ⟨by unfold z; linarith,by unfold z; linarith⟩
    have huz : |z - value s' b| ≤ r.ε :=
      abs_le.mpr ⟨by unfold z; linarith,by unfold z; linarith⟩
    have a := reduce_ok r (x := s.pos) (u := s.neg) (t := t) (z := z) (ht x s hs) hy hlz
    have d := reduce_ok r (x := s'.pos) (u := s'.neg) (t := t) (z := z) (ht x' s' hs') hy' huz
    exact hx' (d.mp (a.mpr hx))
  · intro h
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
    let yes := fun y z => ∃ x s, Compatible r B x s y ∧ P x ∧ |z - value s (f y)| ≤ r.ε
    refine ⟨2,(win_iff _ _ _ _).mpr ⟨.ask tag (fun y =>
      .ask (second (f y)) (fun z => .stop (decide (yes y z)))),?_⟩⟩
    intro x s hs y hy z hz
    change decide (yes y z) = true ↔ P x
    rw [decide_eq_true_eq]
    have hc : Compatible r B x s y := ⟨hs,hy⟩
    change |z - value s (f y)| ≤ r.ε at hz
    refine ⟨?_, fun hp => ⟨x,s,hc,hp,hz⟩⟩
    rintro ⟨x',s',hc',hp',hz'⟩
    by_contra hn
    have gap := hf y x' s' x s hc' hc hp' hn
    obtain ⟨a,b⟩ := abs_le.mp hz
    obtain ⟨c,d⟩ := abs_le.mp hz'
    exact gap.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

end

open Test

/-- Executable rational controller. No access to the hidden state. -/
def choose (y : ℚ) : Test := if y < 1/2 then power else shape
def answer (δ y z : ℚ) : Bool :=
  if y < 1/2 then decide (z < δ/2) else decide (δ/2 < |z - 1/2|)

theorem rational_correct (r : Setting) (δ y z : ℚ)
    (hd : (δ : ℝ) = r.δ) (gap : 2*r.ε < r.δ) (s : State) (hs : domain r s)
    (hy : (meter r).allows s tag y)
    (hz : (meter r).allows (erase s tag) (choose y) z) :
    answer δ y z = true ↔ Q s := by
  have h := strategy_wins r gap 0 s s ⟨hs,rfl⟩ (y : ℝ) hy
  dsimp only at h
  have cut : (y : ℝ) < 1/2 ↔ y < 1/2 := by
    rw [← Rat.cast_lt (K := ℝ) (p := y) (q := 1/2)]
    push_cast
    rfl
  by_cases e : y < 1/2
  · rw [if_pos (cut.mpr e)] at h
    rw [choose, if_pos e] at hz
    have v := h (z : ℝ) hz
    change decide ((z : ℝ) < r.δ/2) = true ↔ Q s at v
    rw [answer, if_pos e, decide_eq_true_eq]
    rw [decide_eq_true_eq, ← hd] at v
    exact (show z < δ/2 ↔ (z : ℝ) < (δ : ℝ)/2 by rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl).trans v
  · rw [if_neg (mt cut.mp e)] at h
    rw [choose, if_neg e] at hz
    have v := h (z : ℝ) hz
    change decide (r.δ/2 < |(z : ℝ) - 1/2|) = true ↔ Q s at v
    rw [answer, if_neg e, decide_eq_true_eq]
    rw [decide_eq_true_eq, ← hd] at v
    exact (show δ/2 < |z - 1/2| ↔ (δ : ℝ)/2 < |(z : ℝ) - 1/2| by rw [← Rat.cast_lt (K := ℝ)]; push_cast; rfl).trans v

/-- none = invalid parameters, some false = no winning policy under the
    specified prior, some true = the two-read controller is available. -/
def check (k : Nat) (δ ε : ℚ) : Option Bool :=
  if 0 < δ ∧ δ ≤ 1/2 ∧ 0 ≤ ε then some (decide (2 ≤ k ∧ 2*ε < δ)) else none

theorem check_invalid (k : Nat) (δ ε : ℚ) :
    check k δ ε = none ↔ ¬ (0 < δ ∧ δ ≤ 1/2 ∧ 0 ≤ ε) := by
  simp [check]

theorem check_exact (k : Nat) (δ ε : ℚ)
    (hd : 0 < δ) (hb : δ ≤ 1/2) (he : 0 ≤ ε) :
    let r : Setting := ⟨δ, ε, by exact_mod_cast hd, by
      have h := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast at h
      exact h, by exact_mod_cast he⟩
    ∀ b, check k δ ε = some b ↔
      (b = true ↔ ∃ t : Policy Test ℝ k, Wins r t) := by
  intro r b
  have gap : 2*r.ε < r.δ ↔ 2*ε < δ := by
    change 2*(ε : ℝ) < (δ : ℝ) ↔ _
    rw [← Rat.cast_lt (K := ℝ) (p := 2*ε) (q := δ)]
    push_cast
    rfl
  rw [exact_budget, gap]
  rw [check, if_pos ⟨hd,hb,he⟩]
  cases b <;> simp

end Nullivance.Recognition.Destructive.Alpha
