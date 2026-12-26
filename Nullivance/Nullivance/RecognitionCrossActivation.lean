import Nullivance.RecognitionDestructiveAlpha

/-! DR-0199. Each tag pulse transforms the unread side; a terminal read
    consumes the specimen. The target is still the initial Q. -/
namespace Nullivance.Recognition.Destructive.Cross
open Alpha Alpha.Test Generative Continuous

noncomputable section

structure Law where
  f : ℝ → ℝ
  mono : Monotone f
  zero : f 0 = 0
  cap : ∀ x, f x ≤ 1/2

def orbit (L : Law) (x : ℝ) : Nat → ℝ
  | 0 => x
  | n+1 => L.f (orbit L x n)

theorem orbit_shift (L : Law) (x : ℝ) (n : Nat) :
    orbit L (L.f x) n = orbit L x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, ih]; rfl

theorem orbit_mono (L : Law) (n : Nat) : Monotone (fun x => orbit L x n) := by
  intro x y h
  induction n with
  | zero => exact h
  | succ n ih => exact L.mono ih

theorem orbit_zero (L : Law) (n : Nat) : orbit L 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbit, ih, L.zero]

theorem Law.nn (L : Law) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ L.f x :=
  L.zero ▸ L.mono hx

structure Link where
  amp : Law
  dev : Law

variable (r : Setting) (u : Link)

def dist (a : Side) := |θ a - 1/2|

def pulse (a : Side) : Side where
  α := u.amp.f a.α
  Θ := fun _ => 1/2 - u.dev.f (dist a)
  α_mem := ⟨u.amp.nn a.α_mem.1, by linarith [u.amp.cap a.α]⟩
  Θ_mem := fun _ => ⟨by linarith [u.dev.cap (dist a)],
    by linarith [u.dev.nn (show 0 ≤ dist a from abs_nonneg _)]⟩

theorem dist_pulse (a : Side) : dist (pulse u a) = u.dev.f (dist a) := by
  change |1/2 - u.dev.f (dist a) - 1/2| = _
  rw [show (1:ℝ)/2 - u.dev.f (dist a) - 1/2 = -u.dev.f (dist a) by ring,
    abs_neg, abs_of_nonneg (u.dev.nn (show 0 ≤ dist a from abs_nonneg _))]

def step (s : State) : Test → State
  | tag => ⟨spent, pulse u s.neg⟩
  | power | shape => ⟨spent, spent⟩

def device : Device State Test ℝ := { meter r with step := step u }

/-- The two tag classes include continuous ranges, not just four points. -/
def prior (s : State) : Prop :=
  s.pos.α = 0 ∧
  ((θ s.pos = 0 ∧ θ s.neg ≠ 1/2 ∧ (s.neg.α = 0 ∨ r.δ ≤ s.neg.α)) ∨
   (θ s.pos = 1 ∧ s.neg.α = 0 ∧ (dist s.neg = 0 ∨ r.δ ≤ dist s.neg)))

def Good {k} (t : Policy Test ℝ k) := Safe (device r u) Q (start (prior r)) t

/-- n counts EXTRA pulses after the compulsory first tag. -/
def Hit (L : Law) (n : Nat) := 2*r.ε < orbit L r.δ (n+1)
def Reach (L : Law) (k : Nat) := ∃ n, n+2 ≤ k ∧ Hit r L n

/-- Number of extra tags, then one terminal read. -/
def waitRead (q : Test) (judge : ℝ → Bool) (spare : Nat) :
    (n : Nat) → Policy Test ℝ (spare+1+n)
  | 0 => .ask q fun z => .stop (judge z)
  | n+1 => .ask tag fun _ => waitRead q judge spare n

theorem wait_ok {q : Test} {judge : ℝ → Bool} {p : Prop} (spare n : Nat) (s : State)
    (h : ∀ z, |z - signal ⟨spent, (pulse u)^[n] s.neg⟩ q| ≤ r.ε →
      (judge z = true ↔ p)) (hq : q ≠ tag) :
    Correct (device r u) (waitRead q judge spare n) s p := by
  induction n generalizing s with
  | zero =>
    intro z hz
    apply h
    cases q <;> first | exact hz | contradiction
  | succ n ih =>
    intro y _
    apply ih
    rw [Function.iterate_succ_apply] at h
    exact h

theorem pulses (n : Nat) (a : Side) :
    ((pulse u)^[n] a).α = orbit u.amp a.α n ∧
    dist ((pulse u)^[n] a) = orbit u.dev (dist a) n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', dist_pulse]
    exact ⟨congrArg u.amp.f ih.1,congrArg u.dev.f ih.2⟩

def arm (q : Test) (judge : ℝ → Bool) (k n : Nat) (h : n+1 ≤ k) : Policy Test ℝ k :=
  (show k-(n+1)+1+n = k by omega) ▸ waitRead q judge (k-(n+1)) n

theorem arm_ok {q : Test} {judge : ℝ → Bool} {p : Prop} {k n : Nat}
    (hk : n+1 ≤ k) (s : State)
    (h : ∀ z, |z - signal ⟨spent, (pulse u)^[n+1] s.neg⟩ q| ≤ r.ε →
      (judge z = true ↔ p)) (hq : q ≠ tag) :
    Correct (device r u) (arm q judge k n hk) (step u s tag) p := by
  have transport {i j : Nat} (e : i = j) (t : Policy Test ℝ i)
      (ht : Correct (device r u) t (step u s tag) p) :
      Correct (device r u) (e ▸ t : Policy Test ℝ j) (step u s tag) p := by
    subst j
    exact ht
  rw [Function.iterate_succ_apply] at h
  exact transport (show k-(n+1)+1+n = k by omega) _
    (wait_ok r u (k-(n+1)) n (step u s tag) h hq)

def plan (k n m : Nat) (hn : n+1 ≤ k) (hm : m+1 ≤ k) : Policy Test ℝ (k+1) :=
  .ask tag fun y =>
    if y < 1/2 then arm power (fun z => decide (z ≤ r.ε)) k n hn
    else arm shape (fun z => decide (r.ε < |z - 1/2|)) k m hm

theorem plan_ok (k n m : Nat) (hn : n+1 ≤ k) (hm : m+1 ≤ k)
    (a : Hit r u.amp n) (b : Hit r u.dev m) : Good r u (plan r k n m hn hm) := by
  have small : r.ε < 1/2 := by
    unfold Hit at a
    rw [orbit] at a
    linarith [u.amp.cap (orbit u.amp r.δ n)]
  rintro s t ⟨⟨hp,h⟩,he⟩ y hy
  subst t
  change |y - θ s.pos| ≤ r.ε at hy
  obtain ⟨yl,yu⟩ := abs_le.mp hy
  dsimp only [device]
  rcases h with ⟨ht,hd,ha⟩ | ⟨ht,ha,hd⟩
  · rw [if_pos (by linarith : y < 1/2)]
    apply arm_ok r u hn s _ (by decide)
    intro z hz
    change |z - ((pulse u)^[n+1] s.neg).α| ≤ r.ε at hz
    rw [(pulses u _ _).1] at hz
    rw [decide_eq_true_eq, scalarQ]
    constructor
    · intro hz'
      refine ⟨⟨hp,by linarith⟩,ha.resolve_right ?_,hd⟩
      intro hδ
      have gap := lt_of_lt_of_le a (orbit_mono u.amp (n+1) hδ)
      change 2*r.ε < orbit u.amp s.neg.α (n+1) at gap
      linarith [(abs_le.mp hz).1]
    · rintro ⟨_,e,_⟩
      rw [e,orbit_zero] at hz
      linarith [(abs_le.mp hz).2]
  · rw [if_neg (by linarith : ¬ y < 1/2)]
    apply arm_ok r u hm s _ (by decide)
    intro z hz
    let c := (pulse u)^[m+1] s.neg
    change |z - θ c| ≤ r.ε at hz
    obtain ⟨zl,zu⟩ := abs_le.mp hz
    have e : dist c = orbit u.dev (dist s.neg) (m+1) := (pulses u _ _).2
    change decide (r.ε < |z - 1/2|) = true ↔ Q s
    rw [decide_eq_true_eq, scalarQ]
    constructor
    · intro hz'
      refine ⟨⟨hp,by linarith⟩,ha,fun hθ => ?_⟩
      rw [show dist s.neg = 0 by simp [dist,hθ],orbit_zero] at e
      have h0 := abs_eq_zero.mp e
      exact hz'.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
    · rintro ⟨_,_,hne⟩
      have gap := lt_of_lt_of_le b (orbit_mono u.dev (m+1)
        (hd.resolve_left (fun h0 => hne (sub_eq_zero.mp (abs_eq_zero.mp h0)))))
      change 2*r.ε < orbit u.dev (dist s.neg) (m+1) at gap
      rw [← e] at gap
      by_contra! bad
      obtain ⟨l,v⟩ := abs_le.mp bad
      exact gap.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

def Pair {k} (t : Policy Test ℝ k) (c a b : Side) :=
  Correct (device r u) t ⟨c,a⟩ True ∧ Correct (device r u) t ⟨c,b⟩ False

theorem advance {k} {t : ℝ → Policy Test ℝ k} {c a b : Side}
    (h : Pair r u (.ask tag t) c a b) :
    Pair r u (t (θ c)) spent (pulse u a) (pulse u b) :=
  ⟨h.1 _ (exact_allowed r ⟨c,a⟩ tag),h.2 _ (exact_allowed r ⟨c,b⟩ tag)⟩

theorem terminal {k} {t : ℝ → Policy Test ℝ k} {c a b : Side} {q : Test}
    (h : Pair r u (.ask q t) c a b) (hq : q ≠ tag) :
    2*r.ε < |signal ⟨c,a⟩ q - signal ⟨c,b⟩ q| := by
  by_contra! bad
  obtain ⟨l,v⟩ := abs_le.mp bad
  let y := (signal ⟨c,a⟩ q + signal ⟨c,b⟩ q)/2
  have eq : step u ⟨c,a⟩ q = step u ⟨c,b⟩ q := by
    cases q <;> first | rfl | contradiction
  have ha := h.1 y (show |y - signal ⟨c,a⟩ q| ≤ r.ε from
    abs_le.mpr ⟨by unfold y; linarith,by unfold y; linarith⟩)
  have hb := h.2 y (show |y - signal ⟨c,b⟩ q| ≤ r.ε from
    abs_le.mpr ⟨by unfold y; linarith,by unfold y; linarith⟩)
  simp only [device,eq] at ha hb
  exact incompatible _ _ _ ⟨ha,hb⟩

/-- Follow the exact common tag history until the first destructive read. -/
theorem necessary {k} {t : Policy Test ℝ k} {c a b : Side}
    (h : Pair r u t c a b) :
    ∃ n, n+1 ≤ k ∧
      (2*r.ε < |((pulse u)^[n] a).α - ((pulse u)^[n] b).α| ∨
       2*r.ε < |θ ((pulse u)^[n] a) - θ ((pulse u)^[n] b)|) := by
  induction t generalizing c a b with
  | stop => exact False.elim (h.2.mp (h.1.mpr trivial))
  | ask q t ih =>
    cases q with
    | power => exact ⟨0, by omega, Or.inl (terminal r u h (by decide))⟩
    | shape => exact ⟨0, by omega, Or.inr (terminal r u h (by decide))⟩
    | tag =>
      obtain ⟨n,hn,g⟩ := ih _ (advance r u h)
      exact ⟨n+1,by omega,by simpa only [Function.iterate_succ_apply] using g⟩

def weak : Side := ⟨r.δ,fun _ => 0,⟨r.pos.le,by linarith [r.bound]⟩,
  fun _ => ⟨le_rfl,zero_le_one⟩⟩

theorem pairs {k} {t : Policy Test ℝ k} (h : Good r u t) :
    Pair r u t leftTag leftTag (weak r) ∧ Pair r u t rightTag (edge r) spent := by
  have hp := r.pos
  have bd := r.bound
  have pos (s : State) (hs : prior r s ∧ Q s) : Correct (device r u) t s True :=
    (eq_true hs.2) ▸ h s s ⟨hs.1,rfl⟩
  have neg (s : State) (hs : prior r s ∧ ¬ Q s) : Correct (device r u) t s False :=
    (eq_false hs.2) ▸ h s s ⟨hs.1,rfl⟩
  refine ⟨⟨pos _ ?_,neg _ ?_⟩,⟨pos _ ?_,neg _ ?_⟩⟩
  all_goals rw [scalarQ]
  all_goals norm_num [prior, dist, θ, leftTag, rightTag, weak, spent, neutralΘ, pole, edge,
    abs_of_pos hp]
  all_goals grind

theorem must_tag {k} {q} {t : ℝ → Policy Test ℝ k}
    (h : Good r u (.ask q t)) : q = tag := by
  obtain ⟨l,v⟩ := pairs r u h
  have z : ¬ 2*r.ε < |(0:ℝ) - 0| := by simp; linarith [r.noise]
  cases q with
  | tag => rfl
  | power => exact False.elim (z (terminal r u v (by decide)))
  | shape => exact False.elim (z (terminal r u l (by decide)))

theorem sameθ {a b : Side} (h : θ a = θ b) (n : Nat) :
    θ ((pulse u)^[n] a) = θ ((pulse u)^[n] b) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change 1/2 - u.dev.f (dist _) = 1/2 - u.dev.f (dist _)
    unfold dist
    rw [ih]

theorem gaps (n : Nat) :
    (|((pulse u)^[n] leftTag).α - ((pulse u)^[n] (weak r)).α| = orbit u.amp r.δ n ∧
     θ ((pulse u)^[n] leftTag) = θ ((pulse u)^[n] (weak r))) ∧
    (((pulse u)^[n] (edge r)).α = ((pulse u)^[n] spent).α ∧
     |θ ((pulse u)^[n] (edge r)) - θ ((pulse u)^[n] spent)| = orbit u.dev r.δ n) := by
  have z : dist spent = 0 := by norm_num [dist,θ,spent,neutralΘ]
  have e : dist (edge r) = r.δ := by
    norm_num [dist,θ,edge,pole, abs_of_pos r.pos]
  have neu := (pulses u n spent).2
  rw [z,orbit_zero] at neu
  have he := sub_eq_zero.mp (abs_eq_zero.mp neu)
  refine ⟨⟨?_,sameθ u (a := leftTag) (b := weak r) rfl n⟩,⟨?_,?_⟩⟩
  · rw [(pulses u _ _).1,(pulses u _ _).1]
    change |orbit u.amp 0 n - orbit u.amp r.δ n| = _
    have h : orbit u.amp 0 n ≤ orbit u.amp r.δ n := orbit_mono _ n r.pos.le
    rw [orbit_zero] at h
    rw [orbit_zero,zero_sub,abs_neg,abs_of_nonneg h]
  · rw [(pulses u _ _).1,(pulses u _ _).1]; rfl
  · rw [he,← e]
    exact (pulses u n (edge r)).2

theorem exact_budget (k : Nat) :
    Win (device r u) Q (start (prior r)) k ↔ Reach r u.amp k ∧ Reach r u.dev k := by
  rw [win_iff]
  constructor
  · rintro ⟨t,h⟩
    change Good r u t at h
    obtain ⟨l,v⟩ := pairs r u h
    cases t with
    | stop => exact False.elim (l.2.mp (l.1.mpr trivial))
    | ask q t =>
      obtain rfl := must_tag r u h
      obtain ⟨n,hn,a⟩ := necessary r u (advance r u l)
      obtain ⟨m,hm,b⟩ := necessary r u (advance r u v)
      simp only [← Function.iterate_succ_apply] at a b
      rw [(gaps r u (n+1)).1.1,(gaps r u (n+1)).1.2,sub_self,abs_zero] at a
      rw [(gaps r u (m+1)).2.2,(gaps r u (m+1)).2.1,sub_self,abs_zero] at b
      exact ⟨⟨n,by omega,a.resolve_right (by linarith [r.noise])⟩,
        ⟨m,by omega,b.resolve_left (by linarith [r.noise])⟩⟩
  · rintro ⟨⟨n,hn,a⟩,⟨m,hm,b⟩⟩
    cases k with
    | zero => omega
    | succ k => exact ⟨_,plan_ok r u k n m (by omega) (by omega) a b⟩

theorem fixed_obstruction {k l} {t : Policy Test ℝ k} {c a b : Side}
    (g : Follows l t) (h : Pair r u t c a b) :
    (θ a = θ b → firstTest l = some power) ∧
    (a.α = b.α → firstTest l = some shape) := by
  induction g generalizing c a b with
  | leaf => exact False.elim (h.2.mp (h.1.mpr trivial))
  | @node k q l t hg ih =>
    cases q with
    | shape =>
      refine ⟨fun e => ?_,fun _ => rfl⟩
      have v : 2*r.ε < |θ a - θ b| := terminal r u h (by decide)
      rw [e,sub_self,abs_zero] at v
      linarith [r.noise]
    | power =>
      refine ⟨fun _ => rfl,fun e => ?_⟩
      have v : 2*r.ε < |a.α - b.α| := terminal r u h (by decide)
      rw [e,sub_self,abs_zero] at v
      linarith [r.noise]
    | tag =>
      obtain ⟨l,v⟩ := ih _ (advance r u h)
      exact ⟨fun e => l (sameθ u e 1), fun e => v (congrArg u.amp.f e)⟩

theorem no_fixed {k l} {t : Policy Test ℝ k} (g : Follows l t) : ¬ Good r u t := by
  intro h
  obtain ⟨a,b⟩ := pairs r u h
  have e := (fixed_obstruction r u g a).1 rfl
  have d := (fixed_obstruction r u g b).2 rfl
  rw [e] at d
  contradiction

/-- Without continuity, the invariant cut may have to exclude its endpoint. -/
def Barrier (L : Law) :=
  ∃ b : ℝ, b ≤ 2*r.ε ∧
    ((L.f r.δ ≤ b ∧ L.f b ≤ b) ∨
     (L.f r.δ < b ∧ ∀ x, x < b → L.f x < b))

theorem barrier_iff (L : Law) : Barrier r L ↔ ∀ n, ¬ Hit r L n := by
  constructor
  · rintro ⟨b,hb,⟨hi,hf⟩ | ⟨hi,hf⟩⟩ n
    · have bound : orbit L r.δ (n+1) ≤ b := by
        induction n with
        | zero => exact hi
        | succ n ih => exact le_trans (L.mono ih) hf
      exact not_lt.mpr (bound.trans hb)
    · have bound : orbit L r.δ (n+1) < b := by
        induction n with
        | zero => exact hi
        | succ n ih => exact hf _ ih
      exact not_lt.mpr (bound.le.trans hb)
  · intro h
    let S := Set.range (fun n => orbit L r.δ (n+1))
    have mem (n : Nat) : orbit L r.δ (n+1) ∈ S := ⟨n,rfl⟩
    have bound : ∀ x ∈ S, x ≤ 2*r.ε := by
      rintro _ ⟨n,rfl⟩
      exact not_lt.mp (h n)
    have ub : BddAbove S := ⟨_,bound⟩
    have ne : S.Nonempty := ⟨_,mem 0⟩
    have le (n : Nat) := le_csSup ub (mem n)
    refine ⟨sSup S,csSup_le ne bound,?_⟩
    by_cases e : sSup S ∈ S
    · obtain ⟨n,hn⟩ := e
      change orbit L r.δ (n+1) = sSup S at hn
      exact Or.inl ⟨le 0,by rw [← hn] ; exact (le (n+1)).trans hn.ge⟩
    · have lt (n : Nat) : orbit L r.δ (n+1) < sSup S :=
        lt_of_le_of_ne (le n) (fun he => e (he ▸ mem n))
      refine Or.inr ⟨lt 0,?_⟩
      intro x hx
      obtain ⟨y,⟨n,rfl⟩,hy⟩ := exists_lt_of_lt_csSup ne hx
      exact lt_of_le_of_lt (L.mono hy.le) (lt (n+1))

theorem permanent :
    (∀ k, Lose (device r u) Q (start (prior r)) k) ↔
      Barrier r u.amp ∨ Barrier r u.dev := by
  simp only [lose_iff,exact_budget,barrier_iff]
  constructor
  · intro h
    by_contra! bad
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := bad
    exact h (max i j + 2) ⟨⟨i,by omega,hi⟩,⟨j,by omega,hj⟩⟩
  · rintro (l | v) k ⟨⟨i,_,hi⟩,⟨j,_,hj⟩⟩
    · exact l i hi
    · exact v j hj

theorem noiseless (h : r.ε = 0) :
    (∃ k, Win (device r u) Q (start (prior r)) k) ↔
      0 < u.amp.f r.δ ∧ 0 < u.dev.f r.δ := by
  have hit (L : Law) : Hit r L 0 ↔ 0 < L.f r.δ := by simp [Hit,h,orbit]
  have need (L : Law) (k) (w : Reach r L k) : 0 < L.f r.δ := by
    obtain ⟨n,_,hn⟩ := w
    by_contra! bad
    exact (barrier_iff r L).mp ⟨0,by simp [h],Or.inl ⟨bad,L.zero.le⟩⟩ n hn
  simp only [exact_budget]
  exact ⟨fun ⟨k,a,b⟩ => ⟨need _ k a,need _ k b⟩,
    fun ⟨a,b⟩ => ⟨2,⟨0,le_rfl,(hit _).mpr a⟩,⟨0,le_rfl,(hit _).mpr b⟩⟩⟩

theorem collapse :
    (pulse u leftTag = pulse u (weak r) ↔ u.amp.f r.δ = 0) ∧
    (pulse u (edge r) = pulse u spent ↔ u.dev.f r.δ = 0) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := gaps r u 1
  simp only [Function.iterate_one, orbit] at a b c d
  have ext (x y : Side) : x = y ↔ x.α = y.α ∧ θ x = θ y := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl⟩
    · intro h
      apply channelProbeSignature_injective
      rw [channelProbeSignature_eq,channelProbeSignature_eq]
      exact Prod.ext h.1 h.2
  rw [ext,ext (pulse u (edge r)),← a,← d,abs_eq_zero,abs_eq_zero,
    sub_eq_zero,sub_eq_zero]
  exact ⟨⟨And.left,fun e => ⟨e,b⟩⟩,⟨And.right,fun e => ⟨c,e⟩⟩⟩

def First (L : Law) (n : Nat) := Hit r L n ∧ ∀ i, i < n → ¬ Hit r L i

theorem minimum {i j} (a : First r u.amp i) (b : First r u.dev j) (k : Nat) :
    Win (device r u) Q (start (prior r)) k ↔ max i j + 2 ≤ k := by
  rw [exact_budget]
  constructor
  · rintro ⟨⟨m,hm,ma⟩,⟨n,hn,nb⟩⟩
    have h : ¬ m < i := fun e => a.2 m e ma
    have g : ¬ n < j := fun e => b.2 n e nb
    omega
  · intro h
    exact ⟨⟨i,by omega,a.1⟩,⟨j,by omega,b.1⟩⟩

/-- Same nonlinear law at every step; no counter is added to the state. -/
def boost : Law where
  f x := min (1/2) (2*x)
  mono _ _ h := min_le_min le_rfl (by linarith)
  zero := by norm_num
  cap _ := min_le_left _ _

def tiny : Nat → ℝ
  | 0 => 1/4
  | n+1 => tiny n / 2

theorem tiny_range (n : Nat) : 0 < tiny n ∧ tiny n ≤ 1/4 := by
  induction n with
  | zero => norm_num [tiny]
  | succ n ih => rw [tiny]; constructor <;> linarith [ih.1,ih.2]

def family (n : Nat) : Setting :=
  ⟨tiny n,1/8,(tiny_range n).1,by linarith [(tiny_range n).2],by norm_num⟩

theorem delay (n : Nat) : First (family n) boost n := by
  induction n with
  | zero =>
    constructor
    · norm_num [Hit,family,tiny,orbit,boost]
    · intro i hi; omega
  | succ n ih =>
    have e : boost.f (tiny (n+1)) = tiny n := by
      change min (1/2) (2*(tiny n / 2)) = tiny n
      rw [show 2*(tiny n/2) = tiny n by ring, min_eq_right (by linarith [(tiny_range n).2])]
    have shift (i : Nat) : Hit (family (n+1)) boost (i+1) ↔ Hit (family n) boost i := by
      unfold Hit
      simp only [family, ← orbit_shift boost (tiny (n+1)), e]
    refine ⟨(shift n).mpr ih.1,?_⟩
    rintro (_ | i) hi
    · change ¬ 2*(1/8:ℝ) < boost.f (tiny (n+1))
      rw [e]
      linarith [(tiny_range n).2]
    · exact mt (shift i).mp (ih.2 i (by omega))

theorem arbitrary_budget (n k : Nat) :
    Win (device (family n) ⟨boost,boost⟩) Q (start (prior (family n))) k ↔ n+2 ≤ k := by
  simpa only [max_self] using minimum (family n) ⟨boost,boost⟩ (delay n) (delay n) k

/-- A monotone jump makes closed barriers alone incomplete. -/
def jump : Law where
  f x := if x ≤ 0 then 0 else if x < 1/4 then (x + 1/4)/2 else 1/2
  mono := by intro x y h; dsimp only; split_ifs <;> linarith
  zero := by simp
  cap := by intro x; split_ifs <;> linarith

theorem open_only :
    Barrier (family 1) jump ∧
    ¬ ∃ b : ℝ, b ≤ 2*(family 1).ε ∧ jump.f (family 1).δ ≤ b ∧ jump.f b ≤ b := by
  constructor
  · refine ⟨1/4,by norm_num [family],Or.inr ⟨by norm_num [family,tiny,jump],?_⟩⟩
    intro x hx
    simp only [jump]
    split_ifs <;> linarith
  · rintro ⟨b,hb,hi,hf⟩
    norm_num [family,tiny,jump] at hb hi hf
    split_ifs at hf <;> linarith

end
end Nullivance.Recognition.Destructive.Cross
