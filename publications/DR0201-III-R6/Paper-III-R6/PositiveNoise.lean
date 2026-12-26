import CutRecognition

/- Paper III R3: finite stopping on one stored noisy report. -/
namespace Nullivance.PaperIII
open Generative Continuous Recognition FoundationsI
noncomputable section

abbrev Port := Bool × Bool
abbrev Report := Port → ℝ
abbrev Stage := Report → Option Bool

variable {S : Type} (o : S → Report) (P : S → Prop) (ε : ℝ)

def MenuRead := ∃ D : Set ℝ, D.Finite ∧ Decodes o P ε D

def Determined (D : Set ℝ) (f : Stage) :=
  ∀ y w, bits D y = bits D w → f y = f w

def Wins (f : ℕ → Stage) :=
  (∀ n, ∃ D : Set ℝ, D.Finite ∧ Determined D (f n)) ∧
  ∀ s y, near ε y (o s) →
    (∃ n b, f n y = some b) ∧
    ∀ n b, f n y = some b → (b = true ↔ P s)

def Adaptive := ∃ f, Wins o P ε f

def Schedule :=
  ∃ D : ℕ → Set ℝ, (∀ n, (D n).Finite) ∧
    ∀ s y, near ε y (o s) → ∃ n, ∀ t w, near ε w (o t) →
      bits (D n) y = bits (D n) w → (P s ↔ P t)

theorem schedule_iff : Adaptive o P ε ↔ Schedule o P ε := by
  classical
  constructor
  · rintro ⟨f,h,hf⟩
    choose D hd hm using h
    refine ⟨D,hd,?_⟩
    intro s y hy
    obtain ⟨⟨n,b,hb⟩,hs⟩ := hf s y hy
    refine ⟨n,?_⟩
    intro t w hw eq
    rw [hm n y w eq] at hb
    exact (hs n b ((hm n y w eq).trans hb)).symm.trans ((hf t w hw).2 n b hb)
  · rintro ⟨D,hd,h⟩
    let valid := fun n (c : Port → D n → Prop) (b : Bool) =>
      ∀ t w, near ε w (o t) → c = bits (D n) w → (b = true ↔ P t)
    let pick := fun n (c : Port → D n → Prop) =>
      if e : ∃ b, valid n c b then some (Classical.choose e) else none
    refine ⟨fun n y => pick n (bits (D n) y),fun n =>
      ⟨D n,hd n,fun _ _ eq => congrArg (pick n) eq⟩,?_⟩
    intro s y hy
    constructor
    · obtain ⟨n,hn⟩ := h s y hy
      have h₁ : ∃ b, valid n (bits (D n) y) b :=
        ⟨decide (P s),fun t w hw eq => decide_eq_true_iff.trans (hn t w hw eq)⟩
      exact ⟨n,_,dif_pos h₁⟩
    · intro n b hb
      change pick _ _ = _ at hb
      unfold pick at hb
      split at hb
      · rename_i he
        cases hb
        exact (Classical.choose_spec he) s y hy rfl
      · contradiction


theorem adaptive_local (h : Adaptive o P ε) : LocalRead o P ε := by
  obtain ⟨D,hd,hc⟩ := (schedule_iff o P ε).mp h
  intro s y hy
  obtain ⟨n,k⟩ := hc s y hy
  exact ⟨D n,hd n,k⟩

theorem bounded_menu {f : ℕ → Stage} (h : Wins o P ε f) (N : ℕ)
    (bound : ∀ s y, near ε y (o s) → ∃ n ≤ N, ∃ b, f n y = some b) :
    MenuRead o P ε := by
  choose D hd hm using h.1
  let U := ⋃ i ∈ Set.Iic N, D i
  have hu : U.Finite := (Set.finite_Iic N).biUnion fun n _ => hd n
  refine ⟨U,hu,fun c => ∃ t w, P t ∧ near ε w (o t) ∧ bits U w = c,?_⟩
  intro s y hy
  refine ⟨?_,fun hp => ⟨s,y,hp,hy,rfl⟩⟩
  rintro ⟨t,w,ht,hw,eq⟩
  obtain ⟨n,hn,b,hb⟩ := bound s y hy
  have same : bits (D n) w = bits (D n) y := by
    funext i r
    exact congrFun (congrFun eq i) ⟨r.val,Set.mem_iUnion₂.mpr ⟨n,hn,r.property⟩⟩
  exact ((h.2 s y hy).2 n b hb).mp
    (((h.2 t w hw).2 n b ((hm n w y same).trans hb)).mpr ht)

theorem strict_iff (he : 0 ≤ ε) :
    (Adaptive o P ε ∧ ¬ MenuRead o P ε) ↔
    Schedule o P ε ∧ ∀ D : Set ℝ, D.Finite →
      ∃ s t, P s ∧ ¬ P t ∧ ∀ i, ¬ Split D ε (o s i) (o t i) := by
  rw [schedule_iff,MenuRead]
  simp only [cuts_iff _ _ he]
  push Not
  rfl


structure Arms where
  L : Bool → Set ℝ
  unit : ∀ b x, x ∈ L b → InUnit x
  nz : ∀ y ∈ L false, y ≠ 0
  nonneutral : ∀ x ∈ L true, x ≠ 1/2

variable (B : Arms)
abbrev ArmState := (b : Bool) × B.L b

def armChannel (s : ArmState B) : Channel scalarProbeFrame :=
  let h := B.unit s.1 s.2.val s.2.property
  if s.1 then zeroSide (scalar s.2.val) (fun _ => h)
  else ⟨s.2.val,scalar 0,h,fun _ => by norm_num [scalar,InUnit]⟩

def original (s : ArmState B) : GenState scalarProbeFrame :=
  ⟨armChannel B s,armChannel B s⟩

def sensor (s : ArmState B) := readings (original B s)
def qArm (s : ArmState B) := (original B s).Quasivant

theorem arm_label (s : ArmState B) : qArm B s ↔ s.1 = true := by
  rcases s with ⟨_|_,v⟩
  · exact ⟨fun p => (B.nz _ v.property p.1.1).elim,fun h => by cases h⟩
  · have hn := mt (scalar_eq v.val).mp (B.nonneutral _ v.property)
    exact ⟨fun _ => rfl,fun _ => ⟨⟨rfl,hn⟩,⟨rfl,hn⟩⟩⟩

theorem arm_read (s : ArmState B) (i j : Bool) :
    sensor B s (i,j) = if j = s.1 then 0 else s.2.val := by
  rcases s with ⟨_|_,v⟩
  · cases j
    · cases i <;> exact scalar_g 0 (by norm_num [InUnit])
    · cases i <;> rfl
  · cases j
    · cases i <;> exact scalar_g _ (B.unit true _ v.property)
    · cases i <;> rfl

def Clear (b : Bool) := ∀ x ∈ B.L b, 2*ε < x
def Buffer (b : Bool) := ∃ u, ε < u ∧ ∀ x ∈ B.L b, u ≤ x-ε

theorem edge_approx (he : 0 ≤ ε) (b : Bool) (h : ¬ Buffer ε B b)
    {D : Set ℝ} (hd : D.Finite) :
    ∃ s : ArmState B, s.1 = b ∧ ∃ w, near ε w (sensor B s) ∧
      bits D (fun _ : Port => ε) = bits D w := by
  obtain ⟨u,hu,hu'⟩ := first_cut hd ε 0
  have bad : ¬ ∀ x ∈ B.L b, u ≤ x-ε := fun hh => h ⟨u,by linarith,hh⟩
  push Not at bad
  obtain ⟨x,hx,hbad⟩ := bad
  obtain ⟨w,hw,eq⟩ := slide he (B.unit b x hx).1
    (show ¬ Hit D ε 0 x from fun hh => (not_le.mpr hbad) (hu' x hh))
  refine ⟨⟨b,⟨x,hx⟩⟩,rfl,fun i => if i.2 = b then ε else w,?_,?_⟩
  · rintro ⟨i,j⟩
    rw [arm_read]
    change |(if j = b then ε else w) - (if j = b then 0 else x)| ≤ ε
    split
    · simp [abs_of_nonneg he]
    · exact hw
  · funext i r
    change (r.val ≤ ε) = (r.val ≤ if i.2 = b then ε else w)
    split
    · rfl
    · simpa using propext (eq r)


def activePort (b : Bool) : Port := (true,!b)

theorem inactive {s : ArmState B} {w : Report} (hw : near ε w (sensor B s))
    {b : Bool} (hne : s.1 ≠ b) : w (activePort b) ≤ ε := by
  have h := (abs_le.mp (hw (true,!b))).2
  rw [arm_read,if_pos (show (!b) = s.1 by cases b <;> cases hs : s.1 <;> simp_all)] at h
  simpa [activePort] using h

theorem active {s : ArmState B} {w : Report} (hw : near ε w (sensor B s)) :
    s.2.val-ε ≤ w (activePort s.1) := by
  have h := (abs_le.mp (hw (true,!s.1))).1
  rw [arm_read,if_neg (show (!s.1) ≠ s.1 by cases s.1 <;> decide)] at h
  unfold activePort
  linarith

theorem hit_label {s : ArmState B} {w : Report} (hw : near ε w (sensor B s))
    {b : Bool} {u : ℝ} (hu : ε < u) (h : u ≤ w (activePort b)) : s.1 = b :=
  Classical.byContradiction fun hn => (not_le.mpr hu) (h.trans (inactive ε B hw hn))

theorem buffer_menu (b : Bool) (h : Buffer ε B b) :
    MenuRead (sensor B) (qArm B) ε := by
  obtain ⟨u,hu,hb⟩ := h
  refine ⟨{u},by simp,fun c => (c (activePort b) ⟨u,rfl⟩ ↔ b = true),?_⟩
  intro s w hw
  have hh : u ≤ w (activePort b) ↔ s.1 = b := by
    refine ⟨hit_label ε B hw hu,?_⟩
    intro heq
    subst b
    exact le_trans (hb _ s.2.property) (active ε B hw)
  change (u ≤ w (activePort b) ↔ b = true) ↔ _
  rw [hh,arm_label]
  cases b <;> cases s.1 <;> simp

theorem fork_menu (he : 0 ≤ ε) :
    MenuRead (sensor B) (qArm B) ε ↔ ∃ b, Buffer ε B b := by
  constructor
  · rintro ⟨D,hd,d,h⟩
    by_contra! bad
    obtain ⟨s,hs,w,hw,ew⟩ := edge_approx ε B he true (bad true) hd
    obtain ⟨t,ht,y,hy,ey⟩ := edge_approx ε B he false (bad false) hd
    have a := (h s w hw).mpr ((arm_label B s).mpr hs)
    rw [← ew,ey] at a
    exact Bool.false_ne_true (ht.symm.trans ((arm_label B t).mp ((h t y hy).mp a)))
  · rintro ⟨b,h⟩
    exact buffer_menu ε B b h


theorem edge_report (he : 0 ≤ ε) (b : Bool) (h : ¬ Clear ε B b) :
    ∃ s : ArmState B, s.1 = b ∧ near ε (fun _ => ε) (sensor B s) := by
  unfold Clear at h
  push Not at h
  obtain ⟨x,hx,k⟩ := h
  refine ⟨⟨b,⟨x,hx⟩⟩,rfl,?_⟩
  rintro ⟨i,j⟩
  rw [arm_read]
  change |ε - (if j = b then 0 else x)| ≤ ε
  split
  · simp [abs_of_nonneg he]
  · exact abs_le.mpr ⟨by linarith,by linarith [(B.unit b x hx).1]⟩

theorem necessary_clear (he : 0 ≤ ε)
    (h : LocalRead (sensor B) (qArm B) ε)
    (hn : ¬ MenuRead (sensor B) (qArm B) ε) (b : Bool) : Clear ε B b := by
  by_contra bad
  obtain ⟨s,hs,hw⟩ := edge_report ε B he b bad
  obtain ⟨D,hd,hc⟩ := h s _ hw
  have no := mt (buffer_menu ε B (!b)) hn
  obtain ⟨t,ht,w,hy,eq⟩ := edge_approx ε B he (!b) no hd
  have e := hc t w hy eq
  rw [arm_label,arm_label,hs,ht] at e
  cases b <;> simp at e

def race (n : ℕ) (y : Report) : Option Bool :=
  if ε + cutAt n ≤ y (activePort true) then some true
  else if ε + cutAt n ≤ y (activePort false) then some false else none

theorem race_step (n : ℕ) :
    Determined {ε + cutAt n} (race ε n) := by
  intro y w eq
  have e (b : Bool) : ε + cutAt n ≤ y (activePort b) ↔ ε + cutAt n ≤ w (activePort b) :=
    Iff.of_eq (congrFun (congrFun eq (activePort b)) ⟨_,rfl⟩)
  simp only [race,e]

theorem race_exact (s : ArmState B) (w : Report) (hw : near ε w (sensor B s)) (n : ℕ) :
    race ε n w = if ε + cutAt n ≤ w (activePort s.1) then some s.1 else none := by
  have hp : ε < ε + cutAt n := by
    have k : 0 < cutAt n := by unfold cutAt; positivity
    linarith
  cases hb : s.1
  · have hn : ¬ ε + cutAt n ≤ w (activePort true) :=
      fun h => Bool.false_ne_true (hb.symm.trans (hit_label ε B hw hp h))
    simp [race,hn]
  · have hn : ¬ ε + cutAt n ≤ w (activePort false) :=
      fun h => Bool.false_ne_true ((hit_label ε B hw hp h).symm.trans hb)
    simp [race,hn]

theorem race_wins (h : ∀ b, Clear ε B b) : Wins (sensor B) (qArm B) ε (race ε) := by
  refine ⟨fun n => ⟨{ε + cutAt n},by simp,race_step ε n⟩,?_⟩
  intro s w hw
  constructor
  · have hd : 0 < s.2.val-2*ε := sub_pos.mpr (h _ _ s.2.property)
    obtain ⟨n,hn⟩ := exists_nat_gt (1/(s.2.val-2*ε))
    have hcut : cutAt n < s.2.val-2*ε := by
      unfold cutAt
      apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      rw [mul_comm]
      exact (div_lt_iff₀ hd).mp (by linarith)
    refine ⟨n,s.1,?_⟩
    rw [race_exact ε B s w hw,if_pos (by linarith [active ε B hw])]
  · intro n b hb
    rw [race_exact ε B s w hw] at hb
    split at hb
    · cases hb; exact (arm_label B s).symm
    · contradiction

theorem fork_gap (he : 0 ≤ ε) :
    (Adaptive (sensor B) (qArm B) ε ∧ ¬ MenuRead (sensor B) (qArm B) ε) ↔
      ∀ b, Clear ε B b ∧ ¬ Buffer ε B b := by
  constructor
  · rintro ⟨h,k⟩ b
    exact ⟨necessary_clear ε B he (adaptive_local _ _ _ h) k b,mt (buffer_menu ε B b) k⟩
  · intro h
    refine ⟨⟨race ε,race_wins ε B (fun b => (h b).1)⟩,?_⟩
    intro hf
    obtain ⟨b,hb⟩ := (fork_menu ε B he).mp hf
    exact (h b).2 hb


theorem fork_real (he : 0 ≤ ε) :
    robust (sensor B) (qArm B) ε ↔ ∃ b, Clear ε B b := by
  constructor
  · rintro ⟨d,hd⟩
    by_contra! bad
    obtain ⟨s,hs,hy⟩ := edge_report ε B he true (bad true)
    obtain ⟨t,ht,hw⟩ := edge_report ε B he false (bad false)
    have eq := (hd s _ hy).symm.trans (hd t _ hw)
    rw [arm_label,arm_label,hs,ht] at eq
    simp at eq
  · rintro ⟨b,h⟩
    refine ⟨fun w => (ε < w (activePort b) ↔ b = true),?_⟩
    intro s w hw
    have hh : ε < w (activePort b) ↔ s.1 = b := by
      refine ⟨fun hu => hit_label ε B hw hu le_rfl,?_⟩
      intro heq
      subst b
      linarith [active ε B hw,h _ s.2.property]
    change (ε < w (activePort b) ↔ b = true) ↔ _
    rw [hh,arm_label]
    cases b <;> cases s.1 <;> simp

/-- A single prior with critical error q. -/
def tuned (q : ℝ) (hq : 0 ≤ q) : Arms where
  L _ := {x | 2*q < x ∧ x ≤ 1 ∧ x ≠ 1/2}
  unit := fun _ _ h => ⟨by linarith [h.1],h.2.1⟩
  nz := fun _ h => by linarith [h.1]
  nonneutral := fun _ h => h.2.2

theorem tuned_small {q : ℝ} (hq : 0 ≤ q) (lt : q < 1/2) (b : Bool)
    {u : ℝ} (hu : 2*q < u) : ∃ x ∈ (tuned q hq).L b, x < u := by
  let z := min u 1
  have hz : 2*q < z := lt_min hu (by linarith)
  have h₁ : z ≤ u := min_le_left _ _
  have h₂ : z ≤ 1 := min_le_right _ _
  by_cases h : (2*q+z)/2 = 1/2
  · exact ⟨(2*q+(2*q+z)/2)/2,⟨by linarith,by linarith,by linarith⟩,by linarith⟩
  · exact ⟨(2*q+z)/2,⟨by linarith,by linarith,h⟩,by linarith⟩

theorem tuned_gap {q : ℝ} (hq : 0 ≤ q) (lt : q < 1/2) :
    Adaptive (sensor (tuned q hq)) (qArm (tuned q hq)) q ∧
    ¬ MenuRead (sensor (tuned q hq)) (qArm (tuned q hq)) q := by
  apply (fork_gap q _ hq).mpr
  intro b
  refine ⟨fun _ h => h.1,?_⟩
  rintro ⟨u,hu,h⟩
  obtain ⟨x,hx,k⟩ := tuned_small hq lt b (show 2*q < u+q by linarith)
  linarith [h x hx]

theorem tuned_above {q : ℝ} (hq : 0 ≤ q) (lt : q < 1/2) (h : q < ε) :
    ¬ robust (sensor (tuned q hq)) (qArm (tuned q hq)) ε := by
  rw [fork_real _ _ (by linarith)]
  rintro ⟨b,hb⟩
  obtain ⟨x,hx,k⟩ := tuned_small hq lt b (show 2*q < 2*ε by linarith)
  exact (not_lt.mpr k.le) (hb x hx)

theorem tuned_below {q : ℝ} (hq : 0 ≤ q) (h : ε < q) :
    MenuRead (sensor (tuned q hq)) (qArm (tuned q hq)) ε := by
  exact buffer_menu _ _ true ⟨q,h,fun _ hx => by linarith [hx.1]⟩


def UnitRange := ∀ (s : S) i, InUnit (o s i)

def mesh (N : ℕ) : Set ℝ :=
  (fun k : ℕ => (k:ℝ)/N) '' Set.Iic N

theorem mesh_finite (N : ℕ) : (mesh N).Finite :=
  (Set.finite_Iic N).image _

theorem mesh_hit {N : ℕ} {x z δ : ℝ} (hp : 0 < (N:ℝ))
    (hx : 0 ≤ x) (hz : z ≤ 1) (hd : 0 ≤ δ)
    (gap : 1 < (z-x-2*δ)*N) : Hit (mesh N) δ x z := by
  let k := ⌊(x+δ)*N⌋₊ + 1
  have lower : (x+δ)*N < (k:ℝ) := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have upper : (k:ℝ) ≤ (z-δ)*N := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ (x+δ)*N by positivity)]
  have kn : k ≤ N := by
    have t : (k:ℝ) ≤ N := upper.trans (by nlinarith)
    exact_mod_cast t
  exact ⟨_,⟨k,kn,rfl⟩,(lt_div_iff₀ hp).mpr lower,(div_le_iff₀ hp).mpr upper⟩

theorem finer_menu {δ : ℝ} (hu : UnitRange o) (hd : 0 ≤ δ) (hle : δ < ε)
    (h : robust o P ε) : MenuRead o P δ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(2*(ε-δ)))
  have hp : 0 < (N:ℝ) := lt_trans (one_div_pos.mpr (by linarith)) hN
  have hm := (div_lt_iff₀ (show 0 < 2*(ε-δ) by linarith)).mp hN
  refine ⟨mesh N,mesh_finite N,(cuts_iff _ _ hd _).mpr ?_⟩
  intro s t hs ht
  obtain ⟨i,hi⟩ := (noise_iff _ _ ε (by linarith)).mp h s t hs ht
  refine ⟨i,?_⟩
  rcases lt_abs.mp hi with a|a
  · exact Or.inr (mesh_hit hp (hu t i).1 (hu s i).2 hd
      (by linarith [mul_lt_mul_of_pos_right a hp]))
  · exact Or.inl (mesh_hit hp (hu s i).1 (hu t i).2 hd
      (by linarith [mul_lt_mul_of_pos_right a hp]))

theorem one_radius {δ : ℝ} (hu : UnitRange o) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (h : Adaptive o P ε ∧ ¬ MenuRead o P ε)
    (k : Adaptive o P δ ∧ ¬ MenuRead o P δ) : ε = δ := by
  rcases lt_trichotomy ε δ with a|a|a
  · exact (h.2 (finer_menu _ _ _ hu he a (local_real (adaptive_local _ _ _ k.1)))).elim
  · exact a
  · exact (k.2 (finer_menu _ _ _ hu hd a (local_real (adaptive_local _ _ _ h.1)))).elim

theorem half_limit (hu : UnitRange o) (he : 1/2 ≤ ε)
    (h : Adaptive o P ε) : MenuRead o P ε := by
  obtain ⟨d,hd⟩ := local_real (adaptive_local _ _ _ h)
  refine ⟨∅,Set.finite_empty,fun _ => d (fun _ => 1/2),?_⟩
  intro s _ _
  apply hd
  intro i
  exact abs_le.mpr ⟨by linarith [(hu s i).2],by linarith [(hu s i).1]⟩

theorem readings_range {F : GenFrame} (f : S → GenState F) :
    UnitRange (fun s => readings (f s)) := by
  intro s i
  unfold readings
  let a := if i.1 then (f s).pos else (f s).neg
  change InUnit (if i.2 then a.α else g F a.Θ)
  split
  · exact a.α_mem
  · exact F.stab_mem _ (half a).Θ_mem

theorem possible_radius (he : 0 ≤ ε) :
    (∃ B : Arms, Adaptive (sensor B) (qArm B) ε ∧ ¬ MenuRead (sensor B) (qArm B) ε) ↔
    ε < 1/2 := by
  constructor
  · rintro ⟨B,h,k⟩
    exact lt_of_not_ge fun h₁ => k (half_limit (sensor B) _ _ (readings_range (original B)) h₁ h)
  · exact fun lt => ⟨_,tuned_gap he lt⟩


/-- Separation of a fixed report from all reports of another state. -/
def Blocks (D : Set ℝ) (y z : ℝ) :=
  ∃ r ∈ D, (y < r ∧ r ≤ z-ε) ∨ (z+ε < r ∧ r ≤ y)

def clip (y z : ℝ) := min (z+ε) (max (z-ε) y)

theorem clip_near (he : 0 ≤ ε) (y z : ℝ) : |clip ε y z - z| ≤ ε := by
  unfold clip
  have h := le_max_left (z-ε) y
  have k := le_min (show z-ε ≤ z+ε by linarith) h
  exact abs_le.mpr ⟨by linarith,by linarith [min_le_left (z+ε) (max (z-ε) y)]⟩

theorem clip_bits {D : Set ℝ} {y z : ℝ} (h : ¬ Blocks ε D y z) (r : D) :
    r.val ≤ y ↔ r.val ≤ clip ε y z := by
  unfold clip
  rw [le_min_iff,le_max_iff]
  exact ⟨fun a => ⟨le_of_not_gt (fun k => h ⟨_,r.property,Or.inr ⟨k,a⟩⟩),Or.inr a⟩,
    fun k => k.2.elim (fun b => le_of_not_gt (fun a => h ⟨_,r.property,Or.inl ⟨a,b⟩⟩)) id⟩

def Filterable :=
  ∃ D : ℕ → Set ℝ, (∀ n, (D n).Finite) ∧
    ∀ s y, near ε y (o s) → ∃ n, ∀ t, ¬ (P s ↔ P t) →
      ∃ i, Blocks ε (D n) (y i) (o t i)

theorem filter_iff (he : 0 ≤ ε) : Adaptive o P ε ↔ Filterable o P ε := by
  rw [schedule_iff]
  constructor
  · rintro ⟨D,hd,h⟩
    refine ⟨D,hd,?_⟩
    intro s y hy
    obtain ⟨n,k⟩ := h s y hy
    refine ⟨n,?_⟩
    intro t ne
    by_contra! bad
    apply ne
    apply k t (fun i => clip ε (y i) (o t i)) (fun _ => clip_near ε he _ _)
    funext i r
    exact propext (clip_bits ε (bad i) r)
  · rintro ⟨D,hd,h⟩
    refine ⟨D,hd,?_⟩
    intro s y hy
    obtain ⟨n,k⟩ := h s y hy
    refine ⟨n,?_⟩
    intro t w hw eq
    by_contra ne
    obtain ⟨i,r,hr,hit⟩ := k t ne
    have e : r ≤ y i ↔ r ≤ w i := Iff.of_eq (congrFun (congrFun eq i) ⟨r,hr⟩)
    obtain ⟨l,u⟩ := abs_le.mp (hw i)
    rcases hit with ⟨a,b⟩|⟨a,b⟩
    · exact (not_le.mpr a) (e.mpr (by linarith))
    · linarith [e.mp b]


def ByRound (s : ArmState B) (N : ℕ) :=
  ∀ w, near ε w (sensor B s) → ∃ n ≤ N, race ε n w = some s.1

theorem race_cost (he : 0 ≤ ε) (s : ArmState B) (N : ℕ) :
    ByRound ε B s N ↔ cutAt N ≤ s.2.val-2*ε := by
  constructor
  · intro h
    let w : Report := fun i => sensor B s i - ε
    have hw : near ε w (sensor B s) := by
      intro i
      unfold w
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨n,hn,ha⟩ := h w hw
    rw [race_exact ε B s w hw] at ha
    split at ha
    · rename_i hk
      unfold w activePort at hk
      rw [arm_read,if_neg (show (!s.1) ≠ s.1 by cases s.1 <;> decide)] at hk
      have h₁ : cutAt N ≤ cutAt n := by
        unfold cutAt
        exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    · contradiction
  · intro h w hw
    refine ⟨N,le_rfl,?_⟩
    rw [race_exact ε B s w hw,if_pos (by linarith [active ε B hw])]


/-- One-query controllers: arbitrary memory and no finite-depth assumption.
In a query, yes is taken exactly when the inclusive bit is set. -/
inductive Instruction (A : Type)
  | halt (b : Bool)
  | ask (i : Port) (u : ℝ) (yes no : A)

variable {A : Type}
def execute (p : A → Instruction A) : ℕ → A → Stage
  | 0, _, _ => none
  | k+1, a, y =>
    match p a with
    | .halt b => some b
    | .ask i u yes no => execute p k (if u ≤ y i then yes else no) y

theorem finite_trace (p : A → Instruction A) (n : ℕ) (a : A) :
    ∃ D : Set ℝ, D.Finite ∧ Determined D (execute p n a) := by
  induction n generalizing a with
  | zero => exact ⟨∅,Set.finite_empty,fun _ _ _ => rfl⟩
  | succ n ih =>
    cases h : p a with
    | halt b => exact ⟨∅,Set.finite_empty,fun _ _ _ => by simp [execute,h]⟩
    | ask i u yes no =>
      obtain ⟨Y,hy,fy⟩ := ih yes
      obtain ⟨N,hn,fn⟩ := ih no
      refine ⟨insert u (Y ∪ N),(hy.union hn).insert _,?_⟩
      intro v w eq
      have eb : u ≤ v i ↔ u ≤ w i := Iff.of_eq (congrFun (congrFun eq i) ⟨u,by simp⟩)
      simp only [execute,h,eb]
      split
      · apply fy
        funext j r
        exact congrFun (congrFun eq j) ⟨_,Or.inr (Or.inl r.property)⟩
      · apply fn
        funext j r
        exact congrFun (congrFun eq j) ⟨_,Or.inr (Or.inr r.property)⟩

def Solves (p : A → Instruction A) (a : A) :=
  ∀ s y, near ε y (o s) →
    (∃ n b, execute p n a y = some b) ∧
    ∀ n b, execute p n a y = some b → (b = true ↔ P s)

theorem online_stage {p : A → Instruction A} {a : A} (h : Solves o P ε p a) :
    Wins o P ε (fun n => execute p n a) := ⟨fun n => finite_trace p n a,h⟩

abbrev Cursor := Bool ⊕ (ℕ × Bool)
def startAt (n : ℕ) : Cursor := .inr (n,true)

def driver : Cursor → Instruction Cursor
  | .inl b => .halt b
  | .inr (n,true) =>
    .ask (activePort true) (ε+cutAt n) (.inl true) (.inr (n,false))
  | .inr (n,false) =>
    .ask (activePort false) (ε+cutAt n) (.inl false) (startAt (n+1))

theorem advance (k n : ℕ) (y : Report) :
    execute (driver ε) (k+3) (startAt n) y =
      match race ε n y with
      | some b => some b
      | none => execute (driver ε) (k+1) (startAt (n+1)) y := by
  unfold race
  by_cases a : ε+cutAt n ≤ y (activePort true) <;>
    by_cases b : ε+cutAt n ≤ y (activePort false) <;> simp [execute,driver,startAt,a,b]


theorem driver_sound (s : ArmState B) (w : Report) (hw : near ε w (sensor B s))
    (k n : ℕ) (b : Bool) (h : execute (driver ε) k (startAt n) w = some b) : b = s.1 := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    match k with
    | 0 => contradiction
    | 1 => simp [execute,driver,startAt] at h
    | 2 =>
      by_cases ht : ε+cutAt n ≤ w (activePort true)
      · have he := hit_label ε B hw (show ε < ε+cutAt n by
          have hp : 0 < cutAt n := by unfold cutAt; positivity
          linarith) ht
        simp [execute,driver,startAt,ht] at h
        exact h.trans he.symm
      · simp [execute,driver,startAt,ht] at h
    | k+3 =>
      rw [advance,race_exact ε B s w hw] at h
      split_ifs at h
      · exact (Option.some.inj h).symm
      · exact ih (k+1) (by omega) (n+1) h

theorem driver_complete (s : ArmState B) (w : Report) (hw : near ε w (sensor B s))
    (k n : ℕ) (h : race ε (n+k) w = some s.1) :
    execute (driver ε) (2*k+3) (startAt n) w = some s.1 := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.add_zero] at h
    rw [advance,h]
  | succ k ih =>
    rw [advance,race_exact ε B s w hw]
    split_ifs
    · rfl
    · have e : n+k.succ = n+1+k := by omega
      rw [e] at h
      rw [show 2*k.succ+1 = 2*k+3 by omega]
      exact ih (n+1) h

theorem driver_solves (h : ∀ b, Clear ε B b) :
    Solves (sensor B) (qArm B) ε (driver ε) (startAt 0) := by
  intro s w hw
  constructor
  · obtain ⟨k,b,hb⟩ := ((race_wins ε B h).2 s w hw).1
    have hx := hb
    rw [race_exact ε B s w hw] at hx
    split at hx
    · cases hx
      exact ⟨_,_,driver_complete ε B s w hw k 0 (by simpa using hb)⟩
    · contradiction
  · intro n b hb
    rw [driver_sound ε B s w hw n 0 b hb,arm_label]

theorem online_gap (he : 0 ≤ ε) :
    ((∃ (A : Type) (p : A → Instruction A) (a : A), Solves (sensor B) (qArm B) ε p a) ∧
      ¬ MenuRead (sensor B) (qArm B) ε) ↔ ∀ b, Clear ε B b ∧ ¬ Buffer ε B b := by
  constructor
  · rintro ⟨⟨A,p,a,h⟩,hn⟩
    exact (fork_gap ε B he).mp ⟨⟨_,online_stage _ _ _ h⟩,hn⟩
  · intro h
    exact ⟨⟨Cursor,driver ε,startAt 0,driver_solves ε B (fun b => (h b).1)⟩,
      ((fork_gap ε B he).mpr h).2⟩


/- Compilation of arbitrary finite stages to individual tests. -/
abbrev TestBit := Port × ℝ
def yesAt (q : TestBit) (y : Report) := q.2 ≤ y q.1

theorem test_list {f : Stage} {D : Set ℝ} (hd : D.Finite) (h : Determined D f) :
    ∃ l : List TestBit, ∀ y w, (∀ q ∈ l, yesAt q y ↔ yesAt q w) → f y = f w := by
  classical
  let T := (Set.univ : Set Port) ×ˢ D
  have ht : T.Finite := Set.finite_univ.prod hd
  refine ⟨ht.toFinset.toList,?_⟩
  intro y w eq
  apply h
  funext i r
  exact propext (eq (i,r.val) (Finset.mem_toList.mpr
    (ht.mem_toFinset.mpr ⟨Set.mem_univ _,r.property⟩)))

abbrev Memory := ℕ × List TestBit × Set Report
def fresh (l : ℕ → List TestBit) (n : ℕ) : Memory := (n,l n,Set.univ)

def sampleOf (V : Set Report) : Report := by
  classical
  exact if h : V.Nonempty then Classical.choose h else fun _ => 0

theorem sample_mem {V : Set Report} (h : V.Nonempty) : sampleOf V ∈ V := by
  unfold sampleOf
  rw [dif_pos h]
  exact Classical.choose_spec h

def compileStages (f : ℕ → Stage) (l : ℕ → List TestBit) : Memory → Instruction Memory
  | (n,[],V) =>
    match f n (sampleOf V) with
    | some b => .halt b
    | none => .ask (true,true) 0 (fresh l (n+1)) (fresh l (n+1))
  | (n,q::qs,V) => .ask q.1 q.2 (n,qs,{w ∈ V | yesAt q w}) (n,qs,{w ∈ V | ¬ yesAt q w})

theorem compile_round (f : ℕ → Stage) (l : ℕ → List TestBit) (n k : ℕ)
    (y : Report) (qs : List TestBit) (V : Set Report) (hy : y ∈ V)
    (h : ∀ w ∈ V, (∀ q ∈ qs, yesAt q y ↔ yesAt q w) → f n y = f n w) :
    execute (compileStages f l) (k+1+qs.length) (n,qs,V) y =
      match f n y with
      | some b => some b
      | none => execute (compileStages f l) k (fresh l (n+1)) y := by
  induction qs generalizing V with
  | nil =>
    have e := h (sampleOf V) (sample_mem ⟨y,hy⟩) (by simp)
    cases hf : f n y <;> simp [execute,compileStages,← e,hf]
  | cons q qs ih =>
    rw [List.length_cons,← Nat.add_assoc,execute,compileStages]
    by_cases a : q.2 ≤ y q.1
    · simp only [if_pos a]
      apply ih {w ∈ V | yesAt q w} ⟨hy,a⟩
      intro w hw ew
      exact h w hw.1 (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact iff_of_true a hw.2
        · exact ew _ hu)
    · simp only [if_neg a]
      apply ih {w ∈ V | ¬ yesAt q w} ⟨hy,a⟩
      intro w hw ew
      exact h w hw.1 (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl|hu
        · exact iff_of_false a hw.2
        · exact ew _ hu)

theorem execute_mono (p : A → Instruction A) (a : A) (y : Report) (b : Bool)
    {n m : ℕ} (le : n ≤ m) (h : execute p n a y = some b) : execute p m a y = some b := by
  induction n generalizing a m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [execute] at h ⊢
      cases e : p a with
      | halt c => rw [e] at h; exact h
      | ask i u yes no =>
        rw [e] at h
        exact ih _ (by omega : n ≤ m) h

theorem compile_adaptive (h : Adaptive o P ε) :
    ∃ (A : Type) (p : A → Instruction A) (a : A), Solves o P ε p a := by
  obtain ⟨f,hf,hs⟩ := h
  have lists (n : ℕ) : ∃ l : List TestBit, ∀ y w, (∀ q ∈ l, yesAt q y ↔ yesAt q w) →
      f n y = f n w := by
    obtain ⟨D,hd,k⟩ := hf n
    exact test_list hd k
  choose l hl using lists
  let p := compileStages f l
  refine ⟨Memory,p,fresh l 0,?_⟩
  intro s y hy
  obtain ⟨⟨N,b,hb⟩,ok⟩ := hs s y hy
  have step (n k : ℕ) :
      execute p (k+1+(l n).length) (fresh l n) y =
        match f n y with
        | some d => some d
        | none => execute p k (fresh l (n+1)) y :=
    compile_round f l n k y (l n) Set.univ (Set.mem_univ _) (fun w _ => hl n y w)
  have go (j n : ℕ) (hj : n+j=N) :
      ∃ k d, execute p k (fresh l n) y = some d ∧ (d = true ↔ P s) := by
    induction j generalizing n with
    | zero =>
      simp only [Nat.add_zero] at hj
      subst n
      exact ⟨0+1+(l N).length,b,by rw [step N 0,hb],ok N b hb⟩
    | succ j ih =>
      cases e : f n y with
      | some d => exact ⟨0+1+(l n).length,d,by rw [step n 0,e],ok n d e⟩
      | none =>
        obtain ⟨k,d,hk,hd⟩ := ih (n+1) (by omega)
        exact ⟨k+1+(l n).length,d,by rw [step n k,e]; exact hk,hd⟩
  obtain ⟨k,d,hk,hd⟩ := go N 0 (by omega)
  refine ⟨⟨k,d,hk⟩,?_⟩
  intro m c hc
  have eq := (execute_mono _ _ _ _ (le_max_left m k) hc).symm.trans
    (execute_mono _ _ _ _ (le_max_right m k) hk)
  rw [Option.some.inj eq]; exact hd

/-- Exact criterion for a deterministic single-bit controller to win
where every finite common threshold menu fails. -/
theorem controller_gap (he : 0 ≤ ε) :
    ((∃ (A : Type) (p : A → Instruction A) (a : A), Solves o P ε p a) ∧ ¬ MenuRead o P ε) ↔
      Filterable o P ε ∧ ∀ D : Set ℝ, D.Finite →
        ∃ s t, P s ∧ ¬ P t ∧ ∀ i, ¬ Split D ε (o s i) (o t i) := by
  have eq : (∃ (A : Type) (p : A → Instruction A) (a : A), Solves o P ε p a) ↔
      Adaptive o P ε := by
    refine ⟨?_,compile_adaptive o P ε⟩
    rintro ⟨A,p,a,h⟩
    exact ⟨_,online_stage o P ε h⟩
  rw [eq,strict_iff o P ε he,← filter_iff o P ε he,schedule_iff]

theorem unbounded_depth {p : A → Instruction A} {a : A} (h : Solves o P ε p a)
    (hn : ¬ MenuRead o P ε) (N : ℕ) :
    ∃ s y, near ε y (o s) ∧ ∀ n ≤ N, execute p n a y = none := by
  by_contra! bad
  apply hn
  apply bounded_menu o P ε (online_stage _ _ _ h) N
  intro s y hy
  obtain ⟨n,le,k⟩ := bad s y hy
  refine ⟨n,le,?_⟩
  cases e : execute p n a y with
  | none => exact (k e).elim
  | some b => exact ⟨_,rfl⟩

#print axioms schedule_iff
#print axioms adaptive_local
#print axioms bounded_menu
#print axioms strict_iff
#print axioms arm_label
#print axioms arm_read
#print axioms edge_approx
#print axioms inactive
#print axioms active
#print axioms hit_label
#print axioms buffer_menu
#print axioms fork_menu
#print axioms edge_report
#print axioms necessary_clear
#print axioms race_step
#print axioms race_exact
#print axioms race_wins
#print axioms fork_gap
#print axioms fork_real
#print axioms tuned_small
#print axioms tuned_gap
#print axioms tuned_above
#print axioms tuned_below
#print axioms mesh_finite
#print axioms mesh_hit
#print axioms finer_menu
#print axioms one_radius
#print axioms half_limit
#print axioms readings_range
#print axioms possible_radius
#print axioms clip_near
#print axioms clip_bits
#print axioms filter_iff
#print axioms race_cost
#print axioms finite_trace
#print axioms online_stage
#print axioms advance
#print axioms driver_sound
#print axioms driver_complete
#print axioms driver_solves
#print axioms online_gap
#print axioms test_list
#print axioms sample_mem
#print axioms compile_round
#print axioms execute_mono
#print axioms compile_adaptive
#print axioms controller_gap
#print axioms unbounded_depth
end
end Nullivance.PaperIII
