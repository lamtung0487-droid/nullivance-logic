import Nullivance.RecognitionSteering

/-! DR-0200. Switched sum/difference coupling on the negative scalar channel. -/
namespace Nullivance.Recognition.Destructive.Coupled
open Alpha Steering Generative Continuous

noncomputable section

abbrev V := {x : ℝ // 0 ≤ x ∧ x ≤ 1/4}
def base : V := ⟨0,by norm_num⟩
def clip (x : ℝ) : V := ⟨min (1/4) |x|,le_min (by norm_num) (abs_nonneg _),min_le_left _ _⟩
def dbl (x : V) : V := clip (2*x.val)

def code (b : Bool) (x : V) : Side where
  α := x.val
  Θ := fun _ => if b then 1/4 - x.val else 1/4 + x.val
  α_mem := ⟨x.property.1,by linarith [x.property.2]⟩
  Θ_mem := fun _ => by
    unfold InUnit
    split <;> constructor <;> linarith [x.property.1,x.property.2]

def pack (c : Side) (b : Bool) (x : V) : State := ⟨c,code b x⟩
def label (b : Bool) : Side := if b then leftTag else rightTag

/-- No inspection of the latent branch b: the switch operates on actual coordinates. -/
def mix (q : Bool) (v : Side) : Side :=
  code true (clip (if q then v.α + (1/4 - θ v) else v.α - (1/4 - θ v)))

inductive Action where
  | listen
  | pulse (q : Bool)
  | takeSample (power : Bool)
  deriving Repr, DecidableEq

open Action

def observe (s : State) : Action → ℝ
  | listen | pulse _ => θ s.pos
  | takeSample true => s.neg.α
  | takeSample false => θ s.neg

def transition (s : State) : Action → State
  | listen => ⟨spent,s.neg⟩
  | pulse q => ⟨spent, mix q s.neg⟩
  | takeSample _ => ⟨spent,spent⟩

structure Config where
  δ : V
  pos : 0 < δ.val
  ε : ℝ
  nn : 0 ≤ ε

variable (r : Config)

def sensor : Sensor State Action := ⟨observe,transition,r.ε,r.nn⟩

def prior (s : State) :=
  ∃ b, ∃ x : V, (x = base ∨ r.δ.val ≤ x.val) ∧ s = pack (label b) b x

def Goal (k : Nat) := Win (dev (sensor r)) Q (start (prior r)) k

theorem original (b : Bool) (x : V) : Q (pack (label b) b x) ↔ x = base := by
  rw [scalarQ, Subtype.ext_iff]
  cases b <;> norm_num [label, pack, code, θ, leftTag, rightTag, pole, base]
  all_goals intro h; linarith

theorem mix_eq (b q : Bool) (x : V) :
    mix q (code b x) = code true (if q = b then dbl x else base) := by
  have z : clip 0 = base := by ext; norm_num [clip,base]
  cases b <;> cases q <;> simp [mix,code,θ,dbl] <;>
    (ring_nf; simp [z])

theorem dbl_zero : dbl base = base := by ext; norm_num [dbl,clip,base]

theorem dbl_val (x : V) : (dbl x).val = min (1/4) (2*x.val) := by
  simp [dbl,clip,abs_of_nonneg (show 0 ≤ 2*x.val by linarith [x.property.1])]

def rise (x : V) (n : Nat) : V := dbl^[n] x

theorem growth (x : V) (n : Nat) :
    (rise x n).val = min (1/4) (2^n * x.val) := by
  induction n with
  | zero => rw [pow_zero,one_mul,min_eq_right x.property.2]; rfl
  | succ n ih =>
    rw [show rise x (n+1) = dbl (rise x n) from Function.iterate_succ_apply' _ _ _,
      dbl_val,ih,pow_succ]
    simp only [min_def]
    split_ifs <;> linarith

def Hit (n : Nat) := 2*r.ε < (rise r.δ n).val

def chain : (n : Nat) → Bool → Policy Action ℝ (n+1)
  | 0, _ => .ask (takeSample true) (fun z => .stop (decide (z ≤ r.ε)))
  | n+1, b => .ask (pulse b) (fun _ => chain n true)

def strategy (n : Nat) : Policy Action ℝ (n+2) :=
  .ask listen (fun y => chain r n (decide (y < 1/2)))

theorem chain_ok (n : Nat) (b : Bool) (x : V) (p : Prop)
    (yes : p → rise x n = base) (no : ¬ p → 2*r.ε < (rise x n).val) :
    Correct (dev (sensor r)) (chain r n b) (pack spent b x) p := by
  induction n generalizing b x with
  | zero =>
    intro z hz
    change |z - x.val| ≤ r.ε at hz
    obtain ⟨l,h⟩ := abs_le.mp hz
    change decide (z ≤ r.ε) = true ↔ p
    rw [decide_eq_true_eq]
    constructor
    · intro u
      by_contra bad
      have a : 2*r.ε < x.val := no bad
      linarith
    · intro hp
      have e : x = base := yes hp
      rw [e] at h
      change z - 0 ≤ r.ε at h
      linarith
  | succ n ih =>
    intro y _
    change Correct _ (chain r n true) (⟨spent,mix b (code b x)⟩ : State) p
    rw [mix_eq,if_pos rfl]
    exact ih true (dbl x) yes no

theorem strategy_ok {n} (h : Hit r n) :
    Safe (dev (sensor r)) Q (start (prior r)) (strategy r n) := by
  have small : r.ε < 1/2 := by
    unfold Hit at h
    linarith [(rise r.δ n).property.2]
  rintro _ _ ⟨⟨b,x,hx,rfl⟩,rfl⟩ y hy
  change |y - θ (label b)| ≤ r.ε at hy
  have tag : decide (y < 1/2) = b := by
    cases b <;> norm_num [label,θ,leftTag,rightTag,pole] at hy ⊢ <;>
      linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  change Correct _ (chain r n (decide (y < 1/2))) (pack spent b x) _
  rw [tag, original]
  apply chain_ok
  · rintro rfl
    exact Function.iterate_fixed dbl_zero n
  · intro bad
    have le := hx.resolve_left bad
    unfold Hit at h
    rw [growth] at h ⊢
    exact lt_of_lt_of_le h (min_le_min le_rfl (mul_le_mul_of_nonneg_left le (by positivity)))

def Duo {k} (t : Policy Action ℝ k) (c : Side) (b : Bool) (x : V) :=
  Correct (dev (sensor r)) t (pack c b base) True ∧
  Correct (dev (sensor r)) t (pack c b x) False

theorem hard {k} {t : Policy Action ℝ k}
    (h : Safe (dev (sensor r)) Q (start (prior r)) t) (b : Bool) :
    Duo r t (label b) b r.δ := by
  have a := h _ _ ⟨⟨b,base,Or.inl rfl,rfl⟩,rfl⟩
  have d := h _ _ ⟨⟨b,r.δ,Or.inr le_rfl,rfl⟩,rfl⟩
  have ne : r.δ ≠ base := fun he => r.pos.ne' (congrArg Subtype.val he)
  rw [original,eq_true rfl] at a
  rw [original,eq_false ne] at d
  exact ⟨a,d⟩

theorem common {k} {t : ℝ → Policy Action ℝ k} {c b x}
    (h : Duo r (.ask listen t) c b x) : Duo r (t (θ c)) spent b x := by
  have e : |θ c - θ c| ≤ r.ε := by simpa using r.nn
  exact ⟨h.1 _ e,h.2 _ e⟩

theorem force_switch {k} {t : ℝ → Policy Action ℝ k} {c b x q}
    (h : Duo r (.ask (pulse q) t) c b x) :
    q = b ∧ Duo r (t (θ c)) spent true (dbl x) := by
  have e : |θ c - θ c| ≤ r.ε := by simpa using r.nn
  have a := h.1 (θ c) e
  have d := h.2 (θ c) e
  change Correct _ _ (⟨spent,mix q (code b base)⟩ : State) True at a
  change Correct _ _ (⟨spent,mix q (code b x)⟩ : State) False at d
  rw [mix_eq, dbl_zero,ite_self] at a
  rw [mix_eq] at d
  split at d
  · next eq => exact ⟨eq,a,d⟩
  · exact False.elim (incompatible _ _ _ ⟨a,d⟩)

theorem need_gap {k} {t : ℝ → Policy Action ℝ k} {c b x q}
    (h : Duo r (.ask (takeSample q) t) c b x) : 2*r.ε < x.val := by
  by_contra! bad
  have e : |observe (pack c b base) (takeSample q) -
      observe (pack c b x) (takeSample q)| ≤ 2*r.ε := by
    cases q <;> cases b <;>
      simp only [observe,pack,code,base,θ,↓reduceIte,Bool.false_eq_true] <;>
      exact abs_le.mpr ⟨by linarith [x.property.1],by linarith [x.property.1]⟩
  obtain ⟨y,l,v⟩ := (overlap (sensor r) (pack c b base) (pack c b x) (takeSample q)).mpr e
  exact incompatible _ (t y) (⟨spent,spent⟩ : State) ⟨h.1 y l,h.2 y v⟩

theorem lower {k} {t : Policy Action ℝ k} {c b x} (h : Duo r t c b x) :
    ∃ n, n+1 ≤ k ∧ 2*r.ε < (rise x n).val := by
  induction t generalizing c b x with
  | stop => exact False.elim (h.2.mp (h.1.mpr trivial))
  | ask a t ih =>
    cases a with
    | listen =>
      obtain ⟨n,hn,g⟩ := ih _ (common r h)
      exact ⟨n,by omega,g⟩
    | pulse q =>
      obtain ⟨n,hn,g⟩ := ih _ (force_switch r h).2
      exact ⟨n+1,by omega,g⟩
    | takeSample q => exact ⟨0,by omega,need_gap r h⟩

theorem immediate (g : 2*r.ε < r.δ.val) :
    Gap (sensor r) Q (start (prior r)) (takeSample true) := by
  rintro _ _ _ _ ⟨⟨b,x,_,rfl⟩,rfl⟩ ⟨⟨d,z,hz,rfl⟩,rfl⟩ hx hn
  rw [original] at hx hn
  subst x
  change 2*r.ε < |0 - z.val|
  rw [zero_sub,abs_neg,abs_of_nonneg z.property.1]
  exact lt_of_lt_of_le g (hz.resolve_left hn)

theorem threshold (n : Nat) :
    Hit r n ↔ 2*r.ε < 1/4 ∧ 2*r.ε < 2^n * r.δ.val := by
  rw [Hit,growth,lt_min_iff]

theorem hit_later {n m : Nat} (h : Hit r n) (le : n ≤ m) : Hit r m := by
  rw [threshold] at h ⊢
  exact ⟨h.1,lt_of_lt_of_le h.2 (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) le) r.pos.le)⟩

theorem exact_budget (k : Nat) :
    Goal r k ↔ (1 ≤ k ∧ 2*r.ε < r.δ.val) ∨ (2 ≤ k ∧ Hit r (k-2)) := by
  constructor
  · intro w
    obtain ⟨t,h⟩ := (win_iff _ _ _ _).mp w
    have a := hard r h true
    have d := hard r h false
    cases t with
    | stop => exact False.elim (a.2.mp (a.1.mpr trivial))
    | ask q t =>
      cases q with
      | takeSample => exact Or.inl ⟨by omega,need_gap r a⟩
      | pulse =>
        have e := (force_switch r a).1
        rw [(force_switch r d).1] at e
        contradiction
      | listen =>
        obtain ⟨n,hn,g⟩ := lower r (common r a)
        exact Or.inr ⟨by omega,hit_later r (n := n) g (by omega)⟩
  · rintro (⟨hk,g⟩ | ⟨hk,g⟩)
    · cases k with
      | zero => omega
      | succ k =>
        unfold Goal
        rw [Win]
        refine Or.inr ⟨takeSample true,fun y => ?_⟩
        have v := (gap_iff _ _ _ _).mp (immediate r g) y
        cases k with
        | zero => exact v
        | succ k => rw [Win]; exact Or.inl v
    · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le hk
      rw [show k = n+2 by omega] at g ⊢
      simp only [Nat.add_sub_cancel] at g
      exact (win_iff _ _ _ _).mpr ⟨_,strategy_ok r g⟩

theorem possible : (∃ k, Goal r k) ↔ 2*r.ε < 1/4 := by
  constructor
  · rintro ⟨k,h⟩
    rcases (exact_budget r k).mp h with h | h
    · exact lt_of_lt_of_le h.2 r.δ.property.2
    · exact ((threshold r _).mp h.2).1
  · intro h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*r.ε / r.δ.val) (show (1:ℝ) < 2 by norm_num)
    refine ⟨n+2,(exact_budget r _).mpr (Or.inr ⟨by omega,?_⟩)⟩
    rw [Nat.add_sub_cancel,threshold]
    exact ⟨h,(div_lt_iff₀ r.pos).mp hn⟩

theorem steer (k : Nat) :
    Guide (sensor r) Q (start (prior r)) k ↔
      2*r.ε < r.δ.val ∨ (1 ≤ k ∧ 2*r.ε < 1/4 ∧ 2*r.ε < 2^(k-1)*r.δ.val) := by
  rw [guide_iff]
  change Goal r (k+1) ↔ _
  rw [exact_budget,threshold,show k+1-2 = k-1 by omega]
  simp

def firstMove : List Action → Option Action
  | [] => none
  | listen :: xs => firstMove xs
  | a :: _ => some a

theorem schedule {l k} {t : Policy Action ℝ k} {b c}
    (small : r.δ.val ≤ 2*r.ε) (f : Follows l t) (h : Duo r t c b r.δ) :
    firstMove l = some (pulse b) := by
  induction f generalizing c with
  | leaf => exact False.elim (h.2.mp (h.1.mpr trivial))
  | @node k a l t hf ih =>
    cases a with
    | listen => exact ih _ (common r h)
    | pulse q => rw [(force_switch r h).1]; rfl
    | takeSample => exact False.elim (small.not_gt (need_gap r h))

theorem no_fixed {l k} {t : Policy Action ℝ k}
    (small : r.δ.val ≤ 2*r.ε) (f : Follows l t) :
    ¬ Safe (dev (sensor r)) Q (start (prior r)) t := by
  intro h
  have e := schedule r small f (hard r h true)
  rw [schedule r small f (hard r h false)] at e
  contradiction

theorem listen_intact (y : ℝ) :
    Intact Q (after (dev (sensor r)) (start (prior r)) listen y) := by
  rintro _ _ _ ⟨_,⟨⟨b,x,_,rfl⟩,rfl⟩,_,rfl⟩ ⟨_,⟨⟨d,z,_,rfl⟩,rfl⟩,_,e⟩ h
  have v : x.val = z.val := congrArg (fun s : State => s.neg.α) e
  rw [original] at h ⊢
  exact (Subtype.ext v).symm.trans h

theorem pulse_loss (q : Bool) :
    ¬ ∀ y, Intact Q (after (dev (sensor r)) (start (prior r)) (pulse q) y) := by
  rw [preserves_iff]
  intro h
  let b := !q
  have ne : q ≠ b := by unfold b; cases q <;> decide
  have bad : r.δ ≠ base := fun he => r.pos.ne' (congrArg Subtype.val he)
  have same : transition (pack (label b) b base) (pulse q) =
      transition (pack (label b) b r.δ) (pulse q) := by
    simp only [transition,pack,mix_eq,if_neg ne]
  have g := h _ _ _ _ ⟨⟨b,base,Or.inl rfl,rfl⟩,rfl⟩
    ⟨⟨b,r.δ,Or.inr le_rfl,rfl⟩,rfl⟩ ((original b base).mpr rfl)
    (mt (original b r.δ).mp bad) same
  change 2*r.ε < |θ (label b) - θ (label b)| at g
  rw [sub_self,abs_zero] at g
  linarith [r.nn]

end
end Nullivance.Recognition.Destructive.Coupled
