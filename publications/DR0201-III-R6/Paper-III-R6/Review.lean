import PositiveNoise
import Mathlib.Analysis.Real.Cardinality

/- Supplement to Paper III R4. Countable scheduling versus local certificates. -/
namespace Nullivance.PaperIII
open Generative Continuous Recognition FoundationsI
noncomputable section

variable {S : Type} (o : S → Report) (P : S → Prop) (ε : ℝ)

/-- Each finite block is specified in advance. Earlier blocks are retained. -/
def FixedBlocks :=
  ∃ D : ℕ → Set ℝ, Monotone D ∧ (∀ n, (D n).Finite) ∧
    ∃ f : ℕ → Stage, (∀ n, Determined (D n) (f n)) ∧
      ∀ s y, near ε y (o s) →
        (∃ n b, f n y = some b) ∧ ∀ n b, f n y = some b → (b = true ↔ P s)

theorem fixed_blocks_iff :
    FixedBlocks o P ε ↔ ∃ (A : Type) (p : A → Instruction A) (a : A), Solves o P ε p a := by
  constructor
  · rintro ⟨D,_,hd,f,hf,h⟩
    exact compile_adaptive o P ε ⟨f,fun n => ⟨_,hd n,hf n⟩,h⟩
  · rintro ⟨A,p,a,h⟩
    obtain ⟨hf,hs⟩ := online_stage o P ε h
    choose D hd hm using hf
    refine ⟨fun n => ⋃ i ∈ Set.Iic n, D i,?_,?_,fun n => execute p n a,?_,hs⟩
    · intro n m le x hx
      obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i,le_trans hi le,hx⟩
    · exact fun n => (Set.finite_Iic n).biUnion fun i _ => hd i
    · intro n y w eq
      apply hm n
      funext i r
      exact congrFun (congrFun eq i) ⟨r.val,Set.mem_iUnion₂.mpr ⟨n,Set.mem_Iic.mpr le_rfl,r.property⟩⟩

/-- The critical value is half the infimal opposite-label distance:
all opposite distances exceed 2ε, yet approach it arbitrarily closely. -/
theorem critical_cut (hu : UnitRange o) (he : 0 ≤ ε)
    (h : Adaptive o P ε) (hn : ¬ MenuRead o P ε) :
    (∀ s t, P s → ¬ P t → ∃ i, 2*ε < |o s i - o t i|) ∧
    ∀ r > 2*ε, ∃ s t, P s ∧ ¬ P t ∧ ∀ i, |o s i - o t i| ≤ r := by
  refine ⟨(noise_iff o P ε he).mp (local_real (adaptive_local o P ε h)),?_⟩
  intro r hr
  by_contra! bad
  apply hn
  apply finer_menu o P (r/2) hu he (by linarith)
  apply (noise_iff o P _ (by linarith)).mpr
  intro s t hs ht
  obtain ⟨i,hi⟩ := bad s t hs ht
  exact ⟨i,by linarith⟩

/-- Removing the equality convention changes the result for the arms. -/
theorem strict_comparator (B : Arms) (he : 0 ≤ ε)
    (h : robust (sensor B) (qArm B) ε) :
    ∃ b, ∀ s w, near ε w (sensor B s) → (ε < w (activePort b) ↔ s.1 = b) := by
  obtain ⟨b,hb⟩ := (fork_real ε B he).mp h
  refine ⟨b,?_⟩
  intro s w hw
  refine ⟨fun k => hit_label ε B hw k le_rfl,?_⟩
  intro e
  subst b
  linarith [active ε B hw,hb _ s.2.property]


/- A half-open antidiagonal inside the actual scalar frame. -/
structure Tri where
  x : ℝ
  y : ℝ
  lo : 1/5 ≤ x
  hi : 1/5 ≤ y
  sum : x+y ≤ 1/2

def rim (t : Tri) := t.x + t.y = 1/2
instance (t : Tri) : Decidable (rim t) := by unfold rim; infer_instance

def axis (t : Tri) (b : Bool) := if b then t.x else t.y

theorem axis_bounds (t : Tri) (b : Bool) : 1/5 ≤ axis t b ∧ axis t b ≤ 3/10 := by
  unfold axis
  split <;> constructor <;> linarith [t.lo,t.hi,t.sum]

def shapeLevel (t : Tri) (b : Bool) :=
  if rim t then axis t b + 1/10 else axis t b - 1/10

theorem shape_unit (t : Tri) (b : Bool) : InUnit (shapeLevel t b) := by
  obtain ⟨l,u⟩ := axis_bounds t b
  unfold shapeLevel
  split <;> constructor <;> linarith

def triChannel (t : Tri) (b : Bool) : Channel scalarProbeFrame :=
  ⟨if rim t then 0 else 1/10, scalar (shapeLevel t b),
   by split <;> norm_num [InUnit],fun _ => shape_unit t b⟩

def triState (t : Tri) : GenState scalarProbeFrame := ⟨triChannel t true,triChannel t false⟩
def triObs (t : Tri) := readings (triState t)
def triQ (t : Tri) := (triState t).Quasivant

theorem tri_label (t : Tri) : triQ t ↔ rim t := by
  constructor
  · intro h
    have k : (if rim t then (0:ℝ) else 1/10) = 0 := h.1.1
    split at k
    · assumption
    · norm_num at k
  · intro h
    have a (b : Bool) : (triChannel t b).Quasivant := by
      refine ⟨if_pos h, mt (scalar_eq (shapeLevel t b)).mp ?_⟩
      rw [shapeLevel,if_pos h]
      linarith [(axis_bounds t b).2]
    exact ⟨a true,a false⟩

theorem tri_read (t : Tri) (b j : Bool) :
    triObs t (b,j) = if j then (if rim t then 0 else 1/10) else shapeLevel t b := by
  cases j
  · cases b <;> exact scalar_g _ (shape_unit _ _)
  · cases b <;> rfl

def corner (t : Tri) : Report := fun i => if i.2 then 0 else axis t i.1

theorem corner_near (t : Tri) : near (1/10) (corner t) (triObs t) := by
  rintro ⟨i,j⟩
  rw [tri_read]
  cases j <;> simp only [corner,shapeLevel,Bool.false_eq_true,if_false,if_true]
    <;> split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

def sumRead (w : Report) := w (true,false) + w (false,false)

theorem tri_rule (t : Tri) (w : Report) (hw : near (1/10) w (triObs t)) :
    triQ t ↔ 1/2 ≤ sumRead w := by
  have a := abs_le.mp (hw (true,false))
  have b := abs_le.mp (hw (false,false))
  rw [tri_label]
  unfold sumRead
  by_cases h : rim t
  · simp [tri_read,shapeLevel,h,axis] at a b
    exact iff_of_true h (by unfold rim at h; linarith)
  · simp [tri_read,shapeLevel,h,axis] at a b
    exact iff_of_false h (by unfold rim at h; linarith [lt_of_le_of_ne t.sum h])


theorem bit_agree {D : Set ℝ} {y w : Report} (e : bits D y = bits D w)
    (i : Port) (r : ℝ) (hr : r ∈ D) : r ≤ y i ↔ r ≤ w i :=
  Iff.of_eq (congrFun (congrFun e i) ⟨r,hr⟩)

theorem tri_local : LocalRead triObs triQ (1/10) := by
  intro s y hy
  by_cases h : 1/2 ≤ sumRead y
  · refine ⟨{y (true,false),y (false,false)},by simp,?_⟩
    intro t w hw eq
    rw [tri_rule s y hy,tri_rule t w hw]
    have a := (bit_agree eq (true,false) (y (true,false)) (by simp)).mp le_rfl
    have b := (bit_agree eq (false,false) (y (false,false)) (by simp)).mp le_rfl
    exact iff_of_true h (h.trans (add_le_add a b))
  · let d := (1/2 - sumRead y)/2
    have hd : 0 < d := by unfold d; linarith
    refine ⟨{y (true,false)+d,y (false,false)+d},by simp,?_⟩
    intro t w hw eq
    rw [tri_rule s y hy,tri_rule t w hw]
    have a := (bit_agree eq (true,false) (y (true,false)+d) (by simp)).not.mp (by linarith)
    have b := (bit_agree eq (false,false) (y (false,false)+d) (by simp)).not.mp (by linarith)
    unfold d sumRead at a b
    exact iff_of_false h (by unfold sumRead; linarith)


theorem slideLeft {D : Set ℝ} (hd : D.Finite) {x : ℝ} (hx : 1/5 < x)
    (hn : x ∉ D) : ∃ z, 1/5 ≤ z ∧ z < x ∧ ∀ r : D, r.val ≤ x ↔ r.val ≤ z := by
  let T : Set ℝ := insert (1/5) (D ∩ Set.Iic x)
  have ht : T.Finite := (hd.inter_of_left _).insert _
  obtain ⟨z,hz,hmax⟩ := Set.exists_max_image T (fun t => t) ht ⟨_,Set.mem_insert _ _⟩
  have hzx : z < x := by
    rcases hz with e | ⟨hm,h⟩
    · exact lt_of_eq_of_lt e hx
    · exact lt_of_le_of_ne h (fun e => hn (e ▸ hm))
  exact ⟨z,hmax _ (Set.mem_insert _ _),hzx,fun r =>
    ⟨fun h => hmax _ (Or.inr ⟨r.property,h⟩),fun h => h.trans hzx.le⟩⟩


theorem tri_no : ¬ Adaptive triObs triQ (1/10) := by
  intro h
  obtain ⟨D,hd,hc⟩ := (schedule_iff _ _ _).mp h
  have cnt : (⋃ n, D n).Countable := Set.countable_iUnion fun n => (hd n).countable
  have incl : Set.Ioo (1/5:ℝ) (3/10) ⊆ ⋃ n, D n := by
    intro x hx
    let t : Tri := ⟨x,1/2-x,hx.1.le,by linarith [hx.2],by linarith⟩
    obtain ⟨n,h⟩ := hc t _ (corner_near t)
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_⟩
    by_contra hn
    obtain ⟨z,hz,hlt,he⟩ := slideLeft (hd n) hx.1 hn
    let u : Tri := ⟨z,1/2-x,hz,by linarith [hx.2],by linarith⟩
    have eq : bits (D n) (corner t) = bits (D n) (corner u) := by
      funext i r
      rcases i with ⟨_|_,_|_⟩ <;> first | rfl | exact propext (he r)
    have e := h u _ (corner_near u) eq
    rw [tri_label,tri_label] at e
    have bad := e.mp (show rim t by change x+(1/2-x)=1/2; ring)
    change z+(1/2-x)=1/2 at bad
    linarith
  have bad := Cardinal.Real.Ioo_countable_iff.mp (cnt.mono incl)
  norm_num at bad


/-- Unroll a complete number of rounds, allowing one final halt instruction. -/
theorem driver_hit (n k : ℕ) (w : Report) (b : Bool)
    (h : execute (driver ε) (2*k+3) (startAt n) w = some b) :
    ∃ j ≤ k, race ε (n+j) w = some b := by
  induction k generalizing n with
  | zero =>
    rw [advance] at h
    cases e : race ε n w with
    | some c => rw [e] at h; exact ⟨0,le_rfl,e.trans h⟩
    | none => rw [e] at h; simp [execute,driver,startAt] at h
  | succ k ih =>
    rw [advance] at h
    cases e : race ε n w with
    | some c => rw [e] at h; exact ⟨0,Nat.zero_le _,e.trans h⟩
    | none =>
      rw [e,show 2*k.succ+1 = 2*k+3 by omega] at h
      obtain ⟨j,hj,hit⟩ := ih (n+1) h
      exact ⟨j+1,by omega,by rw [show n+(j+1)=n+1+j by omega]; exact hit⟩

theorem driver_budget (B : Arms) (he : 0 ≤ ε) (s : ArmState B) (N : ℕ) :
    (∀ w, near ε w (sensor B s) →
      execute (driver ε) (2*N+3) (startAt 0) w = some s.1) ↔ cutAt N ≤ s.2.val-2*ε := by
  rw [← race_cost ε B he s N]
  constructor
  · intro h w hw
    simpa using driver_hit ε 0 N w s.1 (h w hw)
  · intro h w hw
    obtain ⟨n,hn,a⟩ := h w hw
    exact execute_mono _ _ _ _ (by omega : 2*n+3 ≤ 2*N+3)
      (driver_complete ε B s w hw n 0 (by simpa using a))

#print axioms fixed_blocks_iff
#print axioms critical_cut
#print axioms strict_comparator
#print axioms axis_bounds
#print axioms shape_unit
#print axioms tri_label
#print axioms tri_read
#print axioms corner_near
#print axioms tri_rule
#print axioms bit_agree
#print axioms tri_local
#print axioms slideLeft
#print axioms tri_no
#print axioms driver_hit
#print axioms driver_budget
end
end Nullivance.PaperIII
