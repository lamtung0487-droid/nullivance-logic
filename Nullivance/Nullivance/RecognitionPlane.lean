import Nullivance.RecognitionDestructiveAlpha

/-! DR-0201. Two independent coordinates, bounded observation and process errors.
No transition error is revealed to a policy. -/
namespace Nullivance.Recognition.Destructive.Plane
open Alpha Continuous

noncomputable section

abbrev V := {x : ℝ // 0 ≤ x ∧ x ≤ 1/2}
abbrev Point := Bool → V
def zero : V := ⟨0,by norm_num⟩
def top : V := ⟨1/2,by norm_num⟩

/-- false = alpha, true = displacement below neutral Theta. -/
def embed (s : Point) : State :=
  ⟨leftTag, ⟨(s false).val, fun _ => 1/2 - (s true).val,
    ⟨(s false).property.1,by linarith [(s false).property.2]⟩,
    fun _ => ⟨by linarith [(s true).property.2],by linarith [(s true).property.1]⟩⟩⟩

def target (s : Point) := Q (embed s)

theorem embed_inj : Function.Injective embed := by
  intro s t e
  have a : (s false).val = (t false).val := congrArg (fun x : State => x.neg.α) e
  have b : 1/2 - (s true).val = 1/2 - (t true).val :=
    congrArg (fun x : State => θ x.neg) e
  funext i
  apply Subtype.ext
  cases i <;> linarith

theorem target_iff (s : Point) :
    target s ↔ (s false).val = 0 ∧ (s true).val ≠ 0 := by
  rw [target,scalarQ]
  norm_num [embed,θ,leftTag,pole]

def gain (x : V) : V :=
  ⟨min (2*x.val) (1/4+x.val/2), by
    have l := x.property.1
    have u := x.property.2
    exact ⟨le_min (by linarith) (by linarith),min_le_of_right_le (by linarith)⟩⟩

theorem gain_strict : StrictMono gain := by
  intro x y h
  change x.val < y.val at h
  change min (2*x.val) (1/4+x.val/2) < min (2*y.val) (1/4+y.val/2)
  exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))

theorem gain_onto : Function.Surjective gain := by
  intro y
  have l := y.property.1
  have h := y.property.2
  by_cases e : y.val ≤ 1/3
  · refine ⟨⟨y.val/2,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    change min (2*(y.val/2)) (1/4+y.val/2/2) = y.val
    rw [min_eq_left (by linarith)]; ring
  · refine ⟨⟨2*y.val-1/2,by constructor <;> linarith⟩,Subtype.ext ?_⟩
    change min (2*(2*y.val-1/2)) (1/4+(2*y.val-1/2)/2) = y.val
    rw [min_eq_right (by linarith)]; ring

/-- Read q; the true port exchanges the two coordinates, the false port does not. -/
def port (q i : Bool) := if q then !i else i

@[simp] theorem undo (q i) : port q (port q i) = i := by cases q <;> simp [port]

def nominal (s : Point) (q : Bool) : Point := fun i => gain (s (port q i))

theorem plane_bijective (q : Bool) : Function.Bijective (fun s => nominal s q) := by
  constructor
  · intro s t e
    funext i
    have h := congrFun e (port q i)
    simp only [nominal,undo] at h
    exact gain_strict.injective h
  · intro t
    obtain ⟨w,hw⟩ := Classical.axiomOfChoice (fun i => gain_onto (t i))
    exact ⟨fun i => w (port q i),by funext i; simp only [nominal,undo,hw]⟩

structure Config where
  δ : V
  pos : 0 < δ.val
  ε : ℝ
  obs : 0 ≤ ε
  ρ : ℝ
  proc : 0 ≤ ρ

variable (r : Config)

def prior (s : Point) := ∀ i, (s i).val = 0 ∨ r.δ.val ≤ (s i).val

def allows (s : Point) (q : Bool) (y : ℝ) := |y - (s q).val| ≤ r.ε
def Next (s : Point) (q : Bool) (t : Point) :=
  ∀ i, |(t i).val - (nominal s q i).val| ≤ r.ρ

theorem total (s : Point) (q : Bool) : Next r s q (nominal s q) :=
  fun _ => by simpa using r.proc

/-- Targets are fixed at time zero. Both the reply and successor are universal. -/
def Robust : {k : Nat} → Policy Bool ℝ k → Point → Prop → Prop
  | _, .stop b, _, p => b = true ↔ p
  | _, .ask q c, s, p => ∀ y, allows r s q y → ∀ t, Next r s q t → Robust (c y) t p

def SafeQ {k} (t : Policy Bool ℝ k) := ∀ s, prior r s → Robust r t s (target s)
def Goal (k : Nat) := ∃ t : Policy Bool ℝ k, SafeQ r t

/-- The low trajectory takes the largest possible upward error. The high
    trajectory takes the smallest successor until the two can meet, then
    follows the low one. -/
def up (x : V) : V := ⟨min (1/2) ((gain x).val + r.ρ),
  le_min (by norm_num) (add_nonneg (gain x).property.1 r.proc),min_le_left _ _⟩

def low : Nat → V
  | 0 => zero
  | n+1 => up r (low n)

def high : Nat → V
  | 0 => r.δ
  | n+1 => ⟨max (low r (n+1)).val ((gain (high n)).val - r.ρ),
      le_trans (low r (n+1)).property.1 (le_max_left _ _),
      max_le (low r (n+1)).property.2 (by linarith [(gain (high n)).property.2,r.proc])⟩

def Clear (n : Nat) := (low r n).val + 2*r.ε < (high r n).val

theorem ordered (n : Nat) : low r n ≤ high r n := by
  cases n with
  | zero => exact r.pos.le
  | succ n => exact le_max_left (low r (n+1)).val ((gain (high r n)).val - r.ρ)

theorem low_eq (n : Nat) : (low r (n+1)).val =
    min (1/2) ((gain (low r n)).val + r.ρ) := rfl
theorem high_eq (n : Nat) : (high r (n+1)).val =
    max (low r (n+1)).val ((gain (high r n)).val - r.ρ) := rfl

theorem low_path (n : Nat) :
    |(low r (n+1)).val - (gain (low r n)).val| ≤ r.ρ := by
  rw [low_eq,abs_le]
  have h := (gain (low r n)).property.2
  have p := r.proc
  constructor
  · rw [le_sub_iff_add_le]; exact le_min (by linarith) (by linarith)
  · linarith [min_le_right (1/2:ℝ) ((gain (low r n)).val + r.ρ)]

theorem high_path (n : Nat) :
    |(high r (n+1)).val - (gain (high r n)).val| ≤ r.ρ := by
  rw [high_eq,abs_le]
  have m : (gain (low r n)).val ≤ (gain (high r n)).val :=
    gain_strict.monotone (ordered r n)
  have p := r.proc
  constructor
  · linarith [le_max_right (low r (n+1)).val ((gain (high r n)).val - r.ρ)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [(abs_le.mp (low_path r n)).2]) (by linarith)

theorem stuck {n} (h : high r n = low r n) : high r (n+1) = low r (n+1) := by
  apply Subtype.ext
  rw [high_eq,h,max_eq_left]
  linarith [(abs_le.mp (low_path r n)).1]

/-- The high lower bound is needed only while disjoint. -/
def Tracks (n : Nat) (x : V) (p : Prop) :=
  (¬ p → x.val ≤ (low r n).val) ∧
  (p → low r n < high r n → (high r n).val ≤ x.val)

theorem tracks_step {n x p} {z : V} (h : Tracks r n x p)
    (e : |z.val - (gain x).val| ≤ r.ρ) : Tracks r (n+1) z p := by
  obtain ⟨l,v⟩ := abs_le.mp e
  constructor
  · intro hp
    rw [low_eq]
    have m : (gain x).val ≤ (gain (low r n)).val :=
      gain_strict.monotone (show x ≤ low r n from h.1 hp)
    exact le_min z.property.2 (by linarith)
  · intro hp gap
    have prev : low r n < high r n :=
      lt_of_le_of_ne (ordered r n) fun he => gap.ne (stuck r he.symm).symm
    have m : (gain (high r n)).val ≤ (gain x).val :=
      gain_strict.monotone (show high r n ≤ x from h.2 hp prev)
    change (low r (n+1)).val < (high r (n+1)).val at gap
    rw [high_eq] at gap ⊢
    exact max_le (by rcases lt_max_iff.mp gap with g|g <;> linarith) (by linarith)

theorem read_ok {n x p y} (h : Tracks r n x p) (g : Clear r n)
    (e : |y - x.val| ≤ r.ε) : (low r n).val + r.ε < y ↔ p := by
  obtain ⟨l,v⟩ := abs_le.mp e
  unfold Clear at g
  constructor
  · intro h₁
    by_contra hn
    linarith [h.1 hn]
  · intro hp
    have s : (low r n).val < (high r n).val := by linarith [r.obs]
    linarith [h.2 hp s]

end
end Nullivance.Recognition.Destructive.Plane
