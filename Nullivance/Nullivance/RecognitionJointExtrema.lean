import Nullivance.RecognitionIntervalWire

namespace Nullivance.Recognition.JointMeasurements
open ByteTable

/-- A finite-schema state has two real coordinates per atom (truth then falsity).
The output is in exact hundredths, not rounded floating point. -/
abbrev Span := Nat × Nat
noncomputable def unitVal (a : Nat) : ℝ := (a:ℝ)/100
@[simp] theorem unit_le (a b : Nat) : unitVal a ≤ unitVal b ↔ a ≤ b := by
  simp [unitVal,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)]

structure Ext where
  lo : Nat
  hi : Nat
  loRow : Nat
  hiRow : Nat
  deriving Repr, DecidableEq

/-- Process rows 0..k inclusive. Strict updates retain earlier ties. -/
def ext (l u : Nat → Nat) : Nat → Ext
  | 0 => ⟨l 0,u 0,0,0⟩
  | k+1 =>
    let s := ext l u k
    let a := l (k+1); let b := u (k+1)
    let low := if s.lo < a then (a,k+1) else (s.lo,s.loRow)
    let up := if b < s.hi then (b,k+1) else (s.hi,s.hiRow)
    ⟨low.1,up.1,low.2,up.2⟩

structure Extremal (l u : Nat → Nat) (k : Nat) (s : Ext) : Prop where
  loIndex : s.loRow ≤ k
  hiIndex : s.hiRow ≤ k
  loSource : s.lo = l s.loRow
  hiSource : s.hi = u s.hiRow
  bounds : ∀ i ≤ k, l i ≤ s.lo ∧ s.hi ≤ u i

theorem ext_spec (l u k) : Extremal l u k (ext l u k) := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl,rfl,rfl,fun i hi => by simp [show i=0 by omega,ext]⟩
  | succ k ih =>
    obtain ⟨hl,hu,el,eu,bounds⟩ := ih
    by_cases a : (ext l u k).lo < l (k+1) <;> by_cases b : u (k+1) < (ext l u k).hi <;>
      simp only [ext,a,b,if_false,if_true] <;>
      constructor <;> dsimp only <;> first
      | assumption
      | rfl
      | omega
      | intro i hi
        by_cases e : i = k+1
        · subst i; constructor <;> omega
        · obtain ⟨h₁,h₂⟩ := bounds i (by omega); constructor <;> omega

def pos (n row coord : Nat) := 3 + 2*(row*n) + coord
def low (bs : Bytes) (n c i : Nat) := octet bs (pos n i c)
def high (bs : Bytes) (r n c i : Nat) := octet bs (pos n (r+i) c)
def Normal (bs : Bytes) (r n : Nat) :=
  ∀ i < r, ∀ c < 2*n, low bs n c i ≤ high bs r n c i ∧ high bs r n c i ≤ 100

/-- Raw input is read once per bound in this full validation pass. -/
def validate (bs : Bytes) (r n : Nat) := IntervalWire.sweep (fun i =>
  IntervalWire.sweep (fun c =>
    let a := low bs n c i; let b := high bs r n c i
    ((if a ≤ b then 0 else 1) + (if b ≤ 100 then 0 else 1),2)) (2*n)) r

theorem validate_spec (bs r n) :
    ((validate bs r n).1 = 0 ↔ Normal bs r n) ∧ (validate bs r n).2 = r*(2*n*2) := by
  constructor
  · simp [validate,IntervalWire.sweep_zero,Normal]
  · apply IntervalWire.sweep_cost
    intro i hi
    exact IntervalWire.sweep_cost _ _ _ (by simp)

def summary (bs : Bytes) (r n c : Nat) : Ext :=
  match r with
  | 0 => ⟨0,100,0,0⟩
  | k+1 => ext (low bs n c) (high bs (k+1) n c) k

def Inside (s : Span) (x : ℝ) := unitVal s.1 ≤ x ∧ x ≤ unitVal s.2
def Common (bs : Bytes) (r n : Nat) (x : Nat → ℝ) := ∀ c < 2*n,
  Inside (0,100) (x c) ∧ ∀ i < r, Inside (low bs n c i,high bs r n c i) (x c)
def band (s : Ext) : Span := (s.lo,s.hi)

theorem coordinate_exact {bs r n c} (hn : Normal bs r n) (hc : c < 2*n) (x : ℝ) :
    Inside (band (summary bs r n c)) x ↔
    Inside (0,100) x ∧ ∀ i < r, Inside (low bs n c i,high bs r n c i) x := by
  cases r with
  | zero => simp [summary,band]
  | succ k =>
    let s := summary bs (k+1) n c
    have h : Extremal _ _ k s := ext_spec (low bs n c) (high bs (k+1) n c) k
    change (unitVal s.lo ≤ x ∧ x ≤ unitVal s.hi) ↔ _
    constructor
    · rintro ⟨a,b⟩
      have hr := hn s.hiRow (by have := h.hiIndex; omega) c hc
      refine ⟨⟨((unit_le ..).2 (Nat.zero_le _)).trans a,b.trans ((unit_le ..).2 (h.hiSource ▸ hr.2))⟩,?_⟩
      intro i hi
      have bound := h.bounds i (by omega)
      exact ⟨((unit_le ..).2 bound.1).trans a,b.trans ((unit_le ..).2 bound.2)⟩
    · rintro ⟨_,all⟩
      rw [h.loSource,h.hiSource]
      exact ⟨(all _ (by have := h.loIndex; omega)).1,(all _ (by have := h.hiIndex; omega)).2⟩

end Nullivance.Recognition.JointMeasurements
