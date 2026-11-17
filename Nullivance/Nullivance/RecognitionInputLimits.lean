import Nullivance.RecognitionRowRestoreCost

namespace Nullivance.Recognition.InputLimits
open ChunkedReference (State)

/-- Inspect at most limit+1 list shapes, without computing the full length. -/
def fits {α : Type} : ℕ → List α → Bool × ℕ
  | _,[] => (true,1)
  | 0,_::_ => (false,1)
  | n+1,_::xs =>
    let r := fits n xs
    (r.1,r.2+1)

theorem fits_spec {α : Type} (n : ℕ) (xs : List α) :
    (fits n xs).1 = true ↔ xs.length ≤ n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [fits]
  | succ n ih => cases xs <;> simp [fits,ih]

theorem fits_bound {α : Type} (n : ℕ) (xs : List α) : (fits n xs).2 ≤ n+1 := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [fits]
  | succ n ih =>
    cases xs with
    | nil => simp [fits]
    | cons x xs => have h := ih xs; simp only [fits]; omega

def RowFits (d : ℕ) (x : ContactDigitRow) : Prop :=
  x.1.length ≤ d ∧ x.2.1.length ≤ d ∧ x.2.2.length ≤ d

/-- Eagerly test all three field caps; charge two Boolean AND gates. -/
def row (d : ℕ) (x : ContactDigitRow) : Bool × ℕ :=
  let a := fits d x.1
  let b := fits d x.2.1
  let c := fits d x.2.2
  (a.1 && b.1 && c.1,a.2+b.2+c.2+2)

theorem row_spec (d : ℕ) (x : ContactDigitRow) : (row d x).1 = true ↔ RowFits d x := by
  simp [row,RowFits,Bool.and_eq_true,fits_spec,and_assoc]

theorem row_bound (d : ℕ) (x : ContactDigitRow) : (row d x).2 ≤ 3*d+5 := by
  have ha := fits_bound d x.1
  have hb := fits_bound d x.2.1
  have hc := fits_bound d x.2.2
  simp only [row]
  omega

/-- Inspect one outer shape per call; each visited row adds one branch.
At zero remaining rows, reject a nonempty tail without inspecting its fields. -/
def history (d : ℕ) : ℕ → List ContactDigitRow → Bool × ℕ
  | _,[] => (true,1)
  | 0,_::_ => (false,1)
  | n+1,x::xs =>
    let r := row d x
    if r.1 then
      let t := history d n xs
      (t.1,1+r.2+1+t.2)
    else (false,1+r.2+1)

theorem history_spec (d n : ℕ) (xs : List ContactDigitRow) :
    (history d n xs).1 = true ↔ xs.length ≤ n ∧ ∀ x ∈ xs, RowFits d x := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [history]
  | succ n ih =>
    cases xs with
    | nil => simp [history]
    | cons x xs =>
      by_cases h : (row d x).1 = true
      · have hr := (row_spec d x).mp h
        simp [history,h,ih,hr]
      · have hr : ¬ RowFits d x := fun ht => h ((row_spec d x).mpr ht)
        simp [history,h,hr]

theorem history_bound (d n : ℕ) (xs : List ContactDigitRow) :
    (history d n xs).2 ≤ n*(3*d+7)+1 := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [history]
  | succ n ih =>
    cases xs with
    | nil => simp [history]
    | cons x xs =>
      have hr := row_bound d x
      have ht := ih xs
      by_cases h : (row d x).1 = true <;> simp [history,h] <;> nlinarith

theorem width_bound (d : ℕ) (xs : List ContactDigitRow)
    (h : ∀ x ∈ xs, RowFits d x) :
    (xs.map DigitImportCost.width).sum ≤ 3*d*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rcases hx with ⟨ha,hb,hc⟩
    simp only [List.map_cons,List.sum_cons,List.length_cons,DigitImportCost.width]
    nlinarith

/-- Resource rejection is deliberately distinct from a checked invalid snapshot. -/
inductive Outcome where
  | limited
  | checked (result : Option State)
  deriving DecidableEq, Repr

def Admitted (b n d : ℕ) (xs : List ContactDigitRow) (wire : List Bool) : Prop :=
  wire.length ≤ b ∧ xs.length ≤ n ∧ ∀ x ∈ xs, RowFits d x

/-- Gates run before the original parser/replay pipeline. No full length scans. -/
def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) : Outcome × ℕ :=
  let w := fits b wire
  if w.1 then
    let h := history d n xs
    if h.1 then
      let r := RowRestoreCost.restoreZero ref xs wire
      (.checked r.1,w.2+1+h.2+1+r.2)
    else (.limited,w.2+1+h.2+1)
  else (.limited,w.2+1)

theorem limited_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) :
    (restore b n d ref xs wire).1 = .limited ↔ ¬ Admitted b n d xs wire := by
  simp only [restore]
  by_cases hw : (fits b wire).1 = true
  · have hl := (fits_spec b wire).mp hw
    by_cases hh : (history d n xs).1 = true
    · have hs := (history_spec d n xs).mp hh
      have ha : Admitted b n d xs wire := ⟨hl,hs⟩
      simp [hw,hh,ha]
    · have hs := mt (history_spec d n xs).mpr hh
      have ha : ¬ Admitted b n d xs wire := fun h => hs h.2
      simp [hw,hh,ha]
  · have hl := mt (fits_spec b wire).mpr hw
    have ha : ¬ Admitted b n d xs wire := fun h => hl h.1
    simp [hw,ha]

theorem admitted_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) (h : Admitted b n d xs wire) :
    (restore b n d ref xs wire).1 = .checked (RowCheckpoint.restore 0 ref xs wire) := by
  have hw := (fits_spec b wire).mpr h.1
  have hh := (history_spec d n xs).mpr h.2
  simp [restore,hw,hh,RowRestoreCost.zero_erases]

theorem checked_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) (r : Option State) :
    (restore b n d ref xs wire).1 = .checked r ↔
      Admitted b n d xs wire ∧ RowCheckpoint.restore 0 ref xs wire = r := by
  by_cases h : Admitted b n d xs wire
  · rw [admitted_result b n d ref xs wire h]
    simp [h]
  · rw [(limited_iff b n d ref xs wire).mpr h]
    simp [h]

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (wire : List Bool) (s : State)
    (h : (restore b n d ref xs wire).1 = .checked (some s)) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  exact RowCheckpoint.resume_state 0 ref xs suffix wire s
    ((checked_iff b n d ref xs wire (some s)).mp h).2

/-- A limit-only bound, valid for all input sizes, including oversized inputs. -/
theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) :
    (restore b n d ref xs wire).2 ≤ 3*b+n*(6*d+14)+11 := by
  have hw := fits_bound b wire
  have hh := history_bound d n xs
  by_cases hwb : (fits b wire).1 = true
  · by_cases hhb : (history d n xs).1 = true
    · have hl := (fits_spec b wire).mp hwb
      obtain ⟨hn,hd⟩ := (history_spec d n xs).mp hhb
      have hwidth := width_bound d xs hd
      have hr := RowRestoreCost.zero_bound ref xs wire
      have hm : 3*d*xs.length ≤ 3*d*n := Nat.mul_le_mul_left (3*d) hn
      simp only [restore,hwb,hhb,ite_true]
      nlinarith
    · simp [restore,hwb,hhb]; nlinarith
  · simp [restore,hwb]; nlinarith

end Nullivance.Recognition.InputLimits
