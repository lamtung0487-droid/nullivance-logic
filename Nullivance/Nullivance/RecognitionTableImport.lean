import Nullivance.RecognitionTableHull

namespace Nullivance.Recognition.TableImport
open Nullivance.Syntax FormulaBox PatternChecker TableHull

def widths (n : Nat) : List Raw → Nat × Nat
  | [] => (0,0)
  | r::rs => let t := widths n rs
             ((if r.size = n then 0 else 1) + t.1,t.2+1)

theorem widths_spec (n rs) : ((widths n rs).1 = 0 ↔ ∀ r ∈ rs, r.size = n) ∧
    (widths n rs).2 = rs.length := by
  induction rs with
  | nil => simp [widths]
  | cons r rs ih => by_cases h : r.size = n <;> simp [widths,h,ih.1,ih.2]

inductive Answer where
  | empty | badWidth | badValue | checked (v : Verdict)
  deriving DecidableEq, Repr

structure Work where
  widths : Nat := 0
  seeds : Nat := 0     -- input scalar reads used to initialize the n columns
  hull : Nat := 0      -- four min/max comparisons per newly read pair
  domain : Nat := 0    -- four scalar bound checks per column
  pattern : Nat := 0   -- DR-0190 scalar threshold comparisons
  deriving Repr, DecidableEq

def execute (τ : ℚ) (n : Nat) (input : List Raw) : Answer × Work :=
  match input with
  | [] => (.empty,{})
  | f::rs =>
    let w := widths n (f::rs)
    if w.1 ≠ 0 then (.badWidth,{widths := w.2}) else
    let t := build n f rs
    let d := checkCols t (List.range n)
    let pre : Work := {widths := w.2,seeds := 2*n,hull := hullOps t,domain := d.2}
    if d.1 ≠ 0 then (.badValue,pre) else
    let v := run τ (List.range n) (lowRow t) (upRow t) (rows n (f::rs))
    (.checked v.1,{pre with pattern := v.2})

def Rect (n : Nat) (rs : List Raw) := ∀ r ∈ rs, r.size = n

theorem input_cell {n input r a} (hw : Rect n input) (hr : r ∈ input) (ha : a < n) :
    row n r a = r[a]'(by rw [hw r hr]; exact ha) := by
  have har : a < r.size := by simpa [hw r hr] using ha
  simp [row,ha,har]

/-- Specification covers failures as well as the actual indices or signed formula.
No precondition of a trusted enclosing box or in-range data is passed in. -/
def Spec (τ : ℚ) (n : Nat) (input : List Raw) : Answer → Prop
  | .empty => input = []
  | .badWidth => ¬ Rect n input
  | .badValue => Rect n input ∧ ¬ Good n input
  | .checked v => Rect n input ∧ input ≠ [] ∧ ∃ b : Box,
      (∀ x ∈ states (rows n input), Fits b x) ∧
      (∀ c : Box, (∀ x ∈ states (rows n input), Fits c x) →
        Below c.lower b.lower ∧ Below b.upper c.upper) ∧
      Valid τ (List.range n) (rows n input) b v

theorem execute_spec (τ n input) : Spec τ n input (execute τ n input).1 := by
  cases input with
  | nil => rfl
  | cons f rs =>
    by_cases hw : (widths n (f::rs)).1 = 0
    · have rect := (widths_spec ..).1.mp hw
      by_cases hd : (checkCols (build n f rs) (List.range n)).1 = 0
      · simp only [execute,hw,hd,ne_eq,not_true_eq_false,if_false]
        let b := hullBox n f rs hd
        have fit (v) (hv : v ∈ states (rows n (f::rs))) : Fits b v := encloses n f rs v hv
        exact ⟨rect,List.cons_ne_nil _ _,b,fit,least n f rs,run_valid fit rfl rfl⟩
      · simp only [execute,hw,ne_eq,not_true_eq_false,if_false,if_pos hd]
        exact ⟨rect,mt (domain_iff ..).2 hd⟩
    · simpa [execute,hw,Spec,Rect] using fun hr => hw ((widths_spec ..).1.mpr hr)

def nodes : Formula → Nat
  | .atom _ => 1
  | .neg p => 1+nodes p
  | .conj p q | .disj p q | .oplus p q => 1+nodes p+nodes q

/-- Logical output words: one tag, plus indices or sign and formula nodes. -/
def words : Answer → Nat
  | .checked (.exactRows _ _) => 3
  | .checked (.separator _ p) => 2 + nodes p
  | _ => 1

def Work.comparisons (w : Work) := w.hull + w.domain + w.pattern
def Work.scalarReads (w : Work) := w.seeds + w.hull / 2 + w.domain + w.pattern
def total (report : Answer × Work) := report.2.widths + report.2.scalarReads +
  report.2.comparisons + words report.1

def selectedCount (τ : ℚ) {n} (t : Cache n) :=
    (selected false τ (lowRow t) (List.range n)).length +
    (selected true τ (upRow t) (List.range n)).length

theorem work_ok (τ n f rs) (hw : Rect n (f::rs)) (hg : Good n (f::rs)) :
    (execute τ n (f::rs)).2 = {
      widths := rs.length+1, seeds := 2*n, hull := 4*n*rs.length, domain := 4*n,
      pattern := 4*n + (rs.length+1) * selectedCount τ (build n f rs) } := by
  have w := (widths_spec ..).1.mpr hw
  have d := (domain_iff ..).2 hg
  simp [execute,w,d,build_cost,(cols_spec ..).2,(widths_spec ..).2,run_cost,selectedCount,rows]
  ring

theorem total_ok (τ n f rs) (hw : Rect n (f::rs)) (hg : Good n (f::rs)) :
    total (execute τ n (f::rs)) =
    (rs.length+1) + 6*n*(rs.length+1) + 12*n +
    2*(rs.length+1)*selectedCount τ (build n f rs) + words (execute τ n (f::rs)).1 := by
  simp only [total,work_ok τ n f rs hw hg,Work.scalarReads,Work.comparisons]
  have half : 4*n*rs.length / 2 = 2*n*rs.length := by
    rw [show 4*n*rs.length = (2*n*rs.length)*2 by ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [half]
  ring

theorem work_bad_width (τ n f rs) (h : ¬ Rect n (f::rs)) :
    execute τ n (f::rs) = (.badWidth,{widths := (rs.length+1)}) := by
  have w := mt (widths_spec n (f::rs)).1.mp h
  simp [execute,w,(widths_spec ..).2]

theorem work_bad_value (τ n f rs) (h : Rect n (f::rs)) (bad : ¬ Good n (f::rs)) :
    execute τ n (f::rs) = (.badValue,{
      widths := rs.length+1, seeds := 2*n, hull := 4*n*rs.length, domain := 4*n}) := by
  have w := (widths_spec ..).1.mpr h
  have d := mt (domain_iff n f rs).mp bad
  simp [execute,w,d,build_cost,(cols_spec ..).2,(widths_spec ..).2]
  ring

private theorem selected_len (τ : ℚ) (n : Nat) (hi : Bool) (r : Row) :
    (selected hi τ r (List.range n)).length ≤ 2*n := by
  have len (A : List Nat) : (ThresholdPatterns.lits A).length = 2*A.length := by
    induction A with
    | nil => rfl
    | cons a A ih => simp [ThresholdPatterns.lits] at ih ⊢; omega
  unfold selected
  rw [(prepare_spec ..).1]
  simpa [len] using (List.length_filter_le (sideBit hi τ r) (ThresholdPatterns.lits (List.range n)))

private theorem test_nodes (hi k ks) : nodes (ThresholdPatterns.test hi k ks) ≤ 3*ks.length+2 := by
  have lit (l : ThresholdPatterns.Lit) : nodes (ThresholdPatterns.literal l) ≤ 2 := by
    cases h : l.2 <;> simp [ThresholdPatterns.literal,h,nodes]
  induction ks with
  | nil => exact lit k
  | cons l ks ih =>
    have := lit l
    cases hi <;> simp only [ThresholdPatterns.test, Bool.false_eq_true, if_false, if_true,
      nodes,List.length_cons] at * <;> omega

private theorem missed_words (hi ls) : words (.checked (missed hi ls)) ≤ 3*ls.length+2 := by
  cases ls with
  | nil => simp [missed,words]
  | cons k ks =>
    have := test_nodes hi k ks
    simp only [missed,words,List.length_cons]
    omega

private theorem pattern_words (τ n lo up rs) :
    words (.checked (run τ (List.range n) lo up rs).1) ≤ 6*n+3 := by
  simp only [run]
  split
  · simp [words]
  · split
    · simp [words]
    · have := missed_words false (selected false τ lo (List.range n))
      have := selected_len τ n false lo
      change words (.checked (missed false (selected false τ lo (List.range n)))) ≤ _
      omega
    · have := missed_words true (selected true τ up (List.range n))
      have := selected_len τ n true up
      change words (.checked (missed true (selected true τ up (List.range n)))) ≤ _
      omega

theorem total_bound (τ n f rs) (hw : Rect n (f::rs)) (hg : Good n (f::rs)) :
    total (execute τ n (f::rs)) ≤ (rs.length+1) + 14*n*(rs.length+1) + 18*n + 3 := by
  let t := build n f rs
  have hk : selectedCount τ t ≤ 4*n := by
    unfold selectedCount
    have := selected_len τ n false (lowRow t)
    have := selected_len τ n true (upRow t)
    omega
  have out : words (execute τ n (f::rs)).1 ≤ 6*n+3 := by
    simpa only [execute,(widths_spec ..).1.mpr hw,(domain_iff ..).2 hg,ne_eq,not_true_eq_false,if_false]
      using pattern_words τ n (lowRow t) (upRow t) (rows n (f::rs))
  rw [total_ok τ n f rs hw hg]
  calc
    _ ≤ (rs.length+1) + 6*n*(rs.length+1) + 12*n + 2*(rs.length+1)*(4*n) + (6*n+3) :=
      Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _) out
    _ = _ := by ring

end Nullivance.Recognition.TableImport
