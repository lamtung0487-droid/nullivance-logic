import Nullivance.RecognitionThresholdPatterns

namespace Nullivance.Recognition.PatternChecker
open Nullivance.Syntax Nullivance.Semantics Nullivance.Continuous FormulaBox ThresholdPatterns
abbrev Row := Nat → ℚ × ℚ
def read (r : Row) (l : Lit) := if l.2 then (r l.1).2 else (r l.1).1
def liftRow (r : Row) : Valuation := fun a => ((r a).1,(r a).2)
def sideBit (hi : Bool) (τ : ℚ) (r : Row) (l : Lit) := decide (τ ≤ read r l) == hi

theorem bit_spec (hi τ r l) : sideBit hi τ r l = true ↔ Side hi (τ:ℝ) (val (liftRow r) l) := by
  obtain ⟨a,c⟩ := l
  cases hi <;> cases c <;> simp [sideBit,Side,val,literal,evalC,neg2,liftRow,read]

/-- Each visit reads one scalar and compares it with the rational threshold. -/
def prepare (hi : Bool) (τ : ℚ) (r : Row) : List Lit → List Lit × Nat
  | [] => ([],0)
  | l::ls => let (tail,c) := prepare hi τ r ls
             (if sideBit hi τ r l then l::tail else tail,c+1)

def probe (hi : Bool) (τ : ℚ) (r : Row) : List Lit → Bool × Nat
  | [] => (true,0)
  | l::ls => let (ok,c) := probe hi τ r ls
             (sideBit hi τ r l && ok,c+1)

theorem prepare_spec (hi τ r ls) :
    (prepare hi τ r ls).1 = ls.filter (sideBit hi τ r) ∧ (prepare hi τ r ls).2 = ls.length := by
  induction ls with
  | nil => exact ⟨rfl,rfl⟩
  | cons l ls ih => cases h : sideBit hi τ r l <;> simp [prepare,List.filter,h,ih.1,ih.2]

theorem probe_spec (hi τ r ls) :
    ((probe hi τ r ls).1 = true ↔ ∀ l ∈ ls, Side hi (τ:ℝ) (val (liftRow r) l)) ∧
    (probe hi τ r ls).2 = ls.length := by
  induction ls with
  | nil => simp [probe]
  | cons l ls ih => simp [probe,ih.1,ih.2,bit_spec]

/-- Visit every row, keeping the first matching occurrence (zero-based). -/
def scan (hi : Bool) (τ : ℚ) (ls : List Lit) : List Row → Option Nat × Nat
  | [] => (none,0)
  | r::rs => let (next,c) := scan hi τ ls rs
             let (ok,k) := probe hi τ r ls
             (if ok then some 0 else next.map Nat.succ,c+k)

theorem scan_spec (hi τ ls rs) :
    (scan hi τ ls rs).1 = rs.findIdx? (fun r => (probe hi τ r ls).1) ∧
    (scan hi τ ls rs).2 = rs.length * ls.length := by
  induction rs with
  | nil => simp [scan]
  | cons r rs ih =>
    cases h : (probe hi τ r ls).1 <;>
      simp [scan,List.findIdx?_cons,h,ih.1,ih.2,(probe_spec hi τ r ls).2,Nat.succ_mul]

def selected (hi τ r A) := (prepare hi τ r (lits A)).1
def lookup (hi τ e A rs) := (scan hi τ (selected hi τ e A) rs).1

theorem lookup_spec (hi τ e A rs) :
    (lookup hi τ e A rs).isSome ↔ ∃ r ∈ rs, ∀ l ∈ lits A,
      Side hi (τ:ℝ) (val (liftRow e) l) → Side hi (τ:ℝ) (val (liftRow r) l) := by
  simp [lookup,(scan_spec ..).1,List.findIdx?_isSome,(probe_spec ..).1,
    selected,(prepare_spec ..).1,bit_spec]

def states (rs : List Row) : Set Valuation := {v | ∃ r ∈ rs, liftRow r = v}

theorem lookup_match {τ : ℚ} {A rs} {b : Box} (fit : ∀ v ∈ states rs, Fits b v)
    (hi : Bool) (e : Row) (he : liftRow e = corner b hi) :
    (lookup hi τ e A rs).isSome ↔ ∃ v ∈ states rs, Match (τ:ℝ) A v (corner b hi) := by
  rw [lookup_spec]
  constructor
  · rintro ⟨r,hr,h⟩
    have hv : liftRow r ∈ states rs := ⟨r,hr,rfl⟩
    refine ⟨_,hv,fun l hl => ?_⟩
    have hh := h l hl
    rw [he] at hh
    cases hi with
    | false =>
      refine ⟨fun ht => ?_,fun ht => ht.trans (eval_mono _ _ (fit _ hv).1 (literal l)).1⟩
      by_contra! hn
      exact (not_lt_of_ge ht) (hh hn)
    | true => exact ⟨fun ht => ht.trans (eval_mono _ _ (fit _ hv).2 (literal l)).1,hh⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,h⟩
    refine ⟨r,hr,fun l hl => ?_⟩
    rw [he]
    have hh := h l hl
    cases hi <;> simp [Side,← not_le,hh]

inductive Verdict where
  | infeasible
  | exactRows (low high : Nat)
  | separator (sign : Sign) (formula : Formula)
  deriving DecidableEq, Repr

def missed (hi : Bool) : List Lit → Verdict
  | [] => .infeasible
  | k::ks => .separator (if hi then .Tneg else .Tpos) (test hi k ks)

def run (τ : ℚ) (A : List Nat) (lo up : Row) (rs : List Row) : Verdict × Nat :=
  let L := prepare false τ lo (lits A)
  let U := prepare true τ up (lits A)
  let x := scan false τ L.1 rs
  let y := scan true τ U.1 rs
  let out := if rs.isEmpty then .infeasible else
    match x.1, y.1 with
    | some i, some j => .exactRows i j
    | none, _ => missed false L.1
    | _, none => missed true U.1
  (out,L.2 + U.2 + x.2 + y.2)

theorem run_cost (τ A lo up rs) : (run τ A lo up rs).2 =
    4*A.length + rs.length * ((selected false τ lo A).length + (selected true τ up A).length) := by
  have len : (lits A).length = 2*A.length := by
    induction A with
    | nil => rfl
    | cons a A ih => simp [lits] at ih ⊢; omega
  simp only [run,selected,(prepare_spec ..).2,(scan_spec ..).2,len,Nat.mul_add]
  omega

theorem run_cost_bound (τ A lo up rs) : (run τ A lo up rs).2 ≤ 4*A.length*(rs.length+1) := by
  have len : (lits A).length = 2*A.length := by
    induction A with
    | nil => rfl
    | cons a A ih => simp [lits] at ih ⊢; omega
  have h (hi e) : (selected hi τ e A).length ≤ 2*A.length := by
    rw [selected,(prepare_spec ..).1,← len]
    exact List.length_filter_le ..
  have hh := Nat.mul_le_mul_left rs.length (Nat.add_le_add (h false lo) (h true up))
  rw [run_cost]
  calc
    _ ≤ 4*A.length + rs.length*(2*A.length + 2*A.length) := Nat.add_le_add_left hh _
    _ = _ := by ring

theorem run_accepts (τ A lo up rs i j) :
    (run τ A lo up rs).1 = .exactRows i j ↔
    lookup false τ lo A rs = some i ∧ lookup true τ up A rs = some j := by
  cases rs with
  | nil => simp [run,lookup,scan]
  | cons r rs =>
    change (if (r::rs).isEmpty then Verdict.infeasible else
      match lookup false τ lo A (r::rs), lookup true τ up A (r::rs) with
      | some u, some w => Verdict.exactRows u w
      | none, _ => missed false (selected false τ lo A)
      | _, none => missed true (selected true τ up A)) = .exactRows i j ↔ _
    cases x : lookup false τ lo A (r::rs) <;> cases y : lookup true τ up A (r::rs) <;>
      simp [missed] <;> split <;> simp

theorem run_exact_iff {τ : ℚ} {A lo up rs} {b : Box} (hne : (states rs).Nonempty)
    (fit : ∀ v ∈ states rs, Fits b v) (hl : liftRow lo = b.lower) (hu : liftRow up = b.upper) :
    (∃ i j, (run τ A lo up rs).1 = .exactRows i j) ↔ Exact (τ:ℝ) A (states rs) b := by
  rw [exact_iff_patterns hne fit]
  have LL := lookup_match (τ := τ) (A := A) fit false lo hl
  have UU := lookup_match (τ := τ) (A := A) fit true up hu
  simp only [corner, Bool.false_eq_true, if_false, if_true] at LL UU
  rw [← LL, ← UU]
  simp only [run_accepts]
  cases lookup false τ lo A rs <;> cases lookup true τ up A rs <;> simp

/-- Correctness of the particular failed test, not just failure of exactness. -/
def Valid (τ : ℚ) (A : List Nat) (rs : List Row) (b : Box) : Verdict → Prop
  | .infeasible => rs = []
  | .exactRows i j => ∃ (hi : i < rs.length) (hj : j < rs.length),
      Match (τ:ℝ) A (liftRow rs[i]) b.lower ∧ Match (τ:ℝ) A (liftRow rs[j]) b.upper
  | .separator s p => Uses A p ∧ (∀ v ∈ states rs, Holds (τ:ℝ) s (evalC v p)) ∧
      ¬ Certifies b (τ:ℝ) s p

private theorem valid_miss {τ A rs b hi e} (he : liftRow e = corner b hi)
    (hn : lookup hi τ e A rs = none) :
    Valid τ A rs b (missed hi (selected hi τ e A)) := by
  have mem (l : Lit) : l ∈ selected hi τ e A ↔ l ∈ lits A ∧ Side hi (τ:ℝ) (val (liftRow e) l) := by
    simp [selected,(prepare_spec ..).1,bit_spec]
  have no (r) (hr : r ∈ rs) : ¬ ∀ l ∈ selected hi τ e A, Side hi (τ:ℝ) (val (liftRow r) l) := by
    intro h
    have := (lookup_spec ..).2 ⟨r,hr,fun l hl hh => h l ((mem l).2 ⟨hl,hh⟩)⟩
    simp [hn] at this
  cases hs : selected hi τ e A with
  | nil =>
    cases rs with
    | nil => rfl
    | cons r rs => exact False.elim (no r (by simp) (by simp [hs]))
  | cons k ks =>
    let p := test hi k ks
    have hk : k ∈ selected hi τ e A := by simp [hs]
    have htail (l) (hl : l ∈ ks) : l ∈ selected hi τ e A := by simp [hs,hl]
    have hp : Uses A p := test_uses ((mem_lits ..).1 ((mem k).1 hk).1)
      (fun l hl => (mem_lits ..).1 ((mem l).1 (htail l hl)).1)
    have hend : Side hi (τ:ℝ) (evalC (corner b hi) p).1 := by
      rw [← he]
      exact (test_spec ..).2 ⟨((mem k).1 hk).2,fun l hl => ((mem l).1 (htail l hl)).2⟩
    have hrows (v) (hv : v ∈ states rs) : ¬ Side hi (τ:ℝ) (evalC v p).1 := by
      obtain ⟨r,hr,rfl⟩ := hv
      intro h
      apply no r hr
      simpa only [hs,List.forall_mem_cons] using (test_spec ..).1 h
    cases hi with
    | false => exact ⟨hp,fun v hv => le_of_not_gt (hrows v hv),
          fun hc => (not_le_of_gt hend) ((certifies_iff ..).1 hc)⟩
    | true => exact ⟨hp,fun v hv => lt_of_not_ge (hrows v hv),
          fun hc => (not_lt_of_ge hend) ((certifies_iff ..).1 hc)⟩

private theorem at_index {hi τ e A rs i b} (he : liftRow e = corner b hi)
    (fit : ∀ v ∈ states rs, Fits b v) (found : lookup hi τ e A rs = some i) :
    ∃ h : i < rs.length, Match (τ:ℝ) A (liftRow rs[i]) (corner b hi) := by
  unfold lookup at found
  rw [(scan_spec ..).1,List.findIdx?_eq_some_iff_getElem] at found
  obtain ⟨h,hp,_⟩ := found
  refine ⟨h,fun l hl => ?_⟩
  have inside := fit (liftRow rs[i]) ⟨_,List.getElem_mem h,rfl⟩
  have req : Side hi (τ:ℝ) (val (corner b hi) l) → Side hi (τ:ℝ) (val (liftRow rs[i]) l) := by
    intro hh
    apply (probe_spec ..).1.mp hp l
    simpa [selected,(prepare_spec ..).1,hl,bit_spec,he] using hh
  cases hi with
  | false =>
    refine ⟨fun ht => ?_,fun ht => ht.trans (eval_mono _ _ inside.1 (literal l)).1⟩
    by_contra! hn
    exact (not_lt_of_ge ht) (req hn)
  | true => exact ⟨fun ht => ht.trans (eval_mono _ _ inside.2 (literal l)).1,req⟩

theorem run_valid {τ A lo up rs b} (fit : ∀ v ∈ states rs, Fits b v)
    (hl : liftRow lo = b.lower) (hu : liftRow up = b.upper) :
    Valid τ A rs b (run τ A lo up rs).1 := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    let rows := r::rs
    change Valid τ A rows b (match lookup false τ lo A rows, lookup true τ up A rows with
      | some i, some j => Verdict.exactRows i j
      | none, _ => missed false (selected false τ lo A)
      | _, none => missed true (selected true τ up A))
    cases x : lookup false τ lo A rows with
    | none => exact valid_miss (b := b) hl x
    | some i =>
      cases y : lookup true τ up A rows with
      | none => exact valid_miss (b := b) hu y
      | some j =>
        obtain ⟨h,hh⟩ := at_index (b := b) hl fit x
        obtain ⟨k,hk⟩ := at_index (b := b) hu fit y
        exact ⟨h,k,hh,hk⟩

end Nullivance.Recognition.PatternChecker
