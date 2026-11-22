import Nullivance.RecognitionJointSnapshot

namespace Nullivance.Recognition.JointSnapshot
open JointAppend JointMeasurements ByteTable

/-- Original archive contains accepted packets only. Corruption is not a rejected
attempt to skip: an invalid archived packet stops recovery. No historical verdicts are exported. -/
def scan {n} (s : State n) : History → Option (State n) × Nat
  | [] => (some s,0)
  | p::ps =>
    if p.size ≠ 4*n then (none,1) else
    let v := check n p
    if v.1 ≠ 0 then (none,1+2*v.2) else
    let m := merge s p
    let t := scan m.1 ps
    (t.1,(1+2*v.2+m.2)+t.2)

theorem scan_cons_ok {n p} (g : GoodFrame n p) (s : State n) (ps) :
    scan s (p::ps) = ((scan (merge s p).1 ps).1,
      (1+4*(2*n)+(2*n)*(if s.count = 0 then 2 else 4))+(scan (merge s p).1 ps).2) := by
  simp [scan,g.1,(check_spec ..).1.mpr g.2,(check_spec ..).2,merge_cost]
  ring

theorem scan_cons_bad {n p} (bad : ¬ GoodFrame n p) (s : State n) (ps) :
    scan s (p::ps) = (none,if p.size = 4*n then 1+4*(2*n) else 1) := by
  by_cases w : p.size = 4*n
  · have nz : (check n p).1 ≠ 0 := fun z => bad ⟨w,(check_spec ..).1.mp z⟩
    simp [scan,w,nz,(check_spec ..).2]; ring
  · simp [scan,w]

theorem scan_spec (n) (past rows : History) (s : State n) :
    (scan (rebuild n past) rows).1 = some s ↔ Good n rows ∧ s = rebuild n (past++rows) := by
  induction rows generalizing past with
  | nil => simp [scan,Good,eq_comm]
  | cons p ps ih =>
    have gc : Good n (p::ps) ↔ GoodFrame n p ∧ Good n ps := by simp [Good]
    by_cases gp : GoodFrame n p
    · rw [scan_cons_ok gp,append_eq,ih,gc]
      simp [gp,List.append_assoc]
    · rw [scan_cons_bad gp,gc]; simp [gp]

/-- Work of k valid packets starting with a previously nonempty cache or with an empty one. -/
def replayWork (d prior k : Nat) :=
  k*(1+6*d) + (if prior=0 then k-1 else k)*(2*d)

theorem scan_cost (n) (past rows : History) (g : Good n rows) :
    (scan (rebuild n past) rows).2 = replayWork (2*n) past.length rows.length := by
  induction rows generalizing past with
  | nil => simp [scan,replayWork]
  | cons p ps ih =>
    have gp := g p (by simp)
    have gs : Good n ps := fun a ha => g a (by simp [ha])
    rw [scan_cons_ok gp,append_eq,ih _ gs]
    simp only [rebuild,List.length_cons,List.length_append,replayWork,Nat.add_sub_cancel]
    split <;> simp [Nat.add_mul] <;> ring

/-- Charge one comparison of byte cells or end markers per visited position. -/
def cmp : List UInt8 → List UInt8 → Bool × Nat
  | [],[] => (true,1)
  | a::as,b::bs => if a=b then let t := cmp as bs; (t.1,1+t.2) else (false,1)
  | _,_ => (false,1)

theorem cmp_iff (a b) : (cmp a b).1 = true ↔ a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmp]
  | cons a as ih =>
    cases b with
    | nil => simp [cmp]
    | cons b bs => by_cases e : a=b <;> simp [cmp,e,ih]

theorem cmp_self (a) : (cmp a a).2 = a.length+1 := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [cmp,ih]; omega

theorem cmp_bound (a b) : (cmp a b).2 ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [cmp]
  | cons a as ih =>
    cases b with
    | nil => simp [cmp]
    | cons b bs =>
      by_cases e : a=b
      · simp [cmp,e]; have := ih bs; omega
      · simp [cmp,e]

/-- Recompute from independent originals. Only an exact canonical byte match
releases a state. Charge one output-byte unit for constructing the expected
wire and the actual byte comparisons; no encoding or comparison on archive failure. -/
def restore (n : Nat) (rows : History) (wire : List UInt8) : Option (State n) × Nat :=
  let t := scan (init n) rows
  match t.1 with
  | none => (none,t.2)
  | some s =>
    let expected := save s
    let c := cmp expected wire
    (if c.1 then some s else none,t.2+expected.length+c.2)

theorem restore_iff (n rows wire s) :
    (restore n rows wire).1 = some s ↔
      Good n rows ∧ s = rebuild n rows ∧ wire = save s := by
  have sp (t : State n) : (scan (init n) rows).1 = some t ↔ Good n rows ∧ t = rebuild n rows := by
    simpa [init_eq] using scan_spec n [] rows t
  unfold restore
  dsimp only
  cases e : (scan (init n) rows).1 with
  | none =>
    change (none : Option (State n)) = some s ↔ _
    constructor
    · intro h; cases h
    · rintro ⟨g,rfl,_⟩
      have := (sp _).2 ⟨g,rfl⟩; simp_all
  | some t =>
    obtain ⟨g,rfl⟩ := (sp t).1 e
    change (if (cmp (save (rebuild n rows)) wire).1 = true then some (rebuild n rows) else none) = some s ↔ _
    by_cases ok : (cmp (save (rebuild n rows)) wire).1 = true
    · have w := (cmp_iff ..).1 ok
      rw [if_pos ok,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨g,rfl,w.symm⟩
      · exact fun h => h.2.1.symm
    · have w := mt (cmp_iff ..).2 ok
      rw [if_neg ok]
      constructor
      · intro h; cases h
      · rintro ⟨_,rfl,z⟩; exact (w z.symm).elim

theorem restore_saved_iff (n rows) (saved : State n) :
    (restore n rows (save saved)).1 = some saved ↔ Good n rows ∧ saved = rebuild n rows := by
  simp [restore_iff]

theorem forged_rejected {n rows} {t : State n} (bad : t ≠ rebuild n rows) :
    (restore n rows (save t)).1 = none := by
  cases e : (restore n rows (save t)).1 with
  | none => rfl
  | some s =>
    obtain ⟨_,hs,hw⟩ := (restore_iff ..).1 e
    exact False.elim (bad ((save_inj hw).trans hs))

theorem restore_work {n rows} (g : Good n rows) (wire) :
    (restore n rows wire).2 = replayWork (2*n) 0 rows.length +
      (save (rebuild n rows)).length + (cmp (save (rebuild n rows)) wire).2 := by
  have e := (scan_spec n [] rows (rebuild n rows)).2 (by simpa using g)
  have w := scan_cost n [] rows g
  simpa [restore,init_eq,e] using congrArg
    (fun k => k+(save (rebuild n rows)).length+(cmp (save (rebuild n rows)) wire).2) w

theorem restore_exact_cost {n rows} (g : Good n rows) :
    (restore n rows (save (rebuild n rows))).2 =
      replayWork (2*n) 0 rows.length + 2*(save (rebuild n rows)).length+1 := by
  rw [restore_work g,cmp_self]; omega

theorem resume_state {n rows wire s} (ok : (restore n rows wire).1 = some s)
    (later : History) :
    later.foldl (fun t a => (update t a).1) s = Current n (rows++later) := by
  obtain ⟨g,rfl,_⟩ := (restore_iff ..).1 ok
  have filt : rows.filter (accepts n) = rows := List.filter_eq_self.mpr fun a ha => (accepts_iff ..).2 (g a ha)
  have e : Current n rows = rebuild n rows := by simp [current_eq,filt]
  rw [← e]
  simp [Current,List.foldl_append]

theorem restore_resume {n rows wire s} (ok : (restore n rows wire).1 = some s)
    (later : History) (p : Bytes) :
    update (later.foldl (fun t a => (update t a).1) s) p = update (Current n (rows++later)) p := by
  rw [resume_state ok]

theorem resume_evidence {n rows wire s} (ok : (restore n rows wire).1 = some s)
    (later : History) {z} (hz : (report (later.foldl (fun t a => (update t a).1) s)).1 = .conflict z) :
    Evidence n (rows ++ later.filter (accepts n)) z ∧
    ¬ ∃ x, CommonFrames n (rows ++ later.filter (accepts n)) x := by
  rw [resume_state ok] at hz
  have g := ((restore_iff ..).1 ok).1
  have f : rows.filter (accepts n) = rows := List.filter_eq_self.mpr fun a ha => (accepts_iff ..).2 (g a ha)
  simpa [List.filter_append,f] using live_clash hz []

end Nullivance.Recognition.JointSnapshot
