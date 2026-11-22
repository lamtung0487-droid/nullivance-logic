import Nullivance.RecognitionJointAppendSource

namespace Nullivance.Recognition.JointAppend
open ByteTable JointMeasurements

def accepts (n : Nat) (p : Bytes) : Bool := decide (p.size = 4*n ∧ (check n p).1 = 0)
theorem accepts_iff (n p) : accepts n p = true ↔ GoodFrame n p := by
  simp [accepts,GoodFrame,(check_spec ..).1]

/-- Specification history filters rejected attempts; state stores no history. -/
theorem replay_state (n) (h attempts : History) :
    attempts.foldl (fun s p => (update s p).1) (rebuild n h) =
      rebuild n (h ++ attempts.filter (accepts n)) := by
  induction attempts generalizing h with
  | nil => simp
  | cons p ps ih =>
    by_cases g : GoodFrame n p
    · have ok := (accepts_iff n p).2 g
      simp [List.foldl_cons,ok,(update_rebuild h g).1,ih,List.append_assoc]
    · have no : accepts n p = false := by simpa [Bool.eq_false_iff,accepts_iff] using g
      have unchanged : (update (rebuild n h) p).1 = rebuild n h := by
        by_cases w : p.size = 4*n
        · rw [(update_reject _ _).2 w g]
        · rw [(update_reject _ _).1 w]
      simp [List.foldl_cons,no,unchanged,ih]

def Current (n : Nat) (attempts : History) :=
  attempts.foldl (fun s p => (update s p).1) (init n)

theorem current_eq (n attempts) :
    Current n attempts = rebuild n (attempts.filter (accepts n)) := by
  simp [Current,init_eq,replay_state]

theorem retained_good (n) (attempts : History) : Good n (attempts.filter (accepts n)) := by
  intro p hp
  exact (accepts_iff ..).1 (List.mem_filter.mp hp).2

def CommonFrames (n : Nat) (h : History) (x : Nat → ℝ) := ∀ c < 2*n,
    Inside (0,100) (x c) ∧ ∀ i < h.length, Inside (L h c i,U h n c i) (x c)

theorem common_pack (n h x) : Common (pack n h) h.length n x ↔ CommonFrames n h x := by
  unfold Common CommonFrames
  refine forall_congr' fun c => forall_congr' fun hc => and_congr_right fun _ => ?_
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [(pack_cells hc hi).1,(pack_cells hc hi).2]

theorem feasible_source {n h b} (hg : Good n h) (out : (report (rebuild n h)).1 = .feasible b) :
    b.length = 2*n ∧ (∃ x, Represents b x) ∧ ∀ x, Represents b x ↔ CommonFrames n h x := by
  have eq := diagnose_eq n h
  rw [out] at eq
  have sp := diagnose_spec (pack_size n h) (pack_normal hg)
  rw [← eq] at sp
  exact ⟨sp.1,sp.2.1,fun x => (sp.2.2 x).trans (common_pack ..)⟩

theorem evidence_refutes {n h z} (e : Evidence n h z) : ¬ ∃ x, CommonFrames n h x := by
  obtain ⟨atn,ch,lo,hi,li,ui,_,lb,ub,vl,vu,lt⟩ := e
  rintro ⟨x,hx⟩
  let c := 2*z.atom+z.channel
  have all := (hx c (by dsimp [c]; omega)).2
  have bad := (unit_le ..).1 ((all z.loRow li).1.trans (all z.hiRow ui).2)
  change z.loByte = c at lo
  change z.hiByte = 2*n+c at hi
  rw [← lo] at hi
  simp only [L,U,frameAt,octet,List.getElem?_eq_getElem li,List.getElem?_eq_getElem ui,
    ← lo,← hi,Array.getElem?_eq_getElem lb,Array.getElem?_eq_getElem ub,Option.getD_some] at bad
  omega

theorem live_clash {n attempts z} (out : (report (Current n attempts)).1 = .conflict z) :
    ∀ suffix, Evidence n (attempts.filter (accepts n) ++ suffix) z ∧
      ¬ ∃ x, CommonFrames n (attempts.filter (accepts n) ++ suffix) x := by
  rw [current_eq] at out
  intro suffix
  have e := evidence_persists (conflict_source (retained_good n attempts) out) suffix
  exact ⟨e,evidence_refutes e⟩

end Nullivance.Recognition.JointAppend
