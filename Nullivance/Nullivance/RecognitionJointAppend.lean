import Nullivance.RecognitionJointCheck

namespace Nullivance.Recognition.JointAppend
open ByteTable JointMeasurements
abbrev History := List Bytes
def frameAt (h : History) (i : Nat) : Bytes := h[i]?.getD #[]
def L (h : History) (c i : Nat) := octet (frameAt h i) c
def U (h : History) (n c i : Nat) := octet (frameAt h i) (2*n+c)

def GoodFrame (n : Nat) (p : Bytes) := p.size = 4*n ∧
  ∀ c < 2*n, octet p c ≤ octet p (2*n+c) ∧ octet p (2*n+c) ≤ 100
def Good (n : Nat) (h : History) := ∀ p ∈ h, GoodFrame n p

structure State (n : Nat) where
  count : Nat
  data : Vector Ext (2*n)
  deriving Repr, DecidableEq

def blank : Ext := ⟨0,100,0,0⟩
def init (n : Nat) : State n := ⟨0,Vector.replicate _ blank⟩

def rebuild (n : Nat) (h : History) : State n := ⟨h.length,Vector.ofFn fun c =>
  match h.length with
  | 0 => blank
  | k+1 => ext (L h c) (U h n c) k⟩

theorem ext_agrees {l u l' u' : Nat → Nat} (k)
    (hl : ∀ i ≤ k, l i = l' i) (hu : ∀ i ≤ k, u i = u' i) :
    ext l u k = ext l' u' k := by
  induction k with
  | zero => simp [ext,hl,hu]
  | succ k ih =>
    simp only [ext,ih (fun i hi => hl i (by omega)) (fun i hi => hu i (by omega)),
      hl (k+1) le_rfl,hu (k+1) le_rfl]

theorem old_frame (h : History) (tail : History) (i : Nat) (hi : i < h.length) :
    frameAt (h++tail) i = frameAt h i := by simp [frameAt,List.getElem?_append,hi]

theorem last_frame (h : History) (p : Bytes) : frameAt (h++[p]) h.length = p := by
  simp [frameAt]

def check (n : Nat) (p : Bytes) := IntervalWire.sweep (fun c =>
  let l := octet p c; let u := octet p (2*n+c)
  ((if l ≤ u then 0 else 1)+(if u ≤ 100 then 0 else 1),2)) (2*n)

theorem check_spec (n p) : ((check n p).1 = 0 ↔ ∀ c < 2*n,
    octet p c ≤ octet p (2*n+c) ∧ octet p (2*n+c) ≤ 100) ∧ (check n p).2 = (2*n)*2 := by
  exact ⟨by simp [check,IntervalWire.sweep_zero],IntervalWire.sweep_cost _ _ _ (by simp)⟩

/-- A value and its source-row occurrence move together. The first real row
seeds both ends even when they equal the ambient defaults. -/
def cell (i : Nat) (s : Ext) (a b : Nat) : Ext × Nat :=
  if i = 0 then (⟨a,b,0,0⟩,2) else
  let lo := if s.lo < a then (a,i) else (s.lo,s.loRow)
  let up := if b < s.hi then (b,i) else (s.hi,s.hiRow)
  (⟨lo.1,up.1,lo.2,up.2⟩,4)

def merge {n} (s : State n) (p : Bytes) : State n × Nat :=
  let t := Vector.ofFn fun c : Fin (2*n) => cell s.count s.data[c.val] (octet p c) (octet p (2*n+c))
  (⟨s.count+1,t.map Prod.fst⟩,(t.toList.map Prod.snd).sum)

theorem merge_cost {n} (s : State n) (p) : (merge s p).2 = (2*n)*(if s.count = 0 then 2 else 4) := by
  by_cases hz : s.count = 0 <;> simp [merge,cell,hz,Vector.toList_ofFn,List.map_ofFn,Function.comp_def]

theorem init_eq (n) : init n = rebuild n [] := by
  simp [init,rebuild,Vector.ext_iff]

theorem append_eq (n) (h : History) (p) :
    (merge (rebuild n h) p).1 = rebuild n (h++[p]) := by
  simp only [merge,rebuild,List.length_append,List.length_singleton,State.mk.injEq,true_and]
  apply Vector.ext
  intro c hc
  simp only [Vector.getElem_map,Vector.getElem_ofFn]
  have hl : L (h++[p]) c h.length = octet p c := by simp [L,last_frame]
  have hu : U (h++[p]) n c h.length = octet p (2*n+c) := by simp [U,last_frame]
  cases e : h.length with
  | zero =>
    rw [e] at hl hu
    simp [cell,ext,hl,hu]
  | succ k =>
    have eq := ext_agrees (l := L (h++[p]) c) (u := U (h++[p]) n c)
      (l' := L h c) (u' := U h n c) k
      (fun i hi => by simp [L,old_frame h [p] i (by omega)])
      (fun i hi => by simp [U,old_frame h [p] i (by omega)])
    rw [e] at hl hu
    simp only [cell,Nat.succ_ne_zero,if_false,ext,eq,hl,hu]

def listing {n} (s : State n) : List Entry :=
  List.ofFn fun c : Fin (2*n) => (c.val,s.data[c.val])

/-- loByte and hiByte in THIS API are relative to their own immutable row
packets, not offsets in a rewritten two-plane batch file. -/
def localCite (n : Nat) (e : Entry) : Clash :=
  {cite 0 n e with loByte := e.1,hiByte := 2*n+e.1}

def report {n} (s : State n) : Answer × Nat :=
  let es := listing s
  let t := pick es
  let a := match t.1 with
    | none => Answer.feasible (spans es)
    | some e => Answer.conflict (localCite n e)
  (a,t.2+words a)

theorem report_cost {n} (s : State n) : (report s).2 = 2*n+words (report s).1 := by
  simp [report,(pick_spec ..).2,listing]

/-- Rejection is transactional; the next good packet uses the same row index.
Even after a conflict, a valid row is processed and a new verdict exported. -/
def update {n} (s : State n) (p : Bytes) : State n × Answer × Nat :=
  if p.size ≠ 4*n then (s,.badLength,2) else
  let v := check n p
  if v.1 ≠ 0 then (s,.invalidRow,2+2*v.2) else
  let m := merge s p
  let a := report m.1
  (m.1,a.1,1+2*v.2+m.2+a.2)

theorem update_ok {n} (s : State n) {p} (hp : GoodFrame n p) :
    update s p = ((merge s p).1,(report (merge s p).1).1,
      1+4*(2*n)+(2*n)*(if s.count = 0 then 2 else 4)+(2*n)+words (report (merge s p).1).1) := by
  simp [update,hp.1,(check_spec ..).1.mpr hp.2,(check_spec ..).2,merge_cost,report_cost]
  ring

theorem update_reject {n} (s : State n) (p : Bytes) :
    (p.size ≠ 4*n → update s p = (s,.badLength,2)) ∧
    (p.size = 4*n → ¬ GoodFrame n p → update s p = (s,.invalidRow,2+4*(2*n))) := by
  refine ⟨fun w => by simp [update,w],?_⟩
  intro w bad
  have nz : (check n p).1 ≠ 0 := fun hz => bad ⟨w,(check_spec ..).1.mp hz⟩
  simp [update,w,nz,(check_spec ..).2]
  ring

theorem update_rebuild {n} (h : History) {p} (hp : GoodFrame n p) :
    (update (rebuild n h) p).1 = rebuild n (h++[p]) ∧
    (update (rebuild n h) p).2.1 = (report (rebuild n (h++[p]))).1 := by
  simp [update_ok _ hp,append_eq]

end Nullivance.Recognition.JointAppend
