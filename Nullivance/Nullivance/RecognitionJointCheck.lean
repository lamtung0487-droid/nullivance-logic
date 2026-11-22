import Nullivance.RecognitionJointExtrema

namespace Nullivance.Recognition.JointMeasurements
open ByteTable

abbrev Entry := Nat × Ext
def entries (bs : Bytes) (r n : Nat) : List Entry :=
  List.ofFn fun c : Fin (2*n) => (c.val,summary bs r n c)
def spans (es : List Entry) := es.map (fun e => band e.2)

/-- Instrument the actual fold: seed reads two source octets; each subsequent
row reads two octets and performs two endpoint comparisons. -/
def measured (l u : Nat → Nat) : Nat → Ext × Nat
  | 0 => (⟨l 0,u 0,0,0⟩,2)
  | k+1 =>
    let (s,w) := measured l u k
    let a := l (k+1); let b := u (k+1)
    let lowEnd := if s.lo < a then (a,k+1) else (s.lo,s.loRow)
    let upEnd := if b < s.hi then (b,k+1) else (s.hi,s.hiRow)
    (⟨lowEnd.1,upEnd.1,lowEnd.2,upEnd.2⟩,w+4)

theorem measured_spec (l u k) : measured l u k = (ext l u k,2+4*k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [measured,ih,ext,Nat.mul_succ,Nat.add_assoc]

def cache (bs : Bytes) (r n : Nat) : List (Entry × Nat) :=
  List.ofFn fun c : Fin (2*n) =>
    let a : Ext × Nat := match r with
      | 0 => (⟨0,100,0,0⟩,0)
      | k+1 => measured (low bs n c) (high bs (k+1) n c) k
    ((c.val,a.1),a.2)

theorem cache_spec (bs r n) : (cache bs r n).map Prod.fst = entries bs r n ∧
    ((cache bs r n).map Prod.snd).sum = 2*r*(2*n)+2*(r-1)*(2*n) := by
  cases r <;> simp [cache,entries,summary,measured_spec,List.map_ofFn,Function.comp_def]
  ring

def pick : List Entry → Option Entry × Nat
  | [] => (none,0)
  | e::es => let t := pick es
             (if e.2.hi < e.2.lo then some e else t.1,t.2+1)

theorem pick_spec (es) : (pick es).1 = es.find? (fun e => decide (e.2.hi < e.2.lo)) ∧
    (pick es).2 = es.length := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons a es ih => by_cases h : a.2.hi < a.2.lo <;> simp [pick,List.find?,h,ih.1,ih.2]

structure Clash where
  atom : Nat
  channel : Nat -- 0 = truth, 1 = falsity
  loRow : Nat
  hiRow : Nat
  loByte : Nat
  hiByte : Nat
  loValue : Nat
  hiValue : Nat
  deriving Repr, DecidableEq

def cite (r n : Nat) (e : Entry) : Clash :=
  ⟨e.1/2,e.1%2,e.2.loRow,e.2.hiRow,pos n e.2.loRow e.1,pos n (r+e.2.hiRow) e.1,e.2.lo,e.2.hi⟩

inductive Answer where
  | shortHeader | badLength | badThreshold | invalidRow
  | feasible (box : List Span) | conflict (why : Clash)
  deriving Repr, DecidableEq

def words : Answer → Nat
  | .feasible b => 1+2*b.length
  | .conflict _ => 9
  | _ => 1

def diagnose (bs : Bytes) (r n : Nat) : Answer × Nat :=
  let m := cache bs r n
  let es := m.map Prod.fst
  let t := pick es
  let a := match t.1 with
    | none => Answer.feasible (spans es)
    | some e => Answer.conflict (cite r n e)
  (a, (m.map Prod.snd).sum + t.2 + words a)

def run (bs : Bytes) : Answer × Nat :=
  if bs.size < 3 then (.shortHeader,1) else
  let r := octet bs 0; let n := octet bs 1
  if bs.size ≠ 3+4*r*n then (.badLength,3) else
  if octet bs 2 > 100 then (.badThreshold,4) else
  let ck := validate bs r n
  if ck.1 ≠ 0 then (.invalidRow,4+2*ck.2) else
  let res := diagnose bs r n
  (res.1,3+2*ck.2+res.2)

def Framed (bs : Bytes) := bs.size = 3+4*octet bs 0*octet bs 1 ∧ octet bs 2 ≤ 100

/-- The length is explicit, so an inadvertently truncated answer cannot pass. -/
def Represents (b : List Span) (x : Nat → ℝ) := ∀ (c : Fin b.length), Inside b[c.val] (x c.val)

/-- Source-attested conflicting inequalities on the same atom and channel. -/
def Genuine (bs : Bytes) (r n : Nat) (z : Clash) :=
  let c := 2*z.atom+z.channel
  z.atom < n ∧ z.channel < 2 ∧ z.loRow < r ∧ z.hiRow < r ∧ z.loRow ≠ z.hiRow ∧
  z.loByte = pos n z.loRow c ∧ z.hiByte = pos n (r+z.hiRow) c ∧
  ∃ (hl : z.loByte < bs.size) (hu : z.hiByte < bs.size),
    z.loValue = (bs[z.loByte]'hl).toNat ∧ z.hiValue = (bs[z.hiByte]'hu).toNat ∧ z.hiValue < z.loValue

private theorem pos_bound {n k r c} (hk : k < 2*r) (hc : c < 2*n) :
    pos n k c < 3+4*r*n := by
  have hh := Nat.mul_le_mul_right n hk
  rw [Nat.succ_mul] at hh
  unfold pos
  nlinarith

private theorem clash_spec {bs : Bytes} {r n c} (hf : bs.size = 3+4*r*n) (hn : Normal bs r n)
    (hc : c < 2*n) (bad : (summary bs r n c).hi < (summary bs r n c).lo) :
    Genuine bs r n (cite r n (c,summary bs r n c)) ∧ ¬ ∃ x, Common bs r n x := by
  cases r with
  | zero => simp [summary] at bad
  | succ k =>
    let s := summary bs (k+1) n c
    have h : Extremal _ _ k s := ext_spec (low bs n c) (high bs (k+1) n c) k
    have li : s.loRow < k+1 := Nat.lt_succ_of_le h.loIndex
    have ui : s.hiRow < k+1 := Nat.lt_succ_of_le h.hiIndex
    change s.hi < s.lo at bad
    have ne : s.loRow ≠ s.hiRow := by
      intro e
      have hh := (hn s.loRow li c hc).1
      rw [← h.loSource,e,← h.hiSource] at hh
      omega
    have hl : pos n s.loRow c < bs.size := hf ▸ pos_bound (by omega) hc
    have hu : pos n (k+1+s.hiRow) c < bs.size := hf ▸ pos_bound (by omega) hc
    constructor
    · change Genuine bs (k+1) n (cite (k+1) n (c,s))
      simp only [Genuine,cite,Nat.div_add_mod]
      exact ⟨by omega,by omega,li,ui,ne,trivial,trivial,hl,hu,
        by simpa [low,octet,hl] using h.loSource,
        by simpa [high,octet,hu] using h.hiSource,bad⟩
    · rintro ⟨x,hx⟩
      have both := (coordinate_exact hn hc (x c)).2 (hx c hc)
      have le : unitVal s.lo ≤ unitVal s.hi := both.1.trans both.2
      exact (not_le_of_gt bad) ((unit_le ..).1 le)

def VerdictSpec (bs : Bytes) (r n : Nat) : Answer → Prop
  | .feasible b => b.length = 2*n ∧ (∃ x, Represents b x) ∧
      ∀ x, Represents b x ↔ Common bs r n x
  | .conflict z => Genuine bs r n z ∧ ¬ ∃ x, Common bs r n x
  | _ => False

theorem diagnose_spec {bs : Bytes} {r n} (hf : bs.size = 3+4*r*n) (hn : Normal bs r n) :
    VerdictSpec bs r n (diagnose bs r n).1 := by
  let es := entries bs r n
  simp only [diagnose,(cache_spec ..).1]
  change VerdictSpec bs r n (match (pick es).1 with | none => .feasible (spans es) | some e => .conflict (cite r n e))
  rw [(pick_spec es).1]
  cases h : es.find? _ with
  | some e =>
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨c,rfl⟩ := List.mem_ofFn.mp (show e ∈ entries bs r n from hm)
    have hb := List.find?_some (p := fun e : Entry => decide (e.2.hi < e.2.lo)) h
    exact clash_spec hf hn c.isLt (by simpa using hb)
  | none =>
    have no := List.find?_eq_none.mp h
    have good (i : Fin (2*n)) : (summary bs r n i).lo ≤ (summary bs r n i).hi := by
      have mem : (i.val,summary bs r n i) ∈ es := List.mem_ofFn.mpr ⟨i,rfl⟩
      simpa using no _ mem
    have rep (x : Nat → ℝ) : Represents (spans es) x ↔
        ∀ c < 2*n, Inside (band (summary bs r n c)) (x c) := by
      simp [Represents,spans,es,entries,Fin.forall_iff]
    refine ⟨by simp [spans,es,entries],⟨fun c => unitVal (summary bs r n c).lo,(rep _).2 ?_⟩,?_⟩
    · intro c hc
      exact ⟨le_rfl,(unit_le ..).2 (good ⟨c,hc⟩)⟩
    · intro x
      rw [rep]
      exact forall_congr' fun c => forall_congr' fun hc => coordinate_exact hn hc (x c)

theorem framed_run {bs : Bytes} (hf : Framed bs) :
    let r := octet bs 0; let n := octet bs 1; let d := 2*n
    run bs = if (validate bs r n).1 = 0 then
      let a := (diagnose bs r n).1
      (a,3+4*r*d+2*r*d+2*(r-1)*d+d+words a)
      else (.invalidRow,4+4*r*d) := by
  dsimp only
  by_cases h : (validate bs (octet bs 0) (octet bs 1)).1 = 0 <;>
    simp [run,hf.1,Nat.not_lt.mpr hf.2,h,(validate_spec ..).2,diagnose,
      (cache_spec ..).1,(cache_spec ..).2,(pick_spec ..).2,entries] <;> ring

/-- Total contract, including malformed files and invalid single-row constraints. -/
def FileSpec (bs : Bytes) (a : Answer) :=
  let r := octet bs 0; let n := octet bs 1
  match a with
  | .shortHeader => bs.size < 3
  | .badLength => 3 ≤ bs.size ∧ bs.size ≠ 3+4*r*n
  | .badThreshold => bs.size = 3+4*r*n ∧ 100 < octet bs 2
  | .invalidRow => Framed bs ∧ ¬ Normal bs r n
  | other => Framed bs ∧ Normal bs r n ∧ VerdictSpec bs r n other

theorem run_spec (bs : Bytes) : FileSpec bs (run bs).1 := by
  by_cases short : bs.size < 3
  · simp [run,short,FileSpec]
  by_cases len : bs.size = 3+4*(octet bs 0)*(octet bs 1)
  · by_cases cap : octet bs 2 ≤ 100
    · have hf : Framed bs := ⟨len,cap⟩
      rw [framed_run hf]
      split
      · rename_i z
        have normal := (validate_spec ..).1.mp z
        have sp := diagnose_spec len normal
        generalize he : (diagnose bs (octet bs 0) (octet bs 1)).1 = a at sp ⊢
        cases a <;> first | exact False.elim sp | exact ⟨hf,normal,sp⟩
      · rename_i z
        exact ⟨hf,mt (validate_spec ..).1.mpr z⟩
    · simp [run,len,Nat.lt_of_not_ge cap,FileSpec]
  · simp [run,short,len,FileSpec,Nat.le_of_not_gt short]

/-- The cited pair alone is contradictory; no other row is needed. -/
theorem pair_alone {bs r n z} (h : Genuine bs r n z) :
    let c := 2*z.atom+z.channel
    ¬ ∃ x : ℝ, unitVal (low bs n c z.loRow) ≤ x ∧ x ≤ unitVal (high bs r n c z.hiRow) := by
  obtain ⟨_,_,_,_,_,el,eu,hl,hu,vl,vu,lt⟩ := h
  dsimp only
  rintro ⟨x,a,b⟩
  have le := (unit_le ..).1 (a.trans b)
  simp only [low,high,← el,← eu,octet,Array.getElem?_eq_getElem hl,
    Array.getElem?_eq_getElem hu,Option.getD_some] at le
  omega

theorem format_cost (bs : Bytes) :
    (bs.size < 3 → run bs = (.shortHeader,1)) ∧
    (3 ≤ bs.size → bs.size ≠ 3+4*(octet bs 0)*(octet bs 1) → run bs = (.badLength,3)) ∧
    (bs.size = 3+4*(octet bs 0)*(octet bs 1) → 100 < octet bs 2 →
      run bs = (.badThreshold,4)) := by
  exact ⟨fun h => by simp [run,h],fun h l => by simp [run,Nat.not_lt.mpr h,l],
    fun l q => by simp [run,l,q]⟩

end Nullivance.Recognition.JointMeasurements
