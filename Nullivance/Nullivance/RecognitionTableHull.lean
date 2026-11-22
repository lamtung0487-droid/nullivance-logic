import Nullivance.RecognitionPatternChecker

namespace Nullivance.Recognition.TableHull
open FormulaBox PatternChecker Nullivance.Continuous

abbrev Cell := ℚ × ℚ
abbrev Raw := Array Cell
abbrev Span := Cell × Cell
def zero : Cell := (0,0)
def row (n : Nat) (r : Raw) : Row := fun a => if a < n then r[a]?.getD zero else zero
def embed (x : Cell) : TruthObj := (x.1,x.2)
def joinCell (x : Cell) (s : Span) : Span :=
  ((min x.1 s.1.1,min x.2 s.1.2),(max x.1 s.2.1,max x.2 s.2.2))

/-- One pass down a column; read each pair once, make four comparisons per merge. -/
def column (n a : Nat) (first : Raw) : List Raw → Span × Nat
  | [] => let x := row n first a; ((x,x),0)
  | r::rs => let t := column n a first rs
             (joinCell (row n r a) t.1,t.2 + 4)

theorem column_cost (n a first rs) : (column n a first rs).2 = 4*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [column,ih,Nat.mul_succ]

theorem column_bounds (n a first rs) (y : TruthObj) :
    (y ≤ embed (column n a first rs).1.1 ↔ ∀ r ∈ first::rs, y ≤ embed (row n r a)) ∧
    (embed (column n a first rs).1.2 ≤ y ↔ ∀ r ∈ first::rs, embed (row n r a) ≤ y) := by
  induction rs with
  | nil => simp [column]
  | cons r rs ih =>
    have low (x z : Cell) : y ≤ embed (min x.1 z.1,min x.2 z.2) ↔ y ≤ embed x ∧ y ≤ embed z := by
      simp [Prod.le_def,embed, Rat.cast_min]; tauto
    have up (x z : Cell) : embed (max x.1 z.1,max x.2 z.2) ≤ y ↔ embed x ≤ y ∧ embed z ≤ y := by
      simp [Prod.le_def,embed, Rat.cast_max]; tauto
    simp only [column,joinCell,low,up,ih.1,ih.2,List.forall_mem_cons]
    tauto

/-- Materialized, shared endpoints (not functions that rebuild a hull on lookup). -/
def build (n : Nat) (f : Raw) (rs : List Raw) := Vector.ofFn (n := n) fun i => column n i.val f rs
abbrev Cache (n : Nat) := Vector (Span × Nat) n
def spanAt {n} (t : Cache n) (a : Nat) : Span :=
  if h : a < n then (t[a]).1 else (zero,zero)
def lowRow {n} (t : Cache n) : Row := fun a => (spanAt t a).1
def upRow {n} (t : Cache n) : Row := fun a => (spanAt t a).2
def hullOps {n} (t : Cache n) := (List.range n).map (fun a => (t.toArray[a]?.map Prod.snd).getD 0) |>.sum

theorem build_cost (n f rs) : hullOps (build n f rs) = n * (4*rs.length) := by
  unfold hullOps
  have h : (List.range n).map (fun a => (((build n f rs).toArray[a]?).map Prod.snd).getD 0) =
      (List.range n).map (fun _ => 4*rs.length) := by
    apply List.map_congr_left
    intro a ha
    have ha' : a < n := List.mem_range.mp ha
    simp [build,ha',column_cost]
  rw [h]
  simp

theorem bounds (n f rs a) (y : TruthObj) :
    (y ≤ liftRow (lowRow (build n f rs)) a ↔ ∀ r ∈ f::rs, y ≤ liftRow (row n r) a) ∧
    (liftRow (upRow (build n f rs)) a ≤ y ↔ ∀ r ∈ f::rs, liftRow (row n r) a ≤ y) := by
  by_cases ha : a < n
  · simpa [lowRow,upRow,spanAt,ha,build,liftRow,embed] using column_bounds n a f rs y
  · simp [lowRow,upRow,spanAt,ha,liftRow,row]; aesop

abbrev rows (n : Nat) (rs : List Raw) := rs.map (row n)

theorem encloses (n f rs) (v) (hv : v ∈ states (rows n (f::rs))) :
    Below (liftRow (lowRow (build n f rs))) v ∧ Below v (liftRow (upRow (build n f rs))) := by
  obtain ⟨_,h,rfl⟩ := hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨fun a => ((bounds n f rs a _).1.mp le_rfl) r hr,
         fun a => ((bounds n f rs a _).2.mp le_rfl) r hr⟩

theorem least (n f rs) (other : Box) (h : ∀ v ∈ states (rows n (f::rs)), Fits other v) :
    Below other.lower (liftRow (lowRow (build n f rs))) ∧
    Below (liftRow (upRow (build n f rs))) other.upper := by
  have hh (r) (hr : r ∈ f::rs) := h _ ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩
  exact ⟨fun a => (bounds n f rs a _).1.mpr (fun r hr => (hh r hr).1 a),
         fun a => (bounds n f rs a _).2.mpr (fun r hr => (hh r hr).2 a)⟩

def domainFaults (s : Span) : Nat :=
  (if 0 ≤ s.1.1 then 0 else 1) + (if 0 ≤ s.1.2 then 0 else 1) +
  (if s.2.1 ≤ 1 then 0 else 1) + (if s.2.2 ≤ 1 then 0 else 1)

def checkCols {n} (t : Cache n) : List Nat → Nat × Nat
  | [] => (0,0)
  | a::as => let u := checkCols t as
             (domainFaults (spanAt t a) + u.1,4+u.2)

def Legal (s : Span) := 0 ≤ s.1.1 ∧ 0 ≤ s.1.2 ∧ s.2.1 ≤ 1 ∧ s.2.2 ≤ 1

theorem cols_spec {n} (t : Cache n) (as : List Nat) :
    ((checkCols t as).1 = 0 ↔ ∀ a ∈ as, Legal (spanAt t a)) ∧
    (checkCols t as).2 = 4*as.length := by
  have ok (s : Span) : domainFaults s = 0 ↔ Legal s := by
    simp [domainFaults,Legal,Nat.add_eq_zero_iff]; tauto
  induction as with
  | nil => simp [checkCols]
  | cons a as ih => simp [checkCols,Nat.add_eq_zero_iff,ok,ih.1,ih.2,Nat.mul_succ,Nat.add_comm,and_comm]

theorem legal_all {n} {t : Cache n} (h : (checkCols t (List.range n)).1 = 0) (a : Nat) :
    Legal (spanAt t a) := by
  by_cases ha : a < n
  · exact (cols_spec ..).1.mp h a (List.mem_range.mpr ha)
  · simp [Legal,spanAt,ha,zero]

def Good (n : Nat) (rs : List Raw) := ∀ r ∈ rs, ∀ a, InSquare (liftRow (row n r) a)

private theorem legal_edges {n} (t : Cache n) (a : Nat) : Legal (spanAt t a) ↔
    ((0,0) : TruthObj) ≤ liftRow (lowRow t) a ∧ liftRow (upRow t) a ≤ (1,1) := by
  simp only [Legal,Prod.le_def,liftRow,lowRow,upRow,and_assoc]
  norm_cast

theorem domain_iff (n f rs) :
    (checkCols (build n f rs) (List.range n)).1 = 0 ↔ Good n (f::rs) := by
  constructor
  · intro h r hr a
    have L := legal_all h a
    have hv := encloses n f rs _ ⟨_,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩
    obtain ⟨l,u⟩ := (legal_edges ..).mp L
    exact ⟨⟨l.1.trans (hv.1 a).1,(hv.2 a).1.trans u.1⟩,
           ⟨l.2.trans (hv.1 a).2,(hv.2 a).2.trans u.2⟩⟩
  · intro h
    apply (cols_spec ..).1.mpr
    intro a _
    have l := (bounds n f rs a (0,0)).1.mpr (fun r hr => ⟨(h r hr a).1.1,(h r hr a).2.1⟩)
    have u := (bounds n f rs a (1,1)).2.mpr (fun r hr => ⟨(h r hr a).1.2,(h r hr a).2.2⟩)
    exact (legal_edges ..).mpr ⟨l,u⟩

def hullBox (n f rs) (h : (checkCols (build n f rs) (List.range n)).1 = 0) : Box :=
  let t := build n f rs
  have fit := encloses n f rs _ ⟨row n f,List.mem_map.mpr ⟨f,by simp,rfl⟩,rfl⟩
  have ord (a) : liftRow (lowRow t) a ≤ liftRow (upRow t) a :=
    le_trans (fit.1 a) (fit.2 a)
  have edges (a) : ((0,0) : TruthObj) ≤ liftRow (lowRow t) a ∧ liftRow (upRow t) a ≤ (1,1) := by
    exact (legal_edges ..).mp (legal_all h a)
  { lower := liftRow (lowRow t), upper := liftRow (upRow t)
    ordered := ord
    lower_mem := fun a => ⟨⟨(edges a).1.1,((ord a).trans (edges a).2).1⟩,
                            ⟨(edges a).1.2,((ord a).trans (edges a).2).2⟩⟩
    upper_mem := fun a => ⟨⟨((edges a).1.trans (ord a)).1,(edges a).2.1⟩,
                            ⟨((edges a).1.trans (ord a)).2,(edges a).2.2⟩⟩ }

end Nullivance.Recognition.TableHull
