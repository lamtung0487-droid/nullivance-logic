import Nullivance.RecognitionFusedReference

namespace Nullivance.Recognition.ChunkedReference
open ReferenceImport (Verdict)

structure State where
  seed : List Bool
  ref : List Bool
  equal : Bool := true
  valid : Bool := true
  deriving DecidableEq, Repr

/-- The reference is supplied in full at initialization; only rows are chunked. -/
def initial (c : ℕ) (ref : List Bool) : State := ⟨(c+1).bits,ref,true,true⟩

/-- A mismatch latches but does not prevent later format validation.
An invalid state is absorbing. The remaining reference is consumed in lockstep. -/
def advance (s : State) (x : ContactDigitRow) : State :=
  if s.valid then
    let h := SeededImport.step s.seed x
    match h.answer with
    | none => {s with valid := false}
    | some b =>
      match s.ref with
      | [] => ⟨h.next,[],false,true⟩
      | r::rs => ⟨h.next,rs,s.equal && decide (b=r),true⟩
  else s

/-- No final verdict is returned at a chunk boundary. -/
def feed (s : State) (xs : List ContactDigitRow) : State := xs.foldl advance s

/-- Call only when the caller declares end of the row input, not at every chunk.
This function cannot authenticate that an external stream has actually ended. -/
def finish (s : State) : Verdict :=
  if s.valid then
    FusedReference.combine s.equal (FusedReference.finish (some []) s.ref)
  else .invalid

private def meaning (s : State) (xs : List ContactDigitRow) : Verdict :=
  if s.valid then FusedReference.combine s.equal (FusedReference.run s.seed xs s.ref).verdict
  else .invalid

private theorem combine_and (a b : Bool) (v : Verdict) :
    FusedReference.combine (a && b) v =
      FusedReference.combine a (FusedReference.combine b v) := by
  cases a <;> cases b <;> cases v <;> rfl

private theorem meaning_advance (s : State) (x : ContactDigitRow) (xs : List ContactDigitRow) :
    meaning (advance s x) xs = meaning s (x::xs) := by
  rcases s with ⟨seed,ref,eq,valid⟩
  cases valid with
  | false => rfl
  | true =>
    cases h : (SeededImport.step seed x).answer with
    | none =>
      simp only [advance,meaning,h,FusedReference.run]
      cases eq <;> rfl
    | some b =>
      cases ref with
      | nil =>
        simp only [advance,meaning,h,FusedReference.run]
        change FusedReference.combine false
          (FusedReference.run (SeededImport.step seed x).next xs []).verdict =
          FusedReference.combine eq (FusedReference.combine false
            (FusedReference.run (SeededImport.step seed x).next xs []).verdict)
        cases eq <;> cases (FusedReference.run (SeededImport.step seed x).next xs []).verdict <;> rfl
      | cons r rs =>
        simp only [advance,meaning,h,FusedReference.run]
        exact combine_and eq (decide (b=r)) _

theorem feed_append (s : State) (xs ys : List ContactDigitRow) :
    feed s (xs++ys) = feed (feed s xs) ys := by
  simp [feed,List.foldl_append]

theorem feed_nil (s : State) : feed s [] = s := rfl

private theorem meaning_feed (s : State) (xs ys : List ContactDigitRow) :
    meaning (feed s xs) ys = meaning s (xs++ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change meaning (feed (advance s x) xs) ys = meaning s ((x::xs)++ys)
    rw [ih,meaning_advance]
    rfl

/-- Equivalence is exact for any finite block and supplied canonical clock seed. -/
theorem batch_equiv (c : ℕ) (ref : List Bool) (xs : List ContactDigitRow) :
    finish (feed (initial c ref) xs) = (ReferenceImport.check (c+1).bits xs ref).verdict := by
  have h := meaning_feed (initial c ref) xs []
  have hf (s : State) : meaning s [] = finish s := rfl
  rw [hf,List.append_nil] at h
  rw [h]
  simp only [meaning,initial]
  rw [show FusedReference.combine true
      (FusedReference.run (c+1).bits xs ref).verdict =
      (FusedReference.run (c+1).bits xs ref).verdict by
        cases (FusedReference.run (c+1).bits xs ref).verdict <;> rfl]
  exact FusedReference.batch_equiv _ _ _

theorem matched_iff (c : ℕ) (ref : List Bool) (xs : List ContactDigitRow) :
    finish (feed (initial c ref) xs) = .matched ↔ xs = encodeContactBlock c ref := by
  rw [batch_equiv,ReferenceImport.matched_iff]

theorem invalid_iff (c : ℕ) (ref : List Bool) (xs : List ContactDigitRow) :
    finish (feed (initial c ref) xs) = .invalid ↔ checkContactBlock c xs = none := by
  rw [batch_equiv,ReferenceImport.invalid_iff]

/-- A list of chunks may include arbitrary empty chunks. -/
def feedChunks (s : State) (chunks : List (List ContactDigitRow)) : State :=
  chunks.foldl feed s

theorem chunks_flatten (s : State) (chunks : List (List ContactDigitRow)) :
    feedChunks s chunks = feed s chunks.flatten := by
  induction chunks generalizing s with
  | nil => rfl
  | cons xs xss ih =>
    simp only [feedChunks,List.foldl_cons]
    change feedChunks (feed s xs) xss = feed s (xs::xss).flatten
    rw [ih]
    simp [List.flatten_cons,feed_append]

theorem chunks_matched_iff (c : ℕ) (ref : List Bool) (chunks : List (List ContactDigitRow)) :
    finish (feedChunks (initial c ref) chunks) = .matched ↔
      chunks.flatten = encodeContactBlock c ref := by
  rw [chunks_flatten,matched_iff]

theorem invalid_absorbing (s : State) (h : s.valid = false) (xs : List ContactDigitRow) :
    feed s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change feed (advance s x) xs = s
    rw [show advance s x = s by simp [advance,h]]
    exact ih

/-- Even a matched prefix can be extended by an invalid row. A chunk boundary
alone is therefore not a sound declaration that the complete stream matches. -/
theorem premature_finish :
    let s := feed (initial 0 [true]) [expectedContactRow 0 true]
    finish s = .matched ∧ finish (feed s [([],[],[])]) = .invalid := by decide +kernel

end Nullivance.Recognition.ChunkedReference
