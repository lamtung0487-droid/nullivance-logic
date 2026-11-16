import Nullivance.RecognitionChunkedReference

namespace Nullivance.Recognition.ChunkedCost
open ChunkedReference (State)

/-- Charge one outer-row visit, generated variable digit heads, incoming digit
reads, and one Boolean-pair comparison when the equality latch is still true.
All are unit weights; this is not full runtime or bit complexity. -/
def step (s : State) (x : ContactDigitRow) : State × ℕ :=
  if s.valid then
    let h := SeededImport.step s.seed x
    let base := 1+h.built+h.reads
    match h.answer with
    | none => ({s with valid := false},base)
    | some b =>
      match s.ref with
      | [] => (⟨h.next,[],false,true⟩,base)
      | r::rs =>
        if s.equal then (⟨h.next,rs,decide (b=r),true⟩,base+1)
        else (⟨h.next,rs,false,true⟩,base)
  else (s,1)

theorem step_erases (s : State) (x : ContactDigitRow) :
    (step s x).1 = ChunkedReference.advance s x := by
  rcases s with ⟨seed,ref,eq,v⟩
  cases v with
  | false => rfl
  | true =>
    cases h : (SeededImport.step seed x).answer with
    | none => simp [step,ChunkedReference.advance,h]
    | some b => cases ref <;> cases eq <;> simp [step,ChunkedReference.advance,h]

def run (s : State) : List ContactDigitRow → State × ℕ
  | [] => (s,0)
  | x::xs =>
    let a := step s x
    let t := run a.1 xs
    (t.1,a.2+t.2)

theorem erases (s : State) (xs : List ContactDigitRow) :
    (run s xs).1 = ChunkedReference.feed s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run]
    rw [ih,step_erases]
    rfl

theorem append (s : State) (xs ys : List ContactDigitRow) :
    run s (xs++ys) =
      let a := run s xs
      let b := run a.1 ys
      (b.1,a.2+b.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons x xs ih => simp [run,ih,Nat.add_assoc]

/-- Invalidity suppresses validation work, but not outer-list traversal. -/
theorem invalid_exact (s : State) (h : s.valid = false) (xs : List ContactDigitRow) :
    run s xs = (s,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [run,step,h,ih,Nat.add_comm]

theorem outer_lower (s : State) (xs : List ContactDigitRow) :
    xs.length ≤ (run s xs).2 := by
  have hp (q : State) (x : ContactDigitRow) : 1 ≤ (step q x).2 := by
    unfold step
    split
    · dsimp only
      split
      · omega
      · split
        · omega
        · split <;> omega
    · exact Nat.le_refl _
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hi := ih (step s x).1
    have hs := hp s x
    simp only [run,List.length_cons]
    omega

/-- A carried equality latch can skip comparisons. Bound it by DR-0165's
unlatched fused comparison, plus the actual outer traversal of all rows. -/
theorem fused_upper (s : State) (hv : s.valid = true) (xs : List ContactDigitRow) :
    (run s xs).2 ≤
      FusedReference.charged (FusedReference.run s.seed xs s.ref) + xs.length := by
  induction xs generalizing s with
  | nil => simp [run,FusedReference.run,FusedReference.charged]
  | cons x xs ih =>
    rcases s with ⟨seed,ref,eq,v⟩
    dsimp only at hv
    subst v
    cases h : (SeededImport.step seed x).answer with
    | none =>
      have ht := invalid_exact (⟨seed,ref,eq,false⟩ : State) rfl xs
      simp [run,step,h,ht,FusedReference.run,FusedReference.charged]
      omega
    | some b =>
      cases ref with
      | nil =>
        have ht := ih (⟨(SeededImport.step seed x).next,[],false,true⟩ : State) rfl
        simp only [run,step,h,FusedReference.run,FusedReference.charged,
          List.length_cons,ite_true] at *
        omega
      | cons r rs =>
        cases eq with
        | false =>
          have ht := ih (⟨(SeededImport.step seed x).next,rs,false,true⟩ : State) rfl
          simp only [run,step,h,FusedReference.run,FusedReference.charged,
            List.length_cons,Bool.false_eq_true,ite_false,ite_true] at *
          omega
        | true =>
          have ht := ih (⟨(SeededImport.step seed x).next,rs,decide (b=r),true⟩ : State) rfl
          simp only [run,step,h,FusedReference.run,FusedReference.charged,
            List.length_cons,ite_true] at *
          omega

theorem zero_bound (ref : List Bool) (xs : List ContactDigitRow) :
    (run (ChunkedReference.initial 0 ref) xs).2 ≤
      (xs.map DigitImportCost.width).sum+7*xs.length := by
  have h := fused_upper (ChunkedReference.initial 0 ref) rfl xs
  have b := FusedReference.zero_bound xs ref
  change (run (ChunkedReference.initial 0 ref) xs).2 ≤
    FusedReference.charged (FusedReference.run [true] xs ref)+xs.length at h
  omega

/-- One dispatch charge for each chunk, including an empty chunk.
Chunk calls do not restart the seed or latch. -/
def chunks (s : State) : List (List ContactDigitRow) → State × ℕ
  | [] => (s,0)
  | xs::xss =>
    let a := run s xs
    let b := chunks a.1 xss
    (b.1,1+a.2+b.2)

theorem chunks_flatten (s : State) (xss : List (List ContactDigitRow)) :
    chunks s xss = ((run s xss.flatten).1,(run s xss.flatten).2+xss.length) := by
  induction xss generalizing s with
  | nil => rfl
  | cons xs xss ih =>
    simp [chunks,List.flatten_cons,append,ih]
    omega

theorem chunks_bound (ref : List Bool) (xss : List (List ContactDigitRow)) :
    (chunks (ChunkedReference.initial 0 ref) xss).2 ≤
      (xss.flatten.map DigitImportCost.width).sum+7*xss.flatten.length+xss.length := by
  rw [chunks_flatten]
  have h := zero_bound ref xss.flatten
  dsimp only
  omega

theorem chunks_matched_iff (c : ℕ) (ref : List Bool) (xss : List (List ContactDigitRow)) :
    ChunkedReference.finish (chunks (ChunkedReference.initial c ref) xss).1 = .matched ↔
      xss.flatten = encodeContactBlock c ref := by
  rw [chunks_flatten]
  dsimp only
  rw [erases,ChunkedReference.matched_iff]

end Nullivance.Recognition.ChunkedCost
