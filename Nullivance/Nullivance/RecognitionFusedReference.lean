import Nullivance.RecognitionReferenceImport

namespace Nullivance.Recognition.FusedReference
open ReferenceImport (Verdict)

/-- An invalid suffix overrides a previously observed reference mismatch. -/
def combine (equal : Bool) (tail : Verdict) : Verdict :=
  match tail with
  | .invalid => .invalid
  | .mismatch => .mismatch
  | .matched => if equal then .matched else .mismatch

def finish (answer : Option (List Bool)) (ref : List Bool) : Verdict :=
  match answer with
  | none => .invalid
  | some bs => if bs = ref then .matched else .mismatch

theorem finish_cons (b : Bool) (answer : Option (List Bool)) (ref : List Bool) :
    finish (answer.map (b::·)) ref =
      match ref with
      | [] => combine false (finish answer [])
      | r::rs => combine (decide (b=r)) (finish answer rs) := by
  cases answer with
  | none => cases ref <;> rfl
  | some bs =>
    cases ref with
    | nil =>
      by_cases h : bs = [] <;> simp [finish,combine,h]
    | cons r rs =>
      by_cases h : b=r <;> by_cases t : bs=rs <;> simp [finish,combine,h,t]

theorem finish_batch (seed : List Bool) (xs : List ContactDigitRow) (ref : List Bool) :
    finish (SeededImport.run seed xs).answer ref =
      (ReferenceImport.check seed xs ref).verdict := by
  unfold ReferenceImport.check
  dsimp only
  cases h : (SeededImport.run seed xs).answer with
  | none => rfl
  | some bs =>
    dsimp only
    rw [(DigitImportCost.cmp_spec bs ref).1]
    simp [finish]

structure Result where
  verdict : Verdict
  visits : ℕ
  built : ℕ
  reads : ℕ
  comparisons : ℕ
  deriving DecidableEq, Repr

/-- One Boolean comparison at each valid visited row that has a reference head.
Continue after mismatch to preserve invalid-over-mismatch priority. This removes
the recovered-mark list, not the recursive call stack or the input lists. -/
def run (seed : List Bool) : List ContactDigitRow → List Bool → Result
  | [], ref => ⟨finish (some []) ref,0,0,0,0⟩
  | x::xs, ref =>
    let s := SeededImport.step seed x
    match s.answer with
    | none => ⟨.invalid,1,s.built,s.reads,0⟩
    | some b =>
      match ref with
      | [] =>
        let t := run s.next xs []
        ⟨combine false t.verdict,t.visits+1,s.built+t.built,s.reads+t.reads,
          t.comparisons⟩
      | r::rs =>
        let same := decide (b=r)
        let t := run s.next xs rs
        ⟨combine same t.verdict,t.visits+1,s.built+t.built,s.reads+t.reads,
          1+t.comparisons⟩

theorem invariant (seed : List Bool) (xs : List ContactDigitRow) (ref : List Bool) :
    (run seed xs ref).verdict = finish (SeededImport.run seed xs).answer ref ∧
    (run seed xs ref).visits = (SeededImport.run seed xs).visits ∧
    (run seed xs ref).built = (SeededImport.run seed xs).built ∧
    (run seed xs ref).reads = (SeededImport.run seed xs).reads ∧
    (run seed xs ref).comparisons ≤ xs.length := by
  induction xs generalizing seed ref with
  | nil => exact ⟨rfl,rfl,rfl,rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    cases h : (SeededImport.step seed x).answer with
    | none => simp [run,SeededImport.run,h,finish]
    | some b =>
      cases ref with
      | nil =>
        obtain ⟨he,hv,hb,hr,hq⟩ := ih (SeededImport.step seed x).next []
        simp only [run,SeededImport.run,h,finish_cons]
        exact ⟨congrArg (combine false) he,by omega,by omega,by omega,by
          simp only [List.length_cons]; omega⟩
      | cons r rs =>
        obtain ⟨he,hv,hb,hr,hq⟩ := ih (SeededImport.step seed x).next rs
        simp only [run,SeededImport.run,h,finish_cons,List.length_cons]
        exact ⟨congrArg (combine (decide (b=r))) he,by omega,by omega,by omega,by omega⟩

/-- Verdict equivalence holds even with an arbitrary (possibly incorrect) seed.
Semantic interpretation at a clock still needs the canonical-seed invariant. -/
theorem batch_equiv (seed : List Bool) (xs : List ContactDigitRow) (ref : List Bool) :
    (run seed xs ref).verdict = (ReferenceImport.check seed xs ref).verdict :=
  (invariant seed xs ref).1.trans (finish_batch seed xs ref)

theorem matched_iff (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (run (c+1).bits xs ref).verdict = .matched ↔ xs = encodeContactBlock c ref := by
  rw [batch_equiv,ReferenceImport.matched_iff]

theorem invalid_iff (c : ℕ) (xs : List ContactDigitRow) (ref : List Bool) :
    (run (c+1).bits xs ref).verdict = .invalid ↔ checkContactBlock c xs = none := by
  rw [batch_equiv,ReferenceImport.invalid_iff]

def charged (r : Result) := r.built+r.reads+r.comparisons

theorem zero_bound (xs : List ContactDigitRow) (ref : List Bool) :
    charged (run [true] xs ref) ≤ (xs.map DigitImportCost.width).sum+6*xs.length := by
  obtain ⟨_,_,hb,hr,hq⟩ := invariant [true] xs ref
  have h := (SeededImport.zero_bound xs).2.2.2
  unfold charged
  rw [hb,hr]
  omega

theorem canonical_comparisons (c : ℕ) (bs ref : List Bool) :
    (run (c+1).bits (encodeContactBlock c bs) ref).comparisons =
      min bs.length ref.length := by
  induction bs generalizing c ref with
  | nil => rfl
  | cons b bs ih =>
    have h := congrArg Prod.fst (SeededImport.step_reference c (expectedContactRow c b))
    dsimp only at h
    rw [DigitImportCost.row_canonical] at h
    have hn : (SeededImport.step (c+1).bits (expectedContactRow c b)).next =
        (c+1+1).bits := allowanceInc_bits _
    cases ref with
    | nil => simp [encodeContactBlock,run,h,hn,ih]
    | cons r rs => simp [encodeContactBlock,run,h,hn,ih]; omega

theorem sharp (k : ℕ) :
    let n := 2^k-1
    let bs := List.replicate n false
    let xs := encodeContactBlock 0 bs
    charged (run [true] xs bs) = (xs.map DigitImportCost.width).sum+6*n := by
  dsimp only
  let n := 2^k-1
  let bs := List.replicate n false
  let xs := encodeContactBlock 0 bs
  obtain ⟨_,_,hb,hr,_⟩ := invariant [true] xs bs
  have hq := canonical_comparisons 0 bs bs
  change (run [true] xs bs).comparisons = min bs.length bs.length at hq
  simp only [min_self] at hq
  have hl : bs.length = n := List.length_replicate
  have hs := SeededImport.sharp k
  change (SeededImport.run [true] xs).built+(SeededImport.run [true] xs).reads =
    (xs.map DigitImportCost.width).sum+5*n at hs
  change charged (run [true] xs bs) = (xs.map DigitImportCost.width).sum+6*n
  unfold charged
  rw [hb,hr,hq,hl]
  omega

end Nullivance.Recognition.FusedReference
