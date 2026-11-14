import Nullivance.RecognitionDigitImportCost

namespace Nullivance.Recognition.SeededImport
open DigitImportCost

structure Step where
  answer : Option Bool
  next : List Bool
  built : ℕ
  reads : ℕ

/-- Reuse the seed instead of rebuilding it from a natural clock.
Charge successor constructors and the new doubled-denominator head even on failure.
The fixed half literal, input seed, non-digit allocations and list-tag tests
are outside this constructor metric. -/
def step (seed : List Bool) (x : ContactDigitRow) : Step :=
  let next := allowanceInc seed
  let d := false :: seed
  let p := readContactDigits x
  let expected := (d,selectCoordinateDigits ([true],[false,true]) p.1 seed next.1 d)
  let q := fields x expected
  ⟨if q.1 then some p.1 else none,next.1,1+next.2,p.2+q.2⟩

theorem step_reference (c : ℕ) (x : ContactDigitRow) :
    ((step (c+1).bits x).answer,(step (c+1).bits x).reads) = row c x := rfl

structure Result where
  answer : Option (List Bool)
  visits : ℕ
  built : ℕ
  reads : ℕ
  deriving DecidableEq, Repr

/-- Validate every row until the first malformed row, including after true marks.
No hidden source marks, natural-clock reconstruction, or rational arithmetic. -/
def run (seed : List Bool) : List ContactDigitRow → Result
  | [] => ⟨some [],0,0,0⟩
  | x::xs =>
    let s := step seed x
    match s.answer with
    | none => ⟨none,1,s.built,s.reads⟩
    | some b =>
      let t := run s.next xs
      ⟨t.answer.map (b::·),t.visits+1,s.built+t.built,s.reads+t.reads⟩

theorem reference (c : ℕ) (xs : List ContactDigitRow) :
    ((run (c+1).bits xs).answer,(run (c+1).bits xs).reads) = block c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have ha := congrArg Prod.fst (step_reference c x)
    have hr := congrArg Prod.snd (step_reference c x)
    have hn : (step (c+1).bits x).next = (c+1+1).bits := allowanceInc_bits _
    have ht := ih (c+1)
    have hv := congrArg Prod.fst ht
    have hc := congrArg Prod.snd ht
    dsimp only at ha hr hv hc
    cases h : (row c x).1 <;>
      simp [run,block,ha,hr,hn,h,hv,hc]

theorem work (seed : List Bool) (xs : List ContactDigitRow) :
    (run seed xs).visits ≤ xs.length ∧
    (run seed xs).built = (allowanceDigitRun seed (run seed xs).visits).2.2 := by
  induction xs generalizing seed with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨hv,hb⟩ := ih (step seed x).next
    cases h : (step seed x).answer with
    | none =>
      simp only [run,h]
      simp [allowanceDigitRun,step]
    | some b =>
      simp only [run,h,List.length_cons]
      constructor
      · omega
      · rw [allowanceDigitRun]
        change 1+(allowanceInc seed).2+(run (step seed x).next xs).built =
          1+(allowanceInc seed).2+
            (allowanceDigitRun (step seed x).next (run (step seed x).next xs).visits).2.2
        rw [hb]

/-- Acceptance remains exact canonical block equality, not source authentication. -/
theorem accepts (c : ℕ) (xs : List ContactDigitRow) (bs : List Bool) :
    (run (c+1).bits xs).answer = some bs ↔ xs = encodeContactBlock c bs := by
  have h := congrArg Prod.fst (reference c xs)
  dsimp only at h
  rw [h,(block_spec c xs).1,checkContactBlock_iff]

theorem zero_bound (xs : List ContactDigitRow) :
    (run [true] xs).answer = checkContactBlock 0 xs ∧
    (run [true] xs).built ≤ 3*(run [true] xs).visits ∧
    (run [true] xs).reads ≤ (xs.map width).sum+2*xs.length ∧
    (run [true] xs).built+(run [true] xs).reads ≤
      (xs.map width).sum+5*xs.length := by
  obtain ⟨hv,hb⟩ := work [true] xs
  have eq := reference 0 xs
  have ha := congrArg Prod.fst eq
  have hr := congrArg Prod.snd eq
  change (run [true] xs).answer = (block 0 xs).1 at ha
  change (run [true] xs).reads = (block 0 xs).2 at hr
  have built : (run [true] xs).built ≤ 3*(run [true] xs).visits := by
    rw [hb]; exact allowanceDigitRun_zero_bound _
  have reads : (run [true] xs).reads ≤ (xs.map width).sum+2*xs.length := by
    rw [hr]; exact block_linear _ _
  exact ⟨ha.trans (block_spec 0 xs).1,built,reads,by omega⟩

/-- A nonzero seed has an initial potential term; the zero-start bound must
not be transferred unchanged to arbitrary intervals. -/
theorem seed_bound (seed : List Bool) (xs : List ContactDigitRow) :
    (run seed xs).built ≤ 3*(run seed xs).visits + allowanceOnes seed := by
  rw [(work seed xs).2]
  have h := allowanceDigitRun_balance seed (run seed xs).visits
  omega

theorem canonical_visits (c : ℕ) (bs : List Bool) :
    (run (c+1).bits (encodeContactBlock c bs)).visits = bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    have h := congrArg Prod.fst (step_reference c (expectedContactRow c b))
    dsimp only at h
    rw [row_canonical] at h
    have hn : (step (c+1).bits (expectedContactRow c b)).next = (c+1+1).bits :=
      allowanceInc_bits _
    simp [encodeContactBlock,run,h,hn,ih]

theorem encode_length (c : ℕ) (bs : List Bool) :
    (encodeContactBlock c bs).length = bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [encodeContactBlock,ih]

/-- Simultaneous sharpness of both distinct units at power-of-two boundaries. -/
theorem sharp (k : ℕ) :
    let n := 2^k-1
    let xs := encodeContactBlock 0 (List.replicate n false)
    (run [true] xs).built+(run [true] xs).reads =
      (xs.map width).sum+5*n := by
  dsimp only
  let n := 2^k-1
  let xs := encodeContactBlock 0 (List.replicate n false)
  have hv := canonical_visits 0 (List.replicate n false)
  change (run [true] xs).visits = (List.replicate n false).length at hv
  simp only [List.length_replicate] at hv
  have hb := (work [true] xs).2
  rw [hv] at hb
  have sharpB := allowanceDigitRun_sharp k
  change (allowanceDigitRun [true] n).2.2 = 3*n at sharpB
  have hr := congrArg Prod.snd (reference 0 xs)
  change (run [true] xs).reads = (block 0 xs).2 at hr
  have sharpR := allFalse_sharp 0 n
  change (block 0 xs).2 = (xs.map width).sum+2*n at sharpR
  change (run [true] xs).built+(run [true] xs).reads = (xs.map width).sum+5*n
  omega

end Nullivance.Recognition.SeededImport
