import Nullivance.RecognitionRowCheckpoint

namespace Nullivance.Recognition.RowCheckpointCost
open ChunkedReference (State)
open RowCheckpoint

/-- One unit per consumed Boolean token, one for a failed EOF read.
Option dispatch, construction, arithmetic and allocation are not counted. -/
def read : List Bool → Option (List Bool × List Bool) × ℕ
  | [] => (none,1)
  | false::tail => (some ([],tail),1)
  | true::[] => (none,2)
  | true::b::tail =>
    let r := read tail
    (r.1.map (fun (bs,rest) => (b::bs,rest)),2+r.2)

theorem read_erases (wire : List Bool) : (read wire).1 = readList wire := by
  induction wire using read.induct with
  | case1 => rfl
  | case2 tail => rfl
  | case3 => rfl
  | case4 b tail ih =>
    simp only [read,ih,readList]
    cases readList tail <;> rfl

theorem read_bound (wire : List Bool) : (read wire).2 ≤ wire.length+1 := by
  induction wire using read.induct with
  | case1 => decide
  | case2 tail => simp [read]
  | case3 => decide
  | case4 b tail ih => simp only [read,List.length_cons]; omega

/-- Successful parsing consumes exactly the canonical encoded prefix. -/
theorem read_success (wire bs rest : List Bool)
    (h : (read wire).1 = some (bs,rest)) :
    wire = packList bs ++ rest ∧ (read wire).2 + rest.length = wire.length := by
  induction wire using read.induct generalizing bs rest with
  | case1 => simp [read] at h
  | case2 tail =>
    simp only [read,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp [packList,read,Nat.add_comm]
  | case3 => simp [read] at h
  | case4 b tail ih =>
    cases hr : (read tail).1 with
    | none => simp [read,hr] at h
    | some p =>
      rcases p with ⟨xs,ys⟩
      simp only [read,hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      obtain ⟨hw,hc⟩ := ih xs ys hr
      constructor
      · simp [packList,hw]
      · simp only [read,List.length_cons]; omega

/-- Count two flag reads, both list parsers and one final tail-emptiness test.
A missing flag costs one failed EOF read. No re-encoding guard is executed. -/
def parseCounted : List Bool → Option State × ℕ
  | [] => (none,1)
  | [_] => (none,2)
  | eq::valid::payload =>
    let a := read payload
    match a.1 with
    | none => (none,2+a.2)
    | some (seed,tail) =>
      let b := read tail
      match b.1 with
      | none => (none,2+a.2+b.2)
      | some (ref,rest) =>
        (if rest = [] then some ⟨seed,ref,eq,valid⟩ else none,2+a.2+b.2+1)

theorem parse_erases (wire : List Bool) : (parseCounted wire).1 = parse wire := by
  cases wire with
  | nil => rfl
  | cons eq tail => cases tail with
    | nil => rfl
    | cons valid payload =>
      simp only [parseCounted,parse,read_erases]
      cases readList payload with
      | none => rfl
      | some p =>
        rcases p with ⟨seed,tail⟩
        dsimp only
        cases h : readList tail <;> simp [h]

theorem parse_bound (wire : List Bool) : (parseCounted wire).2 ≤ wire.length+1 := by
  cases wire with
  | nil => decide
  | cons eq tail => cases tail with
    | nil => simp [parseCounted]
    | cons valid payload =>
      have ha := read_bound payload
      cases h : (read payload).1 with
      | none => simp [parseCounted,h]; omega
      | some p =>
        rcases p with ⟨seed,tail⟩
        have hc := (read_success payload seed tail h).2
        have hb := read_bound tail
        cases k : (read tail).1 with
        | none => simp [parseCounted,h,k]; omega
        | some p =>
          rcases p with ⟨ref,rest⟩
          have hd := (read_success tail ref rest k).2
          simp only [parseCounted,h,k,List.length_cons]
          omega

/-- Success already enforces canonical representation; there is no need to
construct and compare a second encoding. -/
theorem parse_success (wire : List Bool) (s : State)
    (h : (parseCounted wire).1 = some s) :
    wire = encode s ∧ (parseCounted wire).2 = wire.length+1 := by
  cases wire with
  | nil => simp [parseCounted] at h
  | cons eq tail => cases tail with
    | nil => simp [parseCounted] at h
    | cons valid payload =>
      cases ha : (read payload).1 with
      | none => simp [parseCounted,ha] at h
      | some p =>
        rcases p with ⟨seed,tail⟩
        obtain ⟨hwa,hca⟩ := read_success payload seed tail ha
        cases hb : (read tail).1 with
        | none => simp [parseCounted,ha,hb] at h
        | some p =>
          rcases p with ⟨ref,rest⟩
          obtain ⟨hwb,hcb⟩ := read_success tail ref rest hb
          by_cases hr : rest = []
          · subst rest
            simp only [parseCounted,ha,hb,ite_true,Option.some.injEq] at h
            subst s
            constructor
            · simp [encode,hwa,hwb]
            · simp only [parseCounted,ha,hb,List.length_cons]
              simp only [List.length_nil] at hcb
              omega
          · simp [parseCounted,ha,hb,hr] at h

theorem decode_erases (wire : List Bool) : (parseCounted wire).1 = decode wire := by
  cases h : (parseCounted wire).1 with
  | none => simp [decode,← parse_erases,h]
  | some s =>
    have hw := (parse_success wire s h).1
    exact ((decode_iff wire s).mpr hw).symm

theorem accepted_iff (wire : List Bool) (s : State) :
    (parseCounted wire).1 = some s ↔ wire = encode s := by
  rw [decode_erases,decode_iff]

theorem encoded_cost (s : State) :
    parseCounted (encode s) = (some s,2*(s.seed.length+s.ref.length)+5) := by
  have h : (parseCounted (encode s)).1 = some s := by rw [decode_erases,roundtrip]
  have hc := (parse_success (encode s) s h).2
  apply Prod.ext
  · exact h
  · simpa [encoded_length] using hc

/-- No input-independent constant bounds this parser's charge. -/
theorem unbounded (budget : ℕ) :
    ∃ wire : List Bool, budget < (parseCounted wire).2 := by
  let s : State := ⟨List.replicate budget false,[],true,true⟩
  refine ⟨encode s,?_⟩
  rw [encoded_cost]
  simp only [s,List.length_replicate,List.length_nil,Nat.add_zero]
  omega

/-- A semantic bridge only; full restoration cost is deliberately not claimed. -/
def restoreFast (c : ℕ) (ref : List Bool) (history : List ContactDigitRow)
    (wire : List Bool) : Option State := do
  let s ← (parseCounted wire).1
  if s = ChunkedReference.feed (ChunkedReference.initial c ref) history then some s else none

theorem restoreFast_eq (c : ℕ) (ref : List Bool) (history : List ContactDigitRow)
    (wire : List Bool) : restoreFast c ref history wire = restore c ref history wire := by
  simp only [restoreFast,restore,decode_erases]

end Nullivance.Recognition.RowCheckpointCost
