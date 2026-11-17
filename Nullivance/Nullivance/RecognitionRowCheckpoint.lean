import Nullivance.RecognitionChunkedCost

namespace Nullivance.Recognition.RowCheckpoint
open ChunkedReference (State)

/-- Self-delimiting bit-list encoding: false ends a list, true introduces a bit.
This is an abstract bit stream, not a byte/JSON/file adapter. -/
def packList : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::packList bs

def readList : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false::tail => some ([],tail)
  | true::[] => none
  | true::b::tail => do
    let (bs,rest) ← readList tail
    pure (b::bs,rest)

theorem read_packed (bs tail : List Bool) :
    readList (packList bs ++ tail) = some (bs,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [packList,readList,ih]

/-- Field order: equality latch, validity flag, seed, remaining reference. -/
def encode (s : State) : List Bool :=
  s.equal :: s.valid :: (packList s.seed ++ packList s.ref)

def parse : List Bool → Option State
  | eq::valid::payload => do
    let (seed,tail) ← readList payload
    let (ref,rest) ← readList tail
    if rest = [] then some ⟨seed,ref,eq,valid⟩ else none
  | _ => none

theorem parse_encode (s : State) : parse (encode s) = some s := by
  rcases s with ⟨seed,ref,eq,valid⟩
  simp [encode,parse,read_packed,
    show readList (packList ref) = some (ref,[]) by
      simpa using read_packed ref []]

/-- Re-encoding guard makes exact representation equality explicit.
No source or historical truth is established by decoding. -/
def decode (wire : List Bool) : Option State := do
  let s ← parse wire
  if encode s = wire then some s else none

theorem roundtrip (s : State) : decode (encode s) = some s := by
  simp [decode,parse_encode]

theorem decode_iff (wire : List Bool) (s : State) :
    decode wire = some s ↔ wire = encode s := by
  constructor
  · unfold decode
    cases h : parse wire with
    | none => simp
    | some t =>
      change (if encode t = wire then some t else none) = some s → wire = encode s
      split
      · intro e
        have he : t = s := Option.some.inj e
        subst t
        exact Eq.symm ‹encode s = wire›
      · simp
  · rintro rfl
    exact roundtrip s

theorem encode_injective : Function.Injective encode := by
  intro s t h
  have e := congrArg decode h
  simpa only [roundtrip,Option.some.injEq] using e

theorem encoded_length (s : State) :
    (encode s).length = 2*(s.seed.length+s.ref.length)+4 := by
  have hl (bs : List Bool) : (packList bs).length = 2*bs.length+1 := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [packList,ih]; omega
  simp [encode,hl]
  omega

/-- Replay a retained independent history, then compare every state field.
This intentionally pays for replay; it is not cryptographic authentication. -/
def restore (c : ℕ) (ref : List Bool) (history : List ContactDigitRow)
    (wire : List Bool) : Option State := do
  let s ← decode wire
  if s = ChunkedReference.feed (ChunkedReference.initial c ref) history
    then some s else none

theorem restore_iff (c : ℕ) (ref : List Bool) (history : List ContactDigitRow)
    (wire : List Bool) (s : State) :
    restore c ref history wire = some s ↔
      wire = encode s ∧ s = ChunkedReference.feed (ChunkedReference.initial c ref) history := by
  constructor
  · unfold restore
    cases h : decode wire with
    | none => simp
    | some t =>
      change (if t = ChunkedReference.feed (ChunkedReference.initial c ref) history
        then some t else none) = some s →
        wire = encode s ∧ s = ChunkedReference.feed (ChunkedReference.initial c ref) history
      split
      · intro e
        have he : t = s := Option.some.inj e
        cases he
        exact ⟨(decode_iff wire s).mp h,‹s = _›⟩
      · simp
  · rintro ⟨rfl,hs⟩
    simp [restore,roundtrip,hs]

theorem restore_genuine (c : ℕ) (ref : List Bool) (history : List ContactDigitRow) :
    let s := ChunkedReference.feed (ChunkedReference.initial c ref) history
    restore c ref history (encode s) = some s :=
  (restore_iff _ _ _ _ _).mpr ⟨rfl,rfl⟩

/-- Every accepted checkpoint resumes exactly the original uninterrupted state. -/
theorem resume_state (c : ℕ) (ref : List Bool) (history suffix : List ContactDigitRow)
    (wire : List Bool) (s : State) (h : restore c ref history wire = some s) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial c ref) (history++suffix) := by
  rw [((restore_iff _ _ _ _ _).mp h).2,ChunkedReference.feed_append]

theorem resume_matched_iff (c : ℕ) (ref : List Bool) (history suffix : List ContactDigitRow)
    (wire : List Bool) (s : State) (h : restore c ref history wire = some s) :
    ChunkedReference.finish (ChunkedReference.feed s suffix) = .matched ↔
      history++suffix = encodeContactBlock c ref := by
  rw [resume_state c ref history suffix wire s h,ChunkedReference.matched_iff]

/-- Well-formed saved fields can hide an error if historical checking is omitted. -/
theorem forged_validity :
    let forged := ChunkedReference.initial 0 []
    let history : List ContactDigitRow := [([],[],[])]
    decode (encode forged) = some forged ∧
    ChunkedReference.finish forged = .matched ∧
    ChunkedReference.finish (ChunkedReference.feed forged history) = .invalid ∧
    restore 0 [] history (encode forged) = none := by decide +kernel

end Nullivance.Recognition.RowCheckpoint
