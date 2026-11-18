import Nullivance.RecognitionInputLimits

namespace Nullivance.Recognition.ByteWire

/-- One ASCII byte per bit; not a packed-bit or Unicode format. -/
def byte (b : Bool) : UInt8 := if b then 49 else 48

def encode (xs : List Bool) : List UInt8 := xs.map byte

/-- Count the equality tests actually selected by the two branches. -/
def digit (x : UInt8) : Option Bool × ℕ :=
  if x = 48 then (some false,1)
  else if x = 49 then (some true,2) else (none,2)

theorem digit_spec (x : UInt8) (b : Bool) :
    (digit x).1 = some b ↔ x = byte b := by
  cases b <;> simp [digit,byte] <;> split_ifs <;> simp_all

theorem digit_bound (x : UInt8) : (digit x).2 ≤ 2 := by
  unfold digit
  split_ifs <;> simp

/-- Charge one list-shape test per call, digit comparisons and result dispatch,
one recursive result dispatch, and one output cons only on success. -/
def decode : List UInt8 → Option (List Bool) × ℕ
  | [] => (some [],1)
  | x::xs =>
    let d := digit x
    match d.1 with
    | none => (none,1+d.2+1)
    | some b =>
      let r := decode xs
      match r.1 with
      | none => (none,1+d.2+1+1+r.2)
      | some bs => (some (b::bs),1+d.2+1+1+r.2+1)

theorem decode_spec (xs : List UInt8) (bs : List Bool) :
    (decode xs).1 = some bs ↔ xs = encode bs := by
  induction xs generalizing bs with
  | nil => cases bs <;> simp [decode,encode]
  | cons x xs ih =>
    cases hd : (digit x).1 with
    | none =>
      have hn (b : Bool) : x ≠ byte b := by
        intro he
        have ht := (digit_spec x b).mpr he
        simp [hd] at ht
      cases bs <;> simp [decode,hd,encode,hn]
    | some b =>
      cases hr : (decode xs).1 with
      | none =>
        have hn (ys : List Bool) : xs ≠ ys.map byte := by
          intro he
          have ht := (ih ys).mpr he
          simp [hr] at ht
        cases bs <;> simp [decode,hd,hr,encode,hn]
      | some ys =>
        have he (zs : List Bool) : ys = zs ↔ xs = encode zs := by
          rw [← ih,hr]; simp
        cases bs with
        | nil => simp [decode,hd,hr,encode]
        | cons c cs =>
          have hb : b = c ↔ x = byte c := by rw [← digit_spec,hd]; simp
          simp [decode,hd,hr,encode,he,hb]

theorem roundtrip (bs : List Bool) : (decode (encode bs)).1 = some bs :=
  (decode_spec _ _).mpr rfl

theorem encode_length (bs : List Bool) : (encode bs).length = bs.length := by
  simp [encode]

theorem decode_bound (xs : List UInt8) : (decode xs).2 ≤ 6*xs.length+1 := by
  induction xs with
  | nil => simp [decode]
  | cons x xs ih =>
    have hd := digit_bound x
    cases h : (digit x).1 with
    | none => simp only [decode,h,List.length_cons]; omega
    | some b =>
      cases hr : (decode xs).1 <;> simp only [decode,h,hr,List.length_cons] <;> omega

inductive Outcome where
  | limited
  | malformed
  | checked (result : Option ChunkedReference.State)
  deriving DecidableEq, Repr

def wrap : InputLimits.Outcome → Outcome
  | .limited => .limited
  | .checked r => .checked r

/-- Input is already materialized and externally declared complete. The length
gate precedes decoding. Neither a source read nor EOF inference occurs here. -/
def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (bytes : List UInt8) : Outcome × ℕ :=
  let g := InputLimits.fits b bytes
  if g.1 then
    let r := decode bytes
    match r.1 with
    | none => (.malformed,g.2+1+r.2+1)
    | some wire =>
      let t := InputLimits.restore b n d ref xs wire
      (wrap t.1,g.2+1+r.2+1+t.2)
  else (.limited,g.2+1)

theorem malformed_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (bytes : List UInt8) :
    (restore b n d ref xs bytes).1 = .malformed ↔
      bytes.length ≤ b ∧ ¬ ∃ wire, bytes = encode wire := by
  by_cases hg : (InputLimits.fits b bytes).1 = true
  · have hl := (InputLimits.fits_spec b bytes).mp hg
    cases hr : (decode bytes).1 with
    | none =>
      have hn : ¬ ∃ wire, bytes = encode wire := by
        rintro ⟨wire,hw⟩
        have h := (decode_spec bytes wire).mpr hw
        simp [hr] at h
      simp [restore,hg,hr,hl,hn]
    | some wire =>
      have he : ∃ wire, bytes = encode wire := ⟨wire,(decode_spec bytes wire).mp hr⟩
      simp only [restore,hg,hr,ite_true]
      cases (InputLimits.restore b n d ref xs wire).1 <;> simp [wrap,he]
  · have hl := mt (InputLimits.fits_spec b bytes).mpr hg
    simp [restore,hg,hl]

theorem restore_encoded (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (wire : List Bool) (h : wire.length ≤ b) :
    restore b n d ref xs (encode wire) =
      (wrap (InputLimits.restore b n d ref xs wire).1,
        (InputLimits.fits b (encode wire)).2+1+(decode (encode wire)).2+1+
          (InputLimits.restore b n d ref xs wire).2) := by
  have hg := (InputLimits.fits_spec b (encode wire)).mpr (by simpa [encode_length] using h)
  simp [restore,hg,roundtrip]

theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (bytes : List UInt8) :
    (restore b n d ref xs bytes).2 ≤ 10*b+n*(6*d+14)+15 := by
  have hg := InputLimits.fits_bound b bytes
  by_cases h : (InputLimits.fits b bytes).1 = true
  · have hl := (InputLimits.fits_spec b bytes).mp h
    have hd := decode_bound bytes
    cases hr : (decode bytes).1 with
    | none => simp only [restore,h,hr,ite_true]; nlinarith
    | some wire =>
      have ht := InputLimits.restore_bound b n d ref xs wire
      simp only [restore,h,hr,ite_true]; nlinarith
  · simp [restore,h]; nlinarith

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (bytes : List UInt8) (s : ChunkedReference.State)
    (h : (restore b n d ref xs bytes).1 = .checked (some s)) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  by_cases hg : (InputLimits.fits b bytes).1 = true
  · cases hr : (decode bytes).1 with
    | none => simp [restore,hg,hr] at h
    | some wire =>
      have ht : (InputLimits.restore b n d ref xs wire).1 = .checked (some s) := by
        simp only [restore,hg,hr,ite_true] at h
        cases he : (InputLimits.restore b n d ref xs wire).1 <;> simp_all [wrap]
      exact InputLimits.resume b n d ref xs suffix wire s ht
  · simp [restore,hg] at h

end Nullivance.Recognition.ByteWire
