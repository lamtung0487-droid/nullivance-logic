import Nullivance.RecognitionSourceStatus
import Nullivance.RecognitionByteWire

namespace Nullivance.Recognition.ByteSource

inductive Event where
  | byte (value : UInt8)
  | eof
  | pending
  | failed (code : ℕ)
  deriving DecidableEq, Repr

abbrev Source := ℕ → Event

abbrev Stop := SourceStatus.Stop

def stopEvent : Stop → Event
  | .pending _ => .pending
  | .failed _ c => .failed c

inductive Outcome where
  | limited
  | complete (bytes : List UInt8)
  deriving DecidableEq, Repr

structure Receipt where
  result : Except Stop Outcome
  reads : ℕ
  made : ℕ
  deriving DecidableEq, Repr

/-- Fail fast on pending/error, preserving position and error code.
No retries; only an explicit EOF can complete a snapshot. -/
def receive (source : Source) : ℕ → ℕ → Receipt
  | 0,i => match source i with
    | .eof => ⟨.ok (.complete []),1,0⟩
    | .byte _ => ⟨.ok .limited,1,0⟩
    | .pending => ⟨.error (.pending i),1,0⟩
    | .failed c => ⟨.error (.failed i c),1,0⟩
  | b+1,i => match source i with
    | .eof => ⟨.ok (.complete []),1,0⟩
    | .pending => ⟨.error (.pending i),1,0⟩
    | .failed c => ⟨.error (.failed i c),1,0⟩
    | .byte bit =>
      let r := receive source b (i+1)
      match r.result with
      | .error e => ⟨.error e,1+r.reads,r.made⟩
      | .ok .limited => ⟨.ok .limited,1+r.reads,r.made⟩
      | .ok (.complete xs) => ⟨.ok (.complete (bit::xs)),1+r.reads,1+r.made⟩

def Matches (source : Source) : ℕ → List UInt8 → Prop
  | i,[] => source i = .eof
  | i,b::bs => source i = .byte b ∧ Matches source (i+1) bs

theorem complete_iff (source : Source) (budget i : ℕ) (xs : List UInt8) :
    (receive source budget i).result = .ok (.complete xs) ↔
      xs.length ≤ budget ∧ Matches source i xs := by
  induction budget generalizing i xs with
  | zero => cases h : source i <;> cases xs <;> simp [receive,Matches,h]
  | succ b ih =>
    cases h : source i with
    | eof => cases xs <;> simp [receive,Matches,h]
    | pending => cases xs <;> simp [receive,Matches,h]
    | failed c => cases xs <;> simp [receive,Matches,h]
    | byte bit =>
      cases hr : (receive source b (i+1)).result with
      | error e =>
        have hn (ys : List UInt8) : ¬ (ys.length ≤ b ∧ Matches source (i+1) ys) := by
          rw [← ih (i+1) ys,hr]; simp
        cases xs with
        | nil => simp [receive,Matches,h,hr]
        | cons x xs =>
          simp [receive,Matches,h,hr]
          intro hl _ hm
          exact hn xs ⟨hl,hm⟩
      | ok out => cases out with
        | limited =>
          have hn (ys : List UInt8) : ¬ (ys.length ≤ b ∧ Matches source (i+1) ys) := by
            rw [← ih (i+1) ys,hr]; simp
          cases xs with
          | nil => simp [receive,Matches,h,hr]
          | cons x xs =>
            simp [receive,Matches,h,hr]
            intro hl _ hm
            exact hn xs ⟨hl,hm⟩
        | complete ys =>
          have he (zs : List UInt8) : zs = ys ↔ zs.length ≤ b ∧ Matches source (i+1) zs := by
            rw [← ih (i+1) zs,hr]; simp [eq_comm]
          cases xs with
          | nil => simp [receive,Matches,h,hr]
          | cons x xs => simp [receive,Matches,h,hr,← he xs,and_left_comm,eq_comm]

theorem bounds (source : Source) (budget i : ℕ) :
    (receive source budget i).reads ≤ budget+1 ∧ (receive source budget i).made ≤ budget := by
  induction budget generalizing i with
  | zero => cases h : source i <;> simp [receive,h]
  | succ b ih =>
    have ht := ih (i+1)
    cases h : source i with
    | eof => simp [receive,h]
    | pending => simp [receive,h]
    | failed c => simp [receive,h]
    | byte bit =>
      cases hr : (receive source b (i+1)).result with
      | error e => simp [receive,h,hr]; omega
      | ok out => cases out <;> simp [receive,h,hr] <;> omega

/-- Every propagated stop has a real matching observation in the query window;
no output byte-list cons cells have been constructed. -/
theorem stop_origin (source : Source) (budget i : ℕ) (e : Stop)
    (h : (receive source budget i).result = .error e) :
    source e.index = stopEvent e ∧ i ≤ e.index ∧ e.index ≤ i+budget ∧
      (receive source budget i).made = 0 := by
  induction budget generalizing i e with
  | zero =>
    cases hs : source i with
    | eof => simp [receive,hs] at h
    | byte bit => simp [receive,hs] at h
    | pending =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,SourceStatus.Stop.index,stopEvent]
    | failed c =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,SourceStatus.Stop.index,stopEvent]
  | succ b ih =>
    cases hs : source i with
    | eof => simp [receive,hs] at h
    | pending =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,SourceStatus.Stop.index,stopEvent]
    | failed c =>
      simp only [receive,hs,Except.error.injEq] at h
      subst e
      simp [receive,hs,SourceStatus.Stop.index,stopEvent]
    | byte bit =>
      cases hr : (receive source b (i+1)).result with
      | error err =>
        simp only [receive,hs,hr,Except.error.injEq] at h
        subst e
        obtain ⟨ho,hl,hu,hm⟩ := ih (i+1) err hr
        simp only [receive,hs,hr]
        exact ⟨ho,by omega,by omega,hm⟩
      | ok out => cases out <;> simp [receive,hs,hr] at h

/-- An unending byte source is bounded refusal, never a completed snapshot. -/
theorem all_bytes_limited (source : Source)
    (h : ∀ j, ∃ x, source j = .byte x) (budget i : ℕ) :
    receive source budget i = ⟨.ok .limited,budget+1,0⟩ := by
  induction budget generalizing i with
  | zero => obtain ⟨x,hx⟩ := h i; simp [receive,hx]
  | succ b ih =>
    obtain ⟨x,hx⟩ := h i
    simp [receive,hx,ih,Nat.add_comm]

/-- Transport embedding: every bit becomes exactly one ASCII byte. -/
def liftSource (source : SourceStatus.Source) : Source := fun i =>
  match source i with
  | .bit b => .byte (ByteWire.byte b)
  | .eof => .eof
  | .pending => .pending
  | .failed c => .failed c

def embedResult : Except Stop BoundedReceive.Outcome → Except Stop Outcome
  | .error e => .error e
  | .ok .limited => .ok .limited
  | .ok (.complete bs) => .ok (.complete (ByteWire.encode bs))

/-- Same status, indices, read count and cons count; the payload is encoded. -/
theorem receive_lift (source : SourceStatus.Source) (budget i : ℕ) :
    receive (liftSource source) budget i =
      ⟨embedResult (SourceStatus.receive source budget i).result,
        (SourceStatus.receive source budget i).reads,
        (SourceStatus.receive source budget i).made⟩ := by
  induction budget generalizing i with
  | zero => cases h : source i <;>
      simp [receive,liftSource,SourceStatus.receive,h,embedResult,ByteWire.encode]
  | succ b ih =>
    cases h : source i with
    | eof => simp [receive,liftSource,SourceStatus.receive,h,embedResult,ByteWire.encode]
    | pending => simp [receive,liftSource,SourceStatus.receive,h,embedResult]
    | failed c => simp [receive,liftSource,SourceStatus.receive,h,embedResult]
    | bit bit =>
      cases hr : (SourceStatus.receive source b (i+1)).result with
      | error e => simp [receive,liftSource,SourceStatus.receive,h,ih,hr,embedResult]
      | ok out => cases out <;>
          simp [receive,liftSource,SourceStatus.receive,h,ih,hr,embedResult,ByteWire.encode]

/-- Decode only a completed, bounded byte payload. Source stops remain outer errors. -/
def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) : Except Stop ByteWire.Outcome × ℕ :=
  let r := receive source b 0
  match r.result with
  | .error e => (.error e,r.reads+r.made+1)
  | .ok .limited => (.ok .limited,r.reads+r.made+1)
  | .ok (.complete bytes) =>
    let t := ByteWire.restore b n d ref xs bytes
    (.ok t.1,r.reads+r.made+1+t.2)

theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) :
    (restore b n d ref xs source).2 ≤ 12*b+n*(6*d+14)+17 := by
  obtain ⟨hr,hm⟩ := bounds source b 0
  cases h : (receive source b 0).result with
  | error e => simp only [restore,h]; nlinarith
  | ok out => cases out with
    | limited => simp only [restore,h]; nlinarith
    | complete bytes =>
      have ht := ByteWire.restore_bound b n d ref xs bytes
      simp only [restore,h]; nlinarith

theorem stop_bypasses (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (e : Stop) (h : (receive source b 0).result = .error e) :
    restore b n d ref xs source = (.error e,(receive source b 0).reads+1) := by
  have hm := (stop_origin source b 0 e h).2.2.2
  simp [restore,h,hm]

theorem stop_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) (e : Stop) (h : (receive source b 0).result = .error e) :
    (restore b n d ref xs source).2 ≤ b+2 := by
  rw [stop_bypasses b n d ref xs source e h]
  have hr := (bounds source b 0).1
  simp only
  omega

theorem malformed_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : Source) :
    (restore b n d ref xs source).1 = .ok .malformed ↔
      ∃ bytes, bytes.length ≤ b ∧ Matches source 0 bytes ∧
        ¬ ∃ wire, bytes = ByteWire.encode wire := by
  constructor
  · intro h
    cases hr : (receive source b 0).result with
    | error e => simp [restore,hr] at h
    | ok out => cases out with
      | limited => simp [restore,hr] at h
      | complete bytes =>
        simp only [restore,hr,Except.ok.injEq] at h
        have hc := (complete_iff source b 0 bytes).mp hr
        have hm := (ByteWire.malformed_iff b n d ref xs bytes).mp h
        exact ⟨bytes,hc.1,hc.2,hm.2⟩
  · rintro ⟨bytes,hl,hm,hn⟩
    have hr := (complete_iff source b 0 bytes).mpr ⟨hl,hm⟩
    have hd := (ByteWire.malformed_iff b n d ref xs bytes).mpr ⟨hl,hn⟩
    simp [restore,hr,hd]

def wrapResult : Except Stop InputLimits.Outcome → Except Stop ByteWire.Outcome
  | .error e => .error e
  | .ok out => .ok (ByteWire.wrap out)

theorem lift_restore_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : SourceStatus.Source) :
    (restore b n d ref xs (liftSource source)).1 =
      wrapResult (SourceStatus.restore b n d ref xs source).1 := by
  cases hr : (SourceStatus.receive source b 0).result with
  | error e => simp [restore,receive_lift,embedResult,hr,SourceStatus.restore,wrapResult]
  | ok out => cases out with
    | limited => simp [restore,receive_lift,embedResult,hr,SourceStatus.restore,wrapResult,ByteWire.wrap]
    | complete wire =>
      have hl := ((SourceStatus.complete_iff source b 0 wire).mp hr).1
      simp [restore,receive_lift,embedResult,hr,SourceStatus.restore,wrapResult,
        ByteWire.restore_encoded b n d ref xs wire hl]

/-- Completing an encoded source adds the finite-byte gate/decoder charge;
equal outputs do not imply equal restoration costs. -/
theorem lift_complete_cost (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (source : SourceStatus.Source) (wire : List Bool)
    (h : (SourceStatus.receive source b 0).result = .ok (.complete wire)) :
    (restore b n d ref xs (liftSource source)).2 =
      (SourceStatus.restore b n d ref xs source).2 +
        (InputLimits.fits b (ByteWire.encode wire)).2 +
        (ByteWire.decode (ByteWire.encode wire)).2 + 2 := by
  have hl := ((SourceStatus.complete_iff source b 0 wire).mp h).1
  simp [restore,receive_lift,embedResult,h,SourceStatus.restore,
    ByteWire.restore_encoded b n d ref xs wire hl]
  omega

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (source : Source) (s : ChunkedReference.State)
    (h : (restore b n d ref xs source).1 = .ok (.checked (some s))) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  cases hr : (receive source b 0).result with
  | error e => simp [restore,hr] at h
  | ok out => cases out with
    | limited => simp [restore,hr] at h
    | complete bytes =>
      simp only [restore,hr,Except.ok.injEq] at h
      exact ByteWire.resume b n d ref xs suffix bytes s h

end Nullivance.Recognition.ByteSource
