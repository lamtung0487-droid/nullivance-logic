import Nullivance.RecognitionByteSource
import Init.Data.ByteArray.Lemmas

namespace Nullivance.Recognition.ByteBuffer

/-- Fixed-buffer exhaustion only, not a claim about an external stream's EOF. -/
def source (a : ByteArray) : ByteSource.Source := fun i =>
  if h : i < a.size then .byte a[i] else .eof

def listSource (xs : List UInt8) : ByteSource.Source := fun i =>
  match xs[i]? with
  | some x => .byte x
  | none => .eof

theorem source_eq_list (a : ByteArray) : source a = listSource a.data.toList := by
  funext i
  by_cases h : i < a.size
  · simp [source,listSource,h,ByteArray.getElem_eq_getElem_data]
  · simp [source,listSource,h]

theorem eof_iff (a : ByteArray) (i : ℕ) : source a i = .eof ↔ a.size ≤ i := by
  simp [source]

/-- Reference receipt from an arbitrary starting position with the given suffix. -/
theorem receive_suffix (xs : List UInt8) (s : ByteSource.Source) (b i : ℕ)
    (h : ∀ k, s (i+k) = listSource xs k) :
    ByteSource.receive s b i =
      if xs.length ≤ b then ⟨.ok (.complete xs),xs.length+1,xs.length⟩
      else ⟨.ok .limited,b+1,0⟩ := by
  induction b generalizing xs i with
  | zero =>
    have hs := h 0
    cases xs <;> simp [listSource] at hs <;> simp [ByteSource.receive,hs]
  | succ b ih =>
    have hs := h 0
    cases xs with
    | nil => simp [listSource] at hs; simp [ByteSource.receive,hs]
    | cons x xs =>
      simp [listSource] at hs
      have ht : ∀ k, s (i+1+k) = listSource xs k := by
        intro k
        simpa [listSource,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (k+1)
      have hr := ih xs (i+1) ht
      by_cases hl : xs.length ≤ b <;>
        simp [ByteSource.receive,hs,hr,hl,Nat.add_comm]

theorem receive_exact (a : ByteArray) (b : ℕ) :
    ByteSource.receive (source a) b 0 =
      if a.size ≤ b then ⟨.ok (.complete a.data.toList),a.size+1,a.size⟩
      else ⟨.ok .limited,b+1,0⟩ := by
  have h := receive_suffix a.data.toList (source a) b 0
    (by intro k; simp [source_eq_list])
  simpa using h

/-- Charge size access, index comparison, and (only in bounds) one byte fetch. -/
def probe (a : ByteArray) (i : ℕ) : ByteSource.Event × ℕ :=
  if h : i < a.size then (.byte a[i],3) else (.eof,2)

theorem probe_erases (a : ByteArray) (i : ℕ) : (probe a i).1 = source a i := by
  simp only [probe,source]; split <;> rfl

theorem probe_bound (a : ByteArray) (i : ℕ) : (probe a i).2 ≤ 3 := by
  unfold probe; split <;> simp

/-- The second component counts adapter operations, excluding the receiver's
list construction and dispatch bookkeeping. No list conversion is executed. -/
def receive (a : ByteArray) : ℕ → ℕ → ByteSource.Receipt × ℕ
  | 0,i =>
    let p := probe a i
    match p.1 with
    | .byte _ => (⟨.ok .limited,1,0⟩,p.2)
    | .eof => (⟨.ok (.complete []),1,0⟩,p.2)
    | .pending => (⟨.error (.pending i),1,0⟩,p.2)
    | .failed c => (⟨.error (.failed i c),1,0⟩,p.2)
  | b+1,i =>
    let p := probe a i
    match p.1 with
    | .eof => (⟨.ok (.complete []),1,0⟩,p.2)
    | .pending => (⟨.error (.pending i),1,0⟩,p.2)
    | .failed c => (⟨.error (.failed i c),1,0⟩,p.2)
    | .byte x =>
      let t := receive a b (i+1)
      let r := t.1
      match r.result with
      | .error e => (⟨.error e,1+r.reads,r.made⟩,p.2+t.2)
      | .ok .limited => (⟨.ok .limited,1+r.reads,r.made⟩,p.2+t.2)
      | .ok (.complete xs) => (⟨.ok (.complete (x::xs)),1+r.reads,1+r.made⟩,p.2+t.2)

theorem receive_erases (a : ByteArray) (b i : ℕ) :
    (receive a b i).1 = ByteSource.receive (source a) b i := by
  induction b generalizing i with
  | zero =>
    simp only [receive,ByteSource.receive,probe_erases]
    cases source a i <;> rfl
  | succ b ih =>
    simp only [receive,ByteSource.receive,probe_erases,ih]
    cases source a i <;> try rfl
    cases (ByteSource.receive (source a) b (i+1)).result with
    | error e => rfl
    | ok out => cases out <;> rfl

theorem access_bound (a : ByteArray) (b i : ℕ) : (receive a b i).2 ≤ 3*(b+1) := by
  induction b generalizing i with
  | zero =>
    have hp := probe_bound a i
    cases h : (probe a i).1 <;> simp [receive,h] <;> omega
  | succ b ih =>
    have hp := probe_bound a i
    have ht := ih (i+1)
    cases h : (probe a i).1 with
    | eof => simp [receive,h]; omega
    | pending => simp [receive,h]; omega
    | failed c => simp [receive,h]; omega
    | byte x =>
      cases hr : (receive a b (i+1)).1.result with
      | error e => simp [receive,h,hr]; omega
      | ok out => cases out <;> simp [receive,h,hr] <;> omega

/-- The final exhaustion probe omits one byte fetch. A specification only. -/
def endCredit : Except SourceStatus.Stop ByteSource.Outcome → ℕ
  | .ok (.complete _) => 1
  | _ => 0

theorem access_accounting (a : ByteArray) (b i : ℕ) :
    (receive a b i).2 + endCredit (receive a b i).1.result =
      3*(receive a b i).1.reads := by
  induction b generalizing i with
  | zero => by_cases h : i < a.size <;> simp [receive,probe,h,endCredit]
  | succ b ih =>
    by_cases h : i < a.size
    · have ht := ih (i+1)
      cases hr : (receive a b (i+1)).1.result with
      | error e =>
        simp only [hr,endCredit] at ht
        simp [receive,probe,h,hr,endCredit]; omega
      | ok out => cases out <;>
          simp only [hr,endCredit] at ht <;>
          simp [receive,probe,h,hr,endCredit] <;> omega
    · simp [receive,probe,h,endCredit]

theorem access_exact (a : ByteArray) (b : ℕ) :
    (receive a b 0).2 = if a.size ≤ b then 3*a.size+2 else 3*(b+1) := by
  have h := access_accounting a b 0
  rw [receive_erases,receive_exact] at h
  by_cases hl : a.size ≤ b <;> simp [hl,endCredit] at h ⊢ <;> omega

def restore (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) : Except SourceStatus.Stop ByteWire.Outcome × ℕ :=
  let t := receive a b 0
  let r := t.1
  match r.result with
  | .error e => (.error e,t.2+r.made+1)
  | .ok .limited => (.ok .limited,t.2+r.made+1)
  | .ok (.complete bytes) =>
    let v := ByteWire.restore b n d ref xs bytes
    (.ok v.1,t.2+r.made+1+v.2)

theorem restore_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) :
    (restore b n d ref xs a).1 = (ByteSource.restore b n d ref xs (source a)).1 := by
  simp only [restore,receive_erases,ByteSource.restore]
  cases (ByteSource.receive (source a) b 0).result with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem finite_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) :
    (restore b n d ref xs a).1 =
      if a.size ≤ b then .ok (ByteWire.restore b n d ref xs a.data.toList).1
      else .ok .limited := by
  rw [restore_result]
  by_cases h : a.size ≤ b <;> simp [ByteSource.restore,receive_exact,h]

theorem restore_exact (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) :
    restore b n d ref xs a =
      if a.size ≤ b then
        (.ok (ByteWire.restore b n d ref xs a.data.toList).1,
          4*a.size+3+(ByteWire.restore b n d ref xs a.data.toList).2)
      else (.ok .limited,3*b+4) := by
  by_cases h : a.size ≤ b <;>
    simp [restore,receive_erases,receive_exact,access_exact,h] <;> omega

theorem restore_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) : (restore b n d ref xs a).2 ≤ 14*b+n*(6*d+14)+19 := by
  have ha := access_bound a b 0
  have hm := (ByteSource.bounds (source a) b 0).2
  rw [← receive_erases] at hm
  cases h : (receive a b 0).1.result with
  | error e => simp only [restore,h]; nlinarith
  | ok out => cases out with
    | limited => simp only [restore,h]; nlinarith
    | complete bytes =>
      have hv := ByteWire.restore_bound b n d ref xs bytes
      simp only [restore,h]; nlinarith

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (s : ChunkedReference.State)
    (h : (restore b n d ref xs a).1 = .ok (.checked (some s))) :
    ChunkedReference.feed s suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  rw [restore_result] at h
  exact ByteSource.resume b n d ref xs suffix (source a) s h

end Nullivance.Recognition.ByteBuffer
