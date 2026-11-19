import Nullivance.RecognitionReusedRestore

namespace Nullivance.Recognition.FusedAcquisition

abbrev Verdict := ReusedRestore.Verdict

/-- End test charges the indexed probe and its event dispatch. -/
def endTest (a : ByteArray) (i : ℕ) : Bool × ℕ :=
  let p := ByteBuffer.probe a i
  (match p.1 with | .eof => true | _ => false, p.2+1)

/-- Byte test additionally charges equality and its branch when a byte exists. -/
def byteTest (a : ByteArray) (i : ℕ) (x : UInt8) : Bool × ℕ :=
  let p := ByteBuffer.probe a i
  match p.1 with
  | .byte y => (decide (x = y),p.2+3)
  | _ => (false,p.2+1)

theorem same_nil (a : ByteArray) (i : ℕ) :
    (AcquisitionCheck.same a [] i).1 = (endTest a i).1 := by
  cases h : (ByteBuffer.probe a i).1 <;> simp [AcquisitionCheck.same,endTest,h]

theorem same_cons (a : ByteArray) (i : ℕ) (x : UInt8) (xs : List UInt8) :
    (AcquisitionCheck.same a (x::xs) i).1 =
      ((byteTest a i x).1 && (AcquisitionCheck.same a xs (i+1)).1) := by
  cases h : (ByteBuffer.probe a i).1 with
  | byte y => by_cases he : x = y <;> simp [AcquisitionCheck.same,byteTest,h,he]
  | eof => simp [AcquisitionCheck.same,byteTest,h]
  | pending => simp [AcquisitionCheck.same,byteTest,h]
  | failed c => simp [AcquisitionCheck.same,byteTest,h]

theorem test_bounds (a : ByteArray) (i : ℕ) (x : UInt8) :
    (endTest a i).2 ≤ 4 ∧ (byteTest a i x).2 ≤ 6 := by
  have hp := ByteBuffer.probe_bound a i
  cases h : (ByteBuffer.probe a i).1 <;> simp [endTest,byteTest,h] <;> omega

structure Receipt where
  result : Except SourceStatus.Stop Verdict
  reads : ℕ
  made : ℕ
  work : ℕ
  deriving DecidableEq, Repr

/-- Once live becomes false, drain statuses without further buffer probes.
No mismatch outranks a later source stop or budget exhaustion. Source query,
fuel dispatch and event dispatch cost 3 per call; live branch costs 1;
tail-result dispatch costs 1; a constructed payload cons costs 1.
EOF also charges its Boolean-result branch. -/
def scan (a : ByteArray) (source : ByteSource.Source) : ℕ → ℕ → Bool → Receipt
  | 0,i,live =>
    match source i with
    | .pending => ⟨.error (.pending i),1,0,3⟩
    | .failed c => ⟨.error (.failed i c),1,0,3⟩
    | .eof =>
      let t := if live then endTest a i else (false,0)
      ⟨if t.1 then .ok (.verified []) else .ok .different,1,0,5+t.2⟩
    | .byte _ => ⟨.ok .limited,1,0,3⟩
  | b+1,i,live =>
    match source i with
    | .pending => ⟨.error (.pending i),1,0,3⟩
    | .failed c => ⟨.error (.failed i c),1,0,3⟩
    | .eof =>
      let t := if live then endTest a i else (false,0)
      ⟨if t.1 then .ok (.verified []) else .ok .different,1,0,5+t.2⟩
    | .byte x =>
        let t := if live then byteTest a i x else (false,0)
        let r := scan a source b (i+1) t.1
        match r.result with
        | .error e => ⟨.error e,1+r.reads,r.made,5+t.2+r.work⟩
        | .ok .limited => ⟨.ok .limited,1+r.reads,r.made,5+t.2+r.work⟩
        | .ok .different => ⟨.ok .different,1+r.reads,r.made,5+t.2+r.work⟩
        | .ok (.verified xs) =>
          ⟨.ok (.verified (x::xs)),1+r.reads,1+r.made,6+t.2+r.work⟩

/-- Specification only: receive first, then compare with an inherited live bit. -/
def classify (a : ByteArray) (i : ℕ) (live : Bool) :
    Except SourceStatus.Stop ByteSource.Outcome → Except SourceStatus.Stop Verdict
  | .error e => .error e
  | .ok .limited => .ok .limited
  | .ok (.complete bytes) =>
    if live && (AcquisitionCheck.same a bytes i).1 then .ok (.verified bytes)
    else .ok .different

theorem scan_result (a : ByteArray) (source : ByteSource.Source) (budget i : ℕ)
    (live : Bool) :
    (scan a source budget i live).result =
      classify a i live (ByteSource.receive source budget i).result := by
  induction budget generalizing i live with
  | zero =>
    cases hs : source i <;> cases live <;>
      simp [scan,ByteSource.receive,classify,hs,same_nil]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [scan,ByteSource.receive,classify,hs]
    | failed c => simp [scan,ByteSource.receive,classify,hs]
    | eof => cases live <;> simp [scan,ByteSource.receive,classify,hs,same_nil]
    | byte x =>
      cases hr : (ByteSource.receive source b (i+1)).result with
      | error e => cases live <;> simp [scan,ByteSource.receive,hs,ih,hr,classify]
      | ok out => cases out with
        | limited => cases live <;> simp [scan,ByteSource.receive,hs,ih,hr,classify]
        | complete xs =>
          cases live <;>
            cases ht : (byteTest a i x).1 <;>
            cases hc : (AcquisitionCheck.same a xs (i+1)).1 <;>
            simp [scan,ByteSource.receive,hs,ih,hr,classify,same_cons,ht,hc]

theorem scan_reads (a : ByteArray) (source : ByteSource.Source) (budget i : ℕ)
    (live : Bool) :
    (scan a source budget i live).reads = (ByteSource.receive source budget i).reads := by
  induction budget generalizing i live with
  | zero => cases hs : source i <;> simp [scan,ByteSource.receive,hs]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [scan,ByteSource.receive,hs]
    | failed c => simp [scan,ByteSource.receive,hs]
    | eof => simp [scan,ByteSource.receive,hs]
    | byte x =>
      let t := if live then byteTest a i x else (false,0)
      have hl : (scan a source (b+1) i live).reads =
          1+(scan a source b (i+1) t.1).reads := by
        cases hr : (scan a source b (i+1) t.1).result with
        | error e => simp [scan,hs,t,hr]
        | ok out => cases out <;> simp [scan,hs,t,hr]
      have hr : (ByteSource.receive source (b+1) i).reads =
          1+(ByteSource.receive source b (i+1)).reads := by
        cases he : (ByteSource.receive source b (i+1)).result with
        | error e => simp [ByteSource.receive,hs,he]
        | ok out => cases out <;> simp [ByteSource.receive,hs,he]
      rw [hl,hr,ih]

/-- Number of constructed payload nodes, not peak heap or stack usage. -/
def payloadSize : Except SourceStatus.Stop Verdict → ℕ
  | .ok (.verified xs) => xs.length
  | _ => 0

theorem scan_made (a : ByteArray) (source : ByteSource.Source) (budget i : ℕ)
    (live : Bool) :
    (scan a source budget i live).made = payloadSize (scan a source budget i live).result := by
  induction budget generalizing i live with
  | zero => cases hs : source i <;> cases live <;>
      cases he : (endTest a i).1 <;> simp [scan,hs,payloadSize,he]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [scan,hs,payloadSize]
    | failed c => simp [scan,hs,payloadSize]
    | eof => cases live <;> cases he : (endTest a i).1 <;> simp [scan,hs,payloadSize,he]
    | byte x =>
      let t := if live then byteTest a i x else (false,0)
      have ht := ih (i+1) t.1
      cases hr : (scan a source b (i+1) t.1).result with
      | error e => simp [hr,payloadSize] at ht; simpa [scan,hs,t,hr,payloadSize] using ht
      | ok out => cases out <;> simp [hr,payloadSize] at ht <;>
          simp [scan,hs,t,hr,payloadSize,ht,Nat.add_comm]

theorem scan_work_bound (a : ByteArray) (source : ByteSource.Source) (budget i : ℕ)
    (live : Bool) : (scan a source budget i live).work ≤ 12*budget+9 := by
  induction budget generalizing i live with
  | zero =>
    have hp := (test_bounds a i 0).1
    cases hs : source i <;> cases live <;> simp [scan,hs]
    all_goals omega
  | succ b ih =>
    have hp := (test_bounds a i 0).1
    cases hs : source i with
    | pending => simp [scan,hs]
    | failed c => simp [scan,hs]
    | eof =>
      cases live <;> simp [scan,hs]
      all_goals omega
    | byte x =>
      let t := if live then byteTest a i x else (false,0)
      have hb : t.2 ≤ 6 := by
        have hx := (test_bounds a i x).2
        cases live <;> simp [t]
        all_goals omega
      have ht := ih (i+1) t.1
      dsimp only [t] at ht hb
      cases hr : (scan a source b (i+1) t.1).result with
      | error e => simp [scan,hs,t,hr]; omega
      | ok out => cases out <;> simp [scan,hs,t,hr] <;> omega

def receivedSize : Except SourceStatus.Stop ByteSource.Outcome → ℕ
  | .ok (.complete bytes) => bytes.length
  | _ => 0

theorem receive_made (source : ByteSource.Source) (b i : ℕ) :
    (ByteSource.receive source b i).made =
      receivedSize (ByteSource.receive source b i).result := by
  induction b generalizing i with
  | zero => cases hs : source i <;> simp [ByteSource.receive,hs,receivedSize]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [ByteSource.receive,hs,receivedSize]
    | failed c => simp [ByteSource.receive,hs,receivedSize]
    | eof => simp [ByteSource.receive,hs,receivedSize]
    | byte x =>
      have ht := ih (i+1)
      cases hr : (ByteSource.receive source b (i+1)).result with
      | error e => simp [hr,receivedSize] at ht; simp [ByteSource.receive,hs,hr,receivedSize,ht]
      | ok out => cases out <;> simp [hr,receivedSize] at ht <;>
          simp [ByteSource.receive,hs,hr,receivedSize,ht,Nat.add_comm]

/-- For the same query window, fusion never constructs more payload cons cells
than the old receiver; this is not a claim about total runtime allocation. -/
theorem scan_made_le (a : ByteArray) (source : ByteSource.Source) (b i : ℕ)
    (live : Bool) :
    (scan a source b i live).made ≤ (ByteSource.receive source b i).made := by
  rw [scan_made,scan_result,receive_made]
  cases hr : (ByteSource.receive source b i).result with
  | error e => simp [classify,payloadSize,receivedSize]
  | ok out => cases out with
    | limited => simp [classify,payloadSize,receivedSize]
    | complete bytes =>
      cases live <;> cases hc : (AcquisitionCheck.same a bytes i).1 <;>
        simp [classify,payloadSize,receivedSize,hc]

def check (b : ℕ) (a : ByteArray) (source : ByteSource.Source) : Receipt :=
  if a.size ≤ b then
    let r := scan a source b 0 true
    ⟨r.result,r.reads,r.made,4+r.work⟩
  else ⟨.ok .limited,0,0,3⟩

theorem check_result (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).result = (ReusedRestore.check b a source).1 := by
  by_cases ha : a.size ≤ b
  · simp only [check,ha,ite_true,scan_result]
    cases hr : (ByteSource.receive source b 0).result with
    | error e => simp [ReusedRestore.check,ha,hr,classify]
    | ok out => cases out <;> simp [ReusedRestore.check,ha,hr,classify]
  · simp [check,ReusedRestore.check,ha]

theorem checked_payload_iff (b : ℕ) (a : ByteArray) (source : ByteSource.Source)
    (bytes : List UInt8) :
    (check b a source).result = .ok (.verified bytes) ↔
      a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList ∧ bytes = a.data.toList := by
  rw [check_result,ReusedRestore.checked_payload_iff]

theorem check_made (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).made = payloadSize (check b a source).result := by
  by_cases ha : a.size ≤ b
  · simpa [check,ha] using scan_made a source b 0 true
  · simp [check,ha,payloadSize]

theorem check_reads (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).reads =
      if a.size ≤ b then (ByteSource.receive source b 0).reads else 0 := by
  by_cases ha : a.size ≤ b <;> simp [check,ha,scan_reads]

/-- After a mismatch, even the candidate contents cease to affect the drain.
The source and budget still determine its stopping reason, reads and work. -/
theorem drain_independent (a a' : ByteArray) (source : ByteSource.Source) (b i : ℕ) :
    scan a source b i false = scan a' source b i false := by
  induction b generalizing i with
  | zero => cases hs : source i <;> simp [scan,hs]
  | succ b ih => cases hs : source i <;> simp [scan,hs,ih]

theorem check_bounds (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).reads ≤ b+1 ∧ (check b a source).made ≤ b ∧
      (check b a source).work ≤ 12*b+13 := by
  have hw := scan_work_bound a source b 0 true
  have hr := (ByteSource.bounds source b 0).1
  by_cases ha : a.size ≤ b
  · refine ⟨?_,?_,?_⟩
    · simpa [check,ha,scan_reads] using hr
    · rw [check_made]
      cases h : (check b a source).result with
      | error e => simp [payloadSize]
      | ok out => cases out with
        | limited => simp [payloadSize]
        | different => simp [payloadSize]
        | verified bytes =>
          have he := ((checked_payload_iff b a source bytes).mp h).2.2
          simpa [payloadSize,he] using ha
    · simp [check,ha]; omega
  · simp [check,ha]

def run (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    Except SourceStatus.Stop GuardedRestore.Outcome × ℕ :=
  let q := check b a source
  match q.result with
  | .error e => (.error e,q.work+1)
  | .ok .limited => (.ok (.refused .limited),q.work+1)
  | .ok .different => (.ok (.refused .different),q.work+1)
  | .ok (.verified bytes) =>
    let r := ByteWire.restore b n d ref xs bytes
    (.ok (.restored r.1),q.work+1+r.2+1)

theorem run_result (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).1 = (ReusedRestore.run b n d ref xs a source).1 := by
  simp only [run,check_result,ReusedRestore.run]
  cases h : (ReusedRestore.check b a source).1 with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem run_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ 22*b+n*(6*d+14)+30 := by
  have hq := (check_bounds b a source).2.2
  cases h : (check b a source).result with
  | error e => simp [run,h]; nlinarith
  | ok out => cases out with
    | limited => simp [run,h]; nlinarith
    | different => simp [run,h]; nlinarith
    | verified bytes =>
      have hr := ByteWire.restore_bound b n d ref xs bytes
      simp [run,h]; nlinarith

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (st : ChunkedReference.State)
    (h : (run b n d ref xs a source).1 = .ok (.restored (.checked (some st)))) :
    ChunkedReference.feed st suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  rw [run_result] at h
  exact ReusedRestore.resume b n d ref xs suffix a source st h

end Nullivance.Recognition.FusedAcquisition
