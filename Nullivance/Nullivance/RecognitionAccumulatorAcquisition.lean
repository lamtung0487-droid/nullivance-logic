import Nullivance.RecognitionRoutedAcquisition

namespace Nullivance.Recognition.AccumulatorAcquisition

abbrev Receipt := FusedAcquisition.Receipt

/-- Tail-recursive export: charge each list shape (1) and each cons (1).
made counts newly constructed list nodes, INCLUDING temporary prefix nodes. -/
def exportBytes : List UInt8 → List UInt8 → ℕ → ℕ → ℕ → Receipt
  | [],out,reads,made,work => ⟨.ok (.verified out),reads,made,work+1⟩
  | x::rev,out,reads,made,work => exportBytes rev (x::out) reads (made+1) (work+2)

theorem export_exact (rev out : List UInt8) (reads made work : ℕ) :
    exportBytes rev out reads made work =
      ⟨.ok (.verified (rev.reverse++out)),reads,made+rev.length,work+2*rev.length+1⟩ := by
  induction rev generalizing out made work with
  | nil => simp [exportBytes]
  | cons x rev ih => simp [exportBytes,ih,List.reverse_cons,List.append_assoc]; omega

def prependResult (rev : List UInt8) : Except SourceStatus.Stop ReusedRestore.Verdict →
    Except SourceStatus.Stop ReusedRestore.Verdict
  | .ok (.verified bytes) => .ok (.verified (rev.reverse++bytes))
  | .ok .limited => .ok .limited
  | .ok .different => .ok .different
  | .error e => .error e

theorem prefix_attach (rev : List UInt8) (x : UInt8) (t : ℕ) (r : Receipt) :
    prependResult rev (RoutedAcquisition.attach x t r).result = prependResult (x::rev) r.result := by
  cases hr : r.result with
  | error e => simp [prependResult,RoutedAcquisition.attach,hr]
  | ok out => cases out <;>
      simp [prependResult,RoutedAcquisition.attach,hr,List.reverse_cons,List.append_assoc]

theorem prefix_drain (rev : List UInt8) (source : ByteSource.Source) (b i : ℕ) :
    prependResult rev (TailDrain.drain source b i).result = (TailDrain.drain source b i).result := by
  rw [TailDrain.drain_exact]
  cases hr : (ByteSource.receive source b i).result with
  | error e => rfl
  | ok out => cases out <;> rfl

/-- Matching bytes extend the reversed prefix BEFORE the next source query.
Tail calls on the matching path and during export; rejected prefixes are not
exported, but their already constructed nodes stay charged in made. -/
def loop (a : ByteArray) (source : ByteSource.Source) :
    ℕ → ℕ → List UInt8 → ℕ → ℕ → ℕ → Receipt
  | 0,i,rev,reads,made,work => match source i with
    | .pending => ⟨.error (.pending i),reads+1,made,work+3⟩
    | .failed c => ⟨.error (.failed i c),reads+1,made,work+3⟩
    | .byte _ => ⟨.ok .limited,reads+1,made,work+3⟩
    | .eof =>
      let t := FusedAcquisition.endTest a i
      if t.1 then exportBytes rev [] (reads+1) made (work+4+t.2)
      else ⟨.ok .different,reads+1,made,work+4+t.2⟩
  | b+1,i,rev,reads,made,work => match source i with
    | .pending => ⟨.error (.pending i),reads+1,made,work+3⟩
    | .failed c => ⟨.error (.failed i c),reads+1,made,work+3⟩
    | .eof =>
      let t := FusedAcquisition.endTest a i
      if t.1 then exportBytes rev [] (reads+1) made (work+4+t.2)
      else ⟨.ok .different,reads+1,made,work+4+t.2⟩
    | .byte x =>
      let t := FusedAcquisition.byteTest a i x
      if t.1 then loop a source b (i+1) (x::rev) (reads+1) (made+1) (work+5+t.2)
      else
        let r := TailDrain.loop source b (i+1) (reads+1) (work+5+t.2)
        { r with made := made }

theorem loop_result (a : ByteArray) (source : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) :
    (loop a source b i rev reads made work).result =
      prependResult rev (RoutedAcquisition.scan a source b i).result := by
  induction b generalizing i rev reads made work with
  | zero => cases hs : source i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [loop,RoutedAcquisition.scan,hs,ht,export_exact,prependResult]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [loop,RoutedAcquisition.scan,hs,prependResult]
    | failed c => simp [loop,RoutedAcquisition.scan,hs,prependResult]
    | eof => cases ht : (FusedAcquisition.endTest a i).1 <;>
        simp [loop,RoutedAcquisition.scan,hs,ht,export_exact,prependResult]
    | byte x =>
      cases ht : (FusedAcquisition.byteTest a i x).1 with
      | true => simp [loop,RoutedAcquisition.scan,hs,ht,ih,prefix_attach]
      | false =>
        simp only [loop,RoutedAcquisition.scan,hs,ht,Bool.false_eq_true,ite_false,
          prefix_attach,TailDrain.loop_exact]
        simpa only [TailDrain.drain_exact] using (prefix_drain (x::rev) source b (i+1)).symm

theorem loop_reads (a : ByteArray) (source : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) :
    (loop a source b i rev reads made work).reads =
      reads+(ByteSource.receive source b i).reads := by
  induction b generalizing i rev reads made work with
  | zero => cases hs : source i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [loop,ByteSource.receive,hs,ht,export_exact]
  | succ b ih =>
    cases hs : source i with
    | pending => simp [loop,ByteSource.receive,hs]
    | failed c => simp [loop,ByteSource.receive,hs]
    | eof => cases ht : (FusedAcquisition.endTest a i).1 <;>
        simp [loop,ByteSource.receive,hs,ht,export_exact]
    | byte x =>
      cases ht : (FusedAcquisition.byteTest a i x).1 <;>
        cases hr : (ByteSource.receive source b (i+1)).result with
      | error e => simp [loop,ByteSource.receive,hs,ht,hr,ih,TailDrain.loop_exact]; omega
      | ok out => cases out <;>
          simp [loop,ByteSource.receive,hs,ht,hr,ih,TailDrain.loop_exact] <;> omega

/-- Bound new allocations plus any incoming charged count, not just output size. -/
theorem loop_bounds (a : ByteArray) (source : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) :
    (loop a source b i rev reads made work).made ≤ made+rev.length+2*b ∧
      (loop a source b i rev reads made work).work ≤ work+13*b+2*rev.length+9 := by
  induction b generalizing i rev reads made work with
  | zero =>
    have he := (FusedAcquisition.test_bounds a i 0).1
    cases hs : source i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [loop,hs,ht,export_exact] <;> omega
  | succ b ih =>
    have he := (FusedAcquisition.test_bounds a i 0).1
    cases hs : source i with
    | pending => simp [loop,hs]; omega
    | failed c => simp [loop,hs]; omega
    | eof => cases ht : (FusedAcquisition.endTest a i).1 <;>
        simp [loop,hs,ht,export_exact] <;> omega
    | byte x =>
      have hx := (FusedAcquisition.test_bounds a i x).2
      cases ht : (FusedAcquisition.byteTest a i x).1 with
      | false =>
        have hr := (ByteSource.bounds source b (i+1)).1
        simp [loop,hs,ht,TailDrain.loop_exact]; omega
      | true =>
        have hi := ih (i+1) (x::rev) (reads+1) (made+1)
          (work+5+(FusedAcquisition.byteTest a i x).2)
        simp only [List.length_cons] at hi
        simp [loop,hs,ht]; omega

def check (b : ℕ) (a : ByteArray) (source : ByteSource.Source) : Receipt :=
  if a.size ≤ b then
    let r := loop a source b 0 [] 0 0 0
    { r with work := 4+r.work }
  else ⟨.ok .limited,0,0,3⟩

theorem check_result (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).result = (RoutedAcquisition.check b a source).result := by
  by_cases ha : a.size ≤ b
  · simp only [check,RoutedAcquisition.check,ha,ite_true,loop_result]
    cases hr : (RoutedAcquisition.scan a source b 0).result with
    | error e => rfl
    | ok out => cases out <;> simp [prependResult]
  · simp [check,RoutedAcquisition.check,ha]

theorem check_reads (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).reads = (RoutedAcquisition.check b a source).reads := by
  by_cases ha : a.size ≤ b <;>
    simp [check,RoutedAcquisition.check,ha,loop_reads,RoutedAcquisition.scan_reads]

theorem checked_payload_iff (b : ℕ) (a : ByteArray) (source : ByteSource.Source)
    (bytes : List UInt8) :
    (check b a source).result = .ok (.verified bytes) ↔
      a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList ∧ bytes = a.data.toList := by
  rw [check_result,RoutedAcquisition.checked_payload_iff]

theorem check_bounds (b : ℕ) (a : ByteArray) (source : ByteSource.Source) :
    (check b a source).reads ≤ b+1 ∧ (check b a source).made ≤ 2*b ∧
      (check b a source).work ≤ 13*b+13 := by
  have hr := (RoutedAcquisition.check_bounds b a source).1
  rw [← check_reads] at hr
  have hb := loop_bounds a source b 0 [] 0 0 0
  by_cases ha : a.size ≤ b
  · simp only [List.length_nil,Nat.zero_add,Nat.add_zero,Nat.mul_zero] at hb
    exact ⟨hr,by simpa [check,ha] using hb.1,by simpa [check,ha] using (by omega :
      4+(loop a source b 0 [] 0 0 0).work ≤ 13*b+13)⟩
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
    (run b n d ref xs a source).1 = (RoutedAcquisition.run b n d ref xs a source).1 := by
  simp only [run,check_result,RoutedAcquisition.run]
  cases h : (RoutedAcquisition.check b a source).result with
  | error e => rfl
  | ok out => cases out <;> rfl

theorem run_bound (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) :
    (run b n d ref xs a source).2 ≤ 23*b+n*(6*d+14)+30 := by
  have hq := (check_bounds b a source).2.2
  cases h : (check b a source).result with
  | error e => simp [run,h]; nlinarith
  | ok out => cases out with
    | limited => simp [run,h]; nlinarith
    | different => simp [run,h]; nlinarith
    | verified bytes =>
      have hr := ByteWire.restore_bound b n d ref xs bytes
      simp [run,h]; nlinarith

theorem restored_source_iff (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (out : ByteWire.Outcome) :
    (run b n d ref xs a source).1 = .ok (.restored out) ↔
      (a.size ≤ b ∧ ByteSource.Matches source 0 a.data.toList) ∧
        (ByteSource.restore b n d ref xs source).1 = .ok out := by
  rw [run_result,RoutedAcquisition.restored_source_iff]

theorem resume (b n d : ℕ) (ref : List Bool) (xs suffix : List ContactDigitRow)
    (a : ByteArray) (source : ByteSource.Source) (st : ChunkedReference.State)
    (h : (run b n d ref xs a source).1 = .ok (.restored (.checked (some st)))) :
    ChunkedReference.feed st suffix =
      ChunkedReference.feed (ChunkedReference.initial 0 ref) (xs++suffix) := by
  rw [run_result] at h
  exact RoutedAcquisition.resume b n d ref xs suffix a source st h

end Nullivance.Recognition.AccumulatorAcquisition
