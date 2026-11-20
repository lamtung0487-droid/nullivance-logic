import Nullivance.RecognitionAllocationTrace

namespace Nullivance.Recognition.AcquisitionWorkDelta

/-- Only successful export adds work; empty successful export still costs one.
Internal rev contributes two export units per already stored byte. -/
def surcharge (rev : List UInt8) : Except SourceStatus.Stop ReusedRestore.Verdict → ℕ
  | .ok (.verified xs) => 2*rev.length+xs.length+1
  | _ => 0

theorem loop_work (a : ByteArray) (s : ByteSource.Source) (b i : ℕ)
    (rev : List UInt8) (reads made work : ℕ) :
    (AccumulatorAcquisition.loop a s b i rev reads made work).work =
      work+(RoutedAcquisition.scan a s b i).work+
        surcharge rev (RoutedAcquisition.scan a s b i).result := by
  induction b generalizing i rev reads made work with
  | zero => cases hs : s i <;> cases ht : (FusedAcquisition.endTest a i).1 <;>
      simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,
        AccumulatorAcquisition.export_exact,surcharge] <;> omega
  | succ b ih =>
    cases hs : s i with
    | pending => simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,surcharge]
    | failed c => simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,surcharge]
    | eof => cases ht : (FusedAcquisition.endTest a i).1 <;>
        simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,
          AccumulatorAcquisition.export_exact,surcharge] <;> omega
    | byte x =>
      cases ht : (FusedAcquisition.byteTest a i x).1 with
      | true =>
        cases hr : (RoutedAcquisition.scan a s b (i+1)).result with
        | error e =>
          simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,ih,
            RoutedAcquisition.attach,hr,surcharge]; omega
        | ok out => cases out <;>
            simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,ih,
              RoutedAcquisition.attach,hr,surcharge] <;> omega
      | false =>
        cases hr : (ByteSource.receive s b (i+1)).result with
        | error e =>
          simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,
            TailDrain.loop_exact,TailDrain.drain_exact,RoutedAcquisition.attach,
            hr,TailDrain.status,surcharge]; omega
        | ok out => cases out <;>
            simp [AccumulatorAcquisition.loop,RoutedAcquisition.scan,hs,ht,
              TailDrain.loop_exact,TailDrain.drain_exact,RoutedAcquisition.attach,
              hr,TailDrain.status,surcharge] <;> omega

theorem check_work (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (AccumulatorAcquisition.check b a s).work = (RoutedAcquisition.check b a s).work +
      surcharge [] (RoutedAcquisition.check b a s).result := by
  by_cases h : a.size ≤ b
  · simp [AccumulatorAcquisition.check,RoutedAcquisition.check,h,loop_work]; omega
  · simp [AccumulatorAcquisition.check,RoutedAcquisition.check,h,surcharge]

theorem check_work_le (b : ℕ) (a : ByteArray) (s : ByteSource.Source) :
    (RoutedAcquisition.check b a s).work ≤ (AccumulatorAcquisition.check b a s).work := by
  rw [check_work]; omega

theorem verified_extra (b : ℕ) (a : ByteArray) (s : ByteSource.Source) (xs : List UInt8)
    (h : (AccumulatorAcquisition.check b a s).result = .ok (.verified xs)) :
    (AccumulatorAcquisition.check b a s).work =
      (RoutedAcquisition.check b a s).work + xs.length+1 := by
  rw [AccumulatorAcquisition.check_result] at h
  simp [check_work,h,surcharge,Nat.add_assoc]

theorem no_export_equal (b : ℕ) (a : ByteArray) (s : ByteSource.Source)
    (h : ∀ xs, (AccumulatorAcquisition.check b a s).result ≠ .ok (.verified xs)) :
    (AccumulatorAcquisition.check b a s).work = (RoutedAcquisition.check b a s).work := by
  rw [AccumulatorAcquisition.check_result] at h
  cases hr : (RoutedAcquisition.check b a s).result with
  | error e => simp [check_work,hr,surcharge]
  | ok out => cases out with
    | limited => simp [check_work,hr,surcharge]
    | different => simp [check_work,hr,surcharge]
    | verified xs => exact False.elim (h xs hr)

theorem run_work (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (s : ByteSource.Source) :
    (AccumulatorAcquisition.run b n d ref xs a s).2 =
      (RoutedAcquisition.run b n d ref xs a s).2 +
        surcharge [] (RoutedAcquisition.check b a s).result := by
  cases hr : (RoutedAcquisition.check b a s).result with
  | error e =>
    simp [AccumulatorAcquisition.run,RoutedAcquisition.run,
      AccumulatorAcquisition.check_result,check_work,hr,surcharge]
  | ok out => cases out with
    | limited => simp [AccumulatorAcquisition.run,RoutedAcquisition.run,
        AccumulatorAcquisition.check_result,check_work,hr,surcharge]
    | different => simp [AccumulatorAcquisition.run,RoutedAcquisition.run,
        AccumulatorAcquisition.check_result,check_work,hr,surcharge]
    | verified bytes =>
      simp [AccumulatorAcquisition.run,RoutedAcquisition.run,
        AccumulatorAcquisition.check_result,check_work,hr,surcharge]
      omega

theorem run_work_le (b n d : ℕ) (ref : List Bool) (xs : List ContactDigitRow)
    (a : ByteArray) (s : ByteSource.Source) :
    (RoutedAcquisition.run b n d ref xs a s).2 ≤
      (AccumulatorAcquisition.run b n d ref xs a s).2 := by rw [run_work]; omega

end Nullivance.Recognition.AcquisitionWorkDelta
