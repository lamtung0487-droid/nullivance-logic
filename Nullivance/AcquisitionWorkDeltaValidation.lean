import Nullivance.RecognitionAcquisitionWorkDelta

open Nullivance.Recognition
open AcquisitionWorkDelta

#print axioms loop_work
#print axioms check_work
#print axioms check_work_le
#print axioms verified_extra
#print axioms no_export_equal
#print axioms run_work
#print axioms run_work_le

example : surcharge [] (.ok (.verified [])) = 1 ∧
    surcharge [] (.ok .different) = 0 ∧ surcharge [8,9] (.ok (.verified [1])) = 6 := by
  decide +kernel

example : (AccumulatorAcquisition.check 0 ByteArray.empty (fun _ => .eof)).work = 12 ∧
    (RoutedAcquisition.check 0 ByteArray.empty (fun _ => .eof)).work = 11 := by decide +kernel

example : let a := ([1,2,3] : List UInt8).toByteArray
    let s := ByteBuffer.listSource [1,2,3]
    (AccumulatorAcquisition.check 3 a s).work = 51 ∧
    (RoutedAcquisition.check 3 a s).work = 47 := by decide +kernel

example : let a := ([1,2,3] : List UInt8).toByteArray
    let s := ByteBuffer.listSource [1,2,9]
    (AccumulatorAcquisition.check 3 a s).work = 40 ∧
    (RoutedAcquisition.check 3 a s).work = 40 := by decide +kernel

example : let a := ([1,2,3] : List UInt8).toByteArray
    let s := ByteBuffer.listSource [1,2]
    (AccumulatorAcquisition.check 3 a s).work = 34 ∧
    (RoutedAcquisition.check 3 a s).work = 34 := by decide +kernel

example : let a := ([1] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 1 else .pending
    (AccumulatorAcquisition.check 1 a s).work = 18 ∧
    (RoutedAcquisition.check 1 a s).work = 18 := by decide +kernel

example : let a := ([1] : List UInt8).toByteArray
    let s : ByteSource.Source := fun i => if i = 0 then .byte 9 else .failed 7
    (AccumulatorAcquisition.check 1 a s).work = 18 ∧
    (RoutedAcquisition.check 1 a s).work = 18 := by decide +kernel

example : let a := ([1] : List UInt8).toByteArray
    (AccumulatorAcquisition.check 0 a (fun _ => .pending)).work = 3 ∧
    (RoutedAcquisition.check 0 a (fun _ => .pending)).work = 3 ∧
    (AccumulatorAcquisition.check 1 a (fun _ => .byte 1)).work = 18 ∧
    (RoutedAcquisition.check 1 a (fun _ => .byte 1)).work = 18 := by decide +kernel

-- Acquisition success adds work even when downstream restoration rejects malformed bytes.
example : let a := ([255] : List UInt8).toByteArray
    let s := ByteBuffer.listSource [255]
    AccumulatorAcquisition.run 1 0 0 [] [] a s = (.ok (.restored .malformed),35) ∧
    RoutedAcquisition.run 1 0 0 [] [] a s = (.ok (.restored .malformed),33) := by decide +kernel

example : let st := ChunkedReference.initial 0 []
    let bytes := ByteWire.encode (RowCheckpoint.encode st)
    let s := ByteBuffer.listSource bytes
    AccumulatorAcquisition.run 6 0 0 [] [] bytes.toByteArray s =
      (.ok (.restored (.checked (some st))),165) ∧
    RoutedAcquisition.run 6 0 0 [] [] bytes.toByteArray s =
      (.ok (.restored (.checked (some st))),158) := by decide +kernel
