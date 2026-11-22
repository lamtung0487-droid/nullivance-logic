import Nullivance.RecognitionJointAppend
open Nullivance.Recognition.JointAppend Nullivance.Recognition.JointMeasurements

/-- One argument per immutable packet; the fold retains no historical payloads.
Exit 2 marks any rejection, otherwise 1 for final clash and 0 for feasibility. -/
def main : List String → IO UInt32
  | width :: paths => do
    let some n := width.toNat? | IO.eprintln "invalid atom count"; return 2
    let mut s := init n
    let mut status : UInt32 := 0
    let mut rejected := false
    for path in paths do
      let p ← IO.FS.readBinFile path
      let (t,a,w) := update s p.data
      match a with
      | .conflict z =>
        IO.println s!"row={s.count} conflict atom={z.atom} channel={z.channel} lower={z.loRow}:{z.loByte}:{z.loValue} upper={z.hiRow}:{z.hiByte}:{z.hiValue} cost={w} file={path}"
        status := 1
      | .feasible b =>
        IO.println s!"row={s.count} feasible {repr b} cost={w} file={path}"
        status := 0
      | other =>
        IO.println s!"rejected {repr other} nextRow={s.count} cost={w} file={path}"
        rejected := true
      s := t
    return if rejected then 2 else status
  | _ => do
    IO.eprintln "usage: lake env lean --run ReadJointStream.lean ATOMS [ROW_FILE ...]"
    return 2
