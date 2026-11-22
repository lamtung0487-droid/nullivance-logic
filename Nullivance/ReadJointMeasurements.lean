import Nullivance.RecognitionJointCheck
open Nullivance.Recognition.JointMeasurements
def main : List String → IO UInt32
  | [path] => do
    let bytes ← IO.FS.readBinFile path
    let (verdict,work) := run bytes.data
    match verdict with
    | .conflict z =>
      IO.println s!"conflict atom={z.atom} channel={z.channel} lower={z.loRow}:{z.loByte}:{z.loValue} upper={z.hiRow}:{z.hiByte}:{z.hiValue} cost={work}"
    | .feasible b => IO.println s!"feasible {repr b} cost={work}"
    | a => IO.println s!"{repr a} cost={work}"
    return match verdict with
      | .feasible _ => 0
      | .conflict _ => 1
      | _ => 2
  | _ => do
    IO.eprintln "usage: lake env lean --run ReadJointMeasurements.lean FILE"
    return 2
