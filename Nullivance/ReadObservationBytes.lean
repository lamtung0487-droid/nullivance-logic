import Nullivance.RecognitionByteTable

/-- Thin IO adapter; the proof starts at the octets returned by readBinFile. -/
def main : List String → IO UInt32
  | [path] => do
    let input ← IO.FS.readBinFile path
    let (verdict, cost) := Nullivance.Recognition.ByteTable.run input.data
    IO.println s!"{repr verdict}; logical cost = {cost}"
    return match verdict with
      | .decoded (.checked _) | .decoded .empty => 0
      | _ => 1
  | _ => do
    IO.eprintln "usage: lake env lean --run ReadObservationBytes.lean FILE"
    return 2
