import Nullivance.RecognitionArchiveHistory
open Nullivance.Recognition.ArchiveHistory

private def cell : Option UInt8 → String
  | none => "end"
  | some b => toString b.toNat

-- Count the independent reference paths explicitly. Files are materialized before
-- pure comparison; OS errors are not a mismatch or an acceptance verdict.
def main (args : List String) : IO UInt32 := do
  let n :: paths := args | IO.eprintln "usage: ReadArchiveHistory REFERENCE_COUNT [REFERENCE_FILES ...] [CANDIDATE_FILES ...]"; return 2
  let some count := n.toNat? | IO.eprintln "invalid reference count"; return 2
  if count > paths.length then
    IO.eprintln "reference count exceeds supplied paths"
    return 2
  let read := fun (path : String) => do return (← IO.FS.readBinFile path).data
  let a ← (paths.take count).mapM read
  let b ← (paths.drop count).mapM read
  let (answer, cost) := compareRows a b
  match answer with
  | none => IO.println s!"equal cost={cost}"; return 0
  | some (r,.missingRow) => IO.println s!"missing-row row={r} cost={cost}"; return 1
  | some (r,.extraRow) => IO.println s!"extra-row row={r} cost={cost}"; return 1
  | some (r,.byte d) =>
    IO.println s!"byte row={r} offset={d.offset} expected={cell d.expected} actual={cell d.actual} cost={cost}"
    return 1
