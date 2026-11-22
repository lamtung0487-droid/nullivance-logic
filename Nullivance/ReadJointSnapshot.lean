import Nullivance.RecognitionJointRestore

open Nullivance.Recognition Nullivance.Recognition.JointAppend Nullivance.Recognition.JointSnapshot

private def packets (paths : List String) : IO History :=
  paths.mapM fun path => do return (← IO.FS.readBinFile path).data

private def usage : IO UInt32 := do
  IO.eprintln "save ATOMS NEW_SNAPSHOT [ARCHIVED_ROW ...] | resume ATOMS SNAPSHOT ARCHIVE_COUNT [ARCHIVED_ROW ...] [NEW_ROW ...]"
  return 2

def main : List String → IO UInt32
  | "save" :: width :: path :: inputs => do
    let some n := width.toNat? | return ← usage
    let h ← packets inputs
    let (s,_) := scan (init n) h
    let some t := s | IO.eprintln "invalid archive"; return 3
    let out ← IO.FS.Handle.mk path .writeNew
    let bytes := (save t).toArray
    out.write ⟨bytes⟩
    out.flush
    IO.println s!"saved rows={t.count} bytes={bytes.size}"
    return 0
  | "resume" :: width :: path :: num :: inputs => do
    let some n := width.toNat? | return ← usage
    let some k := num.toNat? | return ← usage
    if inputs.length < k then return ← usage
    let h ← packets (inputs.take k)
    let bytes ← IO.FS.readBinFile path
    let (s,w) := restore n h bytes.data.toList
    let some t := s | IO.eprintln s!"restore rejected cost={w}"; return 3
    IO.println s!"restored rows={t.count} cost={w}"
    let mut state := t
    let mut rejected := false
    for f in inputs.drop k do
      let b ← IO.FS.readBinFile f
      let (next,a,cost) := update state b.data
      match a with
      | .conflict z =>
        IO.println s!"row={state.count} conflict atom={z.atom} channel={z.channel} lower={z.loRow}:{z.loByte}:{z.loValue} upper={z.hiRow}:{z.hiByte}:{z.hiValue} cost={cost} file={f}"
      | .feasible box =>
        IO.println s!"row={state.count} feasible {repr box} cost={cost} file={f}"
      | other =>
        IO.println s!"rejected {repr other} nextRow={state.count} cost={cost} file={f}"
        rejected := true
      state := next
    if rejected then return 2
    match (report state).1 with
    | .conflict _ => return 1
    | _ => return 0
  | _ => usage
