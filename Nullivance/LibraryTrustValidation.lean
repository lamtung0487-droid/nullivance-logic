import Nullivance
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Inspect the compiled library by owning module, not by declaration namespace
-- or a hand-selected list of theorem names. Includes generated theorem names.
run_cmd do
  let env ← getEnv
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut nativeUsers : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless `Nullivance |>.isPrefixOf (env.header.moduleNames[idx.toNat]!) do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      checked := checked + 1
      let deps ← collectAxioms name
      for ax in deps do
        unless standard.contains ax do
          if ax.toString.endsWith "._native.native_decide.ax_1_1" then
            nativeUsers := nativeUsers.push s!"{name} {ax}"
          else
            throwError "Unapproved library dependency: {name} uses {ax}"
    | _ => pure ()
  if checked == 0 then throwError "No compiled library theorems/axioms inspected"
  logInfo m!"library theorems/axiom declarations checked: {checked}"
  for entry in nativeUsers.qsort (· < ·) do logInfo m!"library-native: {entry}"
