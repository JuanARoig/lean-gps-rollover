import Lean
import GpsRollover

open Lean

-- Audit every theorem declared in our library, including generated lemmas.
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `GpsRollover
    | throwError "GpsRollover is missing"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  for c in env.header.moduleData[idx.toNat]!.constants do
    if c.isTheorem || c.isAxiom then
      let deps ← collectAxioms c.name
      for ax in deps do
        unless allowed.contains ax do
          throwError "{c.name} depends on forbidden axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No theorems found"
  logInfo m!"Checked the axiom dependencies of {checked} declarations in GpsRollover."

#print axioms GpsRollover.resolve_correct
#print axioms GpsRollover.recoverable_iff
#print axioms GpsRollover.guaranteed_iff
#print axioms GpsRollover.lnav_limit
#print axioms GpsRollover.cnav_limit
