import ClassicalLienard
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for path in ← System.FilePath.walkDir "ClassicalLienard" do
    if path.extension == some "lean" then
      let mod := (".".intercalate (path.withExtension "").components).toName
      unless env.header.moduleNames.contains mod do throwError "Unimported module {mod}"
  let mut declarations := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless `ClassicalLienard |>.isPrefixOf mod do continue
    if info.isAxiom then throwError "Local axiom {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "Unapproved axiom {ax} in {name}"
    declarations := declarations + 1
    if info matches .thmInfo _ then theorems := theorems + 1
  logInfo m!"Checked {declarations} project declarations, including {theorems} theorem declarations. Allowed axioms {allowed}."


run_cmd do
  let env ← getEnv
  if env.header.moduleNames.contains `SparseLienard.R48Valley.GeneralTheorem then
    throwError "The final sparse realization is in the classical import closure"
  logInfo "The frozen sparse final-realization module is absent from the import closure."

#print axioms ClassicalLienard.main_theorem
#print axioms ClassicalLienard.octic_low_degrees
#print axioms ClassicalLienard.remote_count_bound

example : ClassicalLienard.OpenCycles 14 25 := ClassicalLienard.even_degree_family 1
example : ClassicalLienard.OpenCycles 15 29 := ClassicalLienard.odd_degree_family 2
