import D19
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 9000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut names := #[]
  for (n, info) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    if mods[idx.toNat]!.getRoot == `D19 then
      if info.isAxiom then throwError "Local assumption {n}"
      names := names.push n
  unless names.contains `D19.theorem1 && names.contains `D19.theorem2 &&
      names.contains `D19.theorem3 do
    throwError "Incomplete import"
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for n in s.axioms do
    unless allowed.contains n do
      throwError "Unexpected dependency {n}"
  logInfo m!"D19 declarations checked: {names.size}. Dependencies: {s.axioms}"

#print axioms D19.theorem1
#print axioms D19.theorem2
#print axioms D19.theorem3
#print axioms D19.surfaceSupplement
#print axioms D19.movingSupplement
