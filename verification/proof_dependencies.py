"""Trace the main theorem through the imported project proof bodies."""


def trace_source(names):
    source="module\n"+"".join("import all "+n+"\n" for n in names)+"""
import Lean.Util.FoldConsts
open Lean in
run_cmd do
  let env ← getEnv
  let modules : Std.HashSet String := .ofList [NAMES]
  let root := ``FourColorableTotal.totalEight
  let mut history : Std.HashMap Name Name := ({} : Std.HashMap Name Name).insert root root
  let mut queue := #[root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    if let some ci := env.find? n then
      for d in ci.getUsedConstantsAsSet do
        if let some idx := env.getModuleIdxFor? d then
          if modules.contains (env.header.moduleNames[idx.toNat]!).toString && !history.contains d then
            history := history.insert d n
            queue := queue.push d
  for forbidden in [``PlanarTotal.OddRimGap.safeSite, ``PlanarTotal.CriticalFamily.ofNoEight,
      ``PlanarTotal.PreparedRims.prepare, ``PlanarTotal.Closure.fullDirectionTarget] do
    if history.contains forbidden then throwError "unexpected subdivision-dependent proof path {forbidden}"
  for goal in [``FourColorableTotal.Rotation.simultaneous, ``FourColorableTotal.ProtectedTriangles.rankedFamily,
      ``FourColorableTotal.Support.pentagonSupport, ``FourColorableTotal.Shared.shared,
      ``FourColorableTotal.Pentagons.splitPentagons, ``FourColorableTotal.physicalDensity] do
    unless history.contains goal do throwError "proof body missing {goal}"
    let mut x := goal
    let mut path := [goal]
    while x != root do
      x := history[x]!
      path := x :: path
    logInfo m!"{String.intercalate " -> " (path.map Name.toString)}"
  logInfo m!"Reached {queue.size} project constants from the standard total-graph theorem."
  logInfo "All five manuscript steps occur on the proof path; the four audited subdivision-dependent rules are absent."
"""
    source=source.replace("NAMES",",".join('"'+n+'"' for n in names))
    return source
