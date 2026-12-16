module

import Solution.FormalNeighborhoods
import Solution.MockModularity
import Lean

/-!
# Statement and axiom audit

Read the two specification objects as data. They are never imported into the
proof environment. A declaration counts only under its original full name,
with a definitionally equal type and no unapproved transitive axioms.
-/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let mut total := 0
  let mut proved := 0
  for (spec, roots, size) in
      [(`Challenge.FormalNeighborhoods, [`FormalNeighborhoods], 4),
       (`Challenge.MockModularity, [`DegreeNine, `FormalNeighborhoods], 32)] do
    if env.header.moduleNames.contains spec then
      throwError "The proof library imports {spec}."
    let (data, _) ← readModuleData (← findOLean spec)
    let src ← IO.FS.readFile (spec.toString.replace "." "/" ++ ".lean")
    -- Compare the definitions as well as the theorem statements. Constructors
    -- are checked because their types encode every field of a structure.
    -- The degree-nine exercise also defines general analytic notions. Resolve
    -- their names against the specification alone, never against the answer.
    let goals ← ((src.splitOn "\n").filter (·.startsWith "theorem ")).mapM fun line ↦ do
      let suffix := ((line.splitOn " ")[1]!).toName
      let candidates := roots.map (· ++ suffix)
      let [goal] := candidates.filter fun name ↦ data.constants.any (·.name == name)
        | throwError "Expected exactly one specification of {suffix} in {spec}"
      pure goal
    unless goals.length == size do
      throwError "Expected {size} theorem declarations in {spec}, found {goals.length}."
    let mut defs := 0
    for target in data.constants do
      let name := target.name
      unless roots.any (·.isPrefixOf name) && !name.isInternal do continue
      -- Auxiliary matchers generated inside unsolved theorem statements only
      -- occur when those theorems themselves have been compiled.
      if goals.any (·.isPrefixOf name) then continue
      unless target matches .defnInfo _ | .inductInfo _ | .ctorInfo _ do continue
      let some actual := env.find? name
        | throwError "Missing definition {name}"
      let same ← liftTermElabM do
        if target.levelParams.length != actual.levelParams.length then return false
        let inst (t : Expr) := t.instantiateLevelParams target.levelParams
          (actual.levelParams.map Level.param)
        withTransparency .all do
          unless ← isDefEq (inst target.type) actual.type do return false
          match target, actual with
          | .defnInfo x, .defnInfo y => isDefEq (inst x.value) y.value
          | .inductInfo x, .inductInfo y => return x.ctors == y.ctors
          | .ctorInfo x, .ctorInfo y => return x.induct == y.induct && x.cidx == y.cidx
          | _, _ => return false
      unless same do throwError "Different definition for {name}"
      defs := defs + 1
    logInfo m!"{spec} checked {defs} definitions, inductive types and constructors"
    let mut missing := #[]
    let mut count := 0
    for name in goals do
      let some expected := data.constants.find? (·.name == name)
        | throwError "No compiled specification for {name}"
      total := total + 1
      let some actual := env.find? name
        | missing := missing.push name
          continue
      -- Imported theorem bodies are opaque. The serialized axiom dependencies
      -- distinguish proven constants from declarations made by fiat.
      let same ← liftTermElabM do
        if expected.levelParams.length != actual.levelParams.length then return false
        let type := expected.type.instantiateLevelParams expected.levelParams
          (actual.levelParams.map Level.param)
        withTransparency .all <| isDefEq type actual.type
      unless same do throwError "Different statement for {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {name}"
      logInfo m!"checked {name} {axs}"
      count := count + 1
    proved := proved + count
    logInfo m!"{spec} {count}/{count + missing.size} checked. Missing {missing}"
  unless proved == total do
    throwError "Only {proved} of {total} challenge theorems are present."
  logInfo m!"Verified all {proved} challenge theorems."
