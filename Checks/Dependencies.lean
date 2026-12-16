-- This standalone script needs the bodies of imported proofs, including private auxiliaries.
import Solution.FormalNeighborhoods
import Solution.MockModularity
import Lean

/-!
# Proof dependencies of the degree-nine application

Report which of the four main results and selected intermediate lemmas occur in the
transitive dependencies of each proof. Follow references in declaration bodies,
including auxiliary proofs, within the two project namespaces. This is a report
on the implementation. It does not impose a choice of proof on either challenge.
-/

open Lean

run_cmd do
  let env := (← getEnv).checked.get
  let results := [``FormalNeighborhoods.classification, ``FormalNeighborhoods.formal_lift_iff,
    ``FormalNeighborhoods.liftable_rigidity, ``FormalNeighborhoods.harmonic_completion,
    ``FormalNeighborhoods.ChartMap.normalizes_at_cut,
    ``FormalNeighborhoods.ThetaPullback.completion_compatible_of_first,
    ``DegreeNine.walls_eq_below]
  for root in [``DegreeNine.unique_next, ``DegreeNine.unique_solution,
      ``DegreeNine.full_diagonal_translate, ``DegreeNine.full_diagonal_invert,
      ``DegreeNine.vector_transformations] do
    let mut seen : NameSet := {}
    let mut todo := [root]
    repeat
      let n :: rest := todo | break
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | throwError "Unknown declaration {n}"
      let some body := info.value? (allowOpaque := true)
        | if n == root then throwError "Cannot inspect proof of {root}"
          continue
      for dep in body.getUsedConstants do
        let name := privateToUserName dep
        if (`DegreeNine).isPrefixOf name || (`FormalNeighborhoods).isPrefixOf name then
          todo := dep :: todo
    logInfo m!"{root} uses {results.filter seen.contains}"
