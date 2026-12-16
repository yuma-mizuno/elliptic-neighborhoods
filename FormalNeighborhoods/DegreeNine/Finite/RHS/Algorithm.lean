module

public import FormalNeighborhoods.DegreeNine.Finite.Polar.Algorithm
public import FormalNeighborhoods.DegreeNine.Finite.Step.Algorithm
public import FormalNeighborhoods.DegreeNine.Cusp.Parameters

/-!
# Finite normalized obstruction for a selected bracket row

The selected pair of theta sections determines two polar lifts. Contracting
the first lift's wall discrepancy with the second lift gives the finite
obstruction, then the leading Gaussian and scalar normalize the row.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- Negate every Laurent coefficient of a finite jet. -/
def negateJet (U : Jet) : Jet := U.map fun (jp,P) ↦ (jp,P.shift 0 (-1) 1)

/-- The selected normalized obstruction row at width 1080. -/
def normalizedRHS (m : ℕ) (W : ℕ → ℤ → Poly) (p : Fin (9*m)) : Poly :=
  let a := 1
  let b := m-1
  let r : ℤ := (p.val/m : ℕ)+1
  let i : ℤ := r % 9
  let j : ℤ := ((p.val : ℤ)-r) % (9*(b : ℤ))
  let U := polar (fun a N ↦ step W a N m) m a i
  let V := polar (fun a N ↦ step W a N m) m b j
  let D := (step W 1 m m U.2) ++ negateJet U.1
  let δ := cuspRowDifference m p.val
  let L := 1080/(18*m*b)
  let γ := cuspRowScaleExponent L m p.val
  (obstructionPoly m D V.1 (cutoff m+γ)).shift (-γ) (-1) δ

end DegreeNine.Finite
