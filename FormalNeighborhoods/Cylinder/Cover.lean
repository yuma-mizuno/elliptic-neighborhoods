module

public import FormalNeighborhoods.Cylinder.Assemble
public import FormalNeighborhoods.Cylinder.Coordinates.Series

/-!
# Cylinder uniformization

The first period is trivialized on the punctured plane. Regular compatible
coordinates induce a covering on every thickening. The second translation lifts
uniquely over the prescribed map on the reduced curve.
-/

public section
noncomputable section
namespace FormalNeighborhoods
open CategoryTheory TauCeti
open scoped Manifold
variable {d : Data} {Y : ℕ ⥤ ComplexAnalyticSpace.{0}}

/-- A smooth formal surface with a marked elliptic boundary admits a locally isomorphic formal-plane
cylinder cover. -/
theorem exists_cylinder_cover (e : ComplexAnalyticSpace.ofManifold 𝓘(ℂ) d.E ≅ Y.obj 0)
    (hY : IsSmoothFormalSurface Y) : ∃ P : Cylinder d Y, P.e = e :=
  CylinderCover.cylinder_of_series e hY CylinderCover.exists_series

end FormalNeighborhoods
