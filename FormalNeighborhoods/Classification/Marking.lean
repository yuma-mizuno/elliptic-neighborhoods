module

public import FormalNeighborhoods.Cylinder.Defs

/-! # Markings on the boundary and its first thickening -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open CategoryTheory PowerSeries TauCeti
open scoped Manifold ContDiff

variable {d : Data}

/-- A first-order parametrization over the identity in the base variable.
In the chart (z + a(z)v, b(z)v) modulo v², the marked normal component
is c(z)b(z). The horizontal coefficient a is unrestricted. -/
def Cylinder.normalJet {Y : ℕ ⥤ ComplexAnalyticSpace.{0}} (P : Cylinder d Y)
    (c : ℂ → ℂ) (j : formalPlane.obj 1 ⟶ Y.obj 1) (r : ℂ → ℂ) : Prop :=
  ∃ a b : ℂ → ℂ, (∀ z, AnalyticAt ℂ a z) ∧ (∀ z, AnalyticAt ℂ b z) ∧ c * b = r ∧
    let f : Plane → Plane := fun p ↦ (p.1 + a p.1 * p.2, b p.1 * p.2)
    ∃ (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f)
      (he : (axisIdeal 1).map
        (holomorphicStructureSheaf.precompTop 𝓘(ℂ, Plane) Plane f hf) ≤ axisIdeal 1),
      j.hom = closedAnalyticSubspace.mapOver hf he ≫ (P.p.app 1).hom

/-- A smooth tower marked on the elliptic curve and on its normal line.
The graph `normal` records the normal component of first-order maps from
the covered curve thickened by v² = 0. The existence of an adapted cylinder
and an invariant log volume is required. Neither is chosen as part of the data. -/
structure MarkedNeighborhood (d : Data) where
  Y : ℕ ⥤ ComplexAnalyticSpace.{0}
  smooth : IsSmoothFormalSurface Y
  e : ComplexAnalyticSpace.ofManifold 𝓘(ℂ) d.E ≅ Y.obj 0
  normal : (formalPlane.obj 1 ⟶ Y.obj 1) → (ℂ → ℂ) → Prop
  adapted : ∃ (P : Cylinder d Y) (c : ℂ → ℂ), P.e = e ∧ P.IsMarking c ∧
    normal = P.normalJet c ∧ ∃ u, P.G.IsVolume u

/-- A tower isomorphism preserves the given map from E and the normal components
of first-order parametrizations. Only stages 0 and 1 are tested. -/
def PreservesMarking (A B : MarkedNeighborhood d) (f : A.Y ≅ B.Y) : Prop :=
  A.e.hom ≫ f.hom.app 0 = B.e.hom ∧
    ∀ j r, A.normal j r ↔ B.normal (j ≫ f.hom.app 1) r

/-- The quotient relation uses ordinary isomorphisms of marked analytic towers. -/
def MarkedIsomorphic (A B : MarkedNeighborhood d) : Prop :=
  ∃ f, PreservesMarking A B f

/-- A standard representative at cut μ has the given ordered second period
and the identity normal frame. -/
def IsStandardModel (A : MarkedNeighborhood d) (h : Walls d) (μ : ℝ) : Prop :=
  ∃ P : Cylinder d A.Y, P.e = A.e ∧ A.normal = P.normalJet 1 ∧ IsWallAction h μ P.G

end FormalNeighborhoods
