module

public import FormalNeighborhoods.Analytic.Defs
public import FormalNeighborhoods.Formal.Chart.Defs

/-!
# Cylinder presentations of marked formal neighborhoods
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open CategoryTheory TauCeti PowerSeries
open scoped Manifold ContDiff

variable {d : Data}

/-- A cylinder presentation of Y. The first generator translates z by 1.
The second acts by G. The last field expresses descent in the analytic category. -/
structure Cylinder (d : Data) (Y : ℕ ⥤ ComplexAnalyticSpace.{0}) where
  e : ComplexAnalyticSpace.ofManifold 𝓘(ℂ) d.E ≅ Y.obj 0
  p : formalPlane ⟶ Y
  a : formalPlane ≅ formalPlane
  b : formalPlane ≅ formalPlane
  G : ChartMap
  first : HasCoordinates a.hom (Series.base + 1) X
  second : HasCoordinates b.hom G.Z (X * G.R)
  regular : Entire G.Z ∧ Entire G.R ∧ PeriodicSeries (G.Z - Series.base) ∧ PeriodicSeries G.R
  leading : coeff 0 G.Z = (fun z ↦ z + d.τ) ∧ ∀ z, coeff 0 G.R z ≠ 0
  commute : a.hom ≫ b.hom = b.hom ≫ a.hom
  boundary : ∀ x : (formalPlane.obj 0).obj.left, (p.app 0).hom.left.base x =
    e.hom.hom.left.base (ULift.up (d.proj x.down.val.1))
  localIso : ∀ m, IsLocalHomeomorph (p.app m).hom.left.base ∧
    ∀ x, IsIso ((p.app m).hom.left.stalkMap x)
  invariant : a.hom ≫ p = p ∧ b.hom ≫ p = p
  descent : ∀ (T : ℕ ⥤ ComplexAnalyticSpace.{0}) (f : formalPlane ⟶ T),
    a.hom ≫ f = f → b.hom ≫ f = f → ∃! g : Y ⟶ T, p ≫ g = f

variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}

/-- Cylinder frame identifying the normal multiplier with the theta factor. -/
def Cylinder.IsMarking (P : Cylinder d Y) (c : ℂ → ℂ) : Prop :=
  Differentiable ℂ c ∧ Function.Periodic c 1 ∧ (∀ z, c z ≠ 0) ∧
    ∀ z, coeff 0 P.G.R z * c (z + d.τ) = d.factor (0,1) z * c z

end FormalNeighborhoods
