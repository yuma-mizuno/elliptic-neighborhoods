module

public import FormalNeighborhoods.Classification.Read

/-! A cylinder projection detects the transverse multiplier of a lift over the identity. -/

public section
noncomputable section

namespace FormalNeighborhoods

open CategoryTheory PowerSeries TauCeti

variable {d : Data} {Y : ℕ ⥤ ComplexAnalyticSpace.{0}}

/-- Two lifts over the identity with equal projections at order one have equal transverse
multipliers. -/
theorem Cylinder.coeff_one_eq (P : Cylinder d Y) {f g : formalPlane ⟶ formalPlane}
    {Z V W T : Series} (hf : HasCoordinates f Z V) (hg : HasCoordinates g W T)
    (hz : coeff 0 Z = id) (hw : coeff 0 W = id)
    (he : f.app 1 ≫ P.p.app 1 = g.app 1 ≫ P.p.app 1) : coeff 1 V = coeff 1 T := by
  apply hf.coeff_one_eq_of_app_one hg
  apply CylinderCover.analytic_lift_unique (P.localIso 1).2 he
  intro x
  apply (Quotient.axis 1).injective
  change ((f.app 1).hom.left.base x).down.val.1 = ((g.app 1).hom.left.base x).down.val.1
  rw [hf.base_apply, hg.base_apply, hz, hw]

end FormalNeighborhoods
