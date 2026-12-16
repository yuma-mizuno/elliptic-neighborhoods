module

public import FormalNeighborhoods.Cylinder.Coordinates.Series
public import FormalNeighborhoods.Analytic.Read

/-! Coordinate extraction on the formal plane over the identity of its reduced axis. -/

public section
noncomputable section

namespace FormalNeighborhoods

open CategoryTheory PowerSeries

/-- A formal-plane automorphism over the identity on the reduced axis admits entire coordinates
with horizontal constant coefficient `id`. -/
theorem exists_coordinates_of_boundary (L : formalPlane ≅ formalPlane)
    (he : ∀ x, (L.hom.app 0).hom.left.base x = x) :
    ∃ Z V, HasCoordinates L.hom Z V ∧ coeff 0 Z = id := by
  open CylinderCover in
  have hBase (m : ℕ) (x : stage formalPlane m) :
      Quotient.axis m ((component L.hom m).base x) = Quotient.axis m x + 0 := by
    let y := (Quotient.axis 0).symm (Quotient.axis m x)
    have hy : point formalPlane y m = x :=
      (Quotient.axis m).injective ((Quotient.axis_natural (homOfLE (Nat.zero_le m)) y).trans
        ((Quotient.axis 0).apply_symm_apply _))
    rw [← hy, point_natural, he, add_zero]
  obtain ⟨Z,V,_,_,hZ,_,hL⟩ := CylinderCover.exists_series L.hom 0 hBase
  refine ⟨Z,V,hL,?_⟩
  funext z
  change coeff 0 Z z = z
  exact (congrFun hZ z).trans (add_zero z)

/-- The order-one component determines the coefficient of the transverse parameter. -/
theorem HasCoordinates.coeff_one_eq_of_app_one {f g : formalPlane ⟶ formalPlane}
    {Z V W T : Series} (hf : HasCoordinates f Z V) (hg : HasCoordinates g W T)
    (he : f.app 1 = g.app 1) : coeff 1 V = coeff 1 T := by
  funext z
  obtain ⟨u,hu,ef⟩ := hf 1
  obtain ⟨v,hv,eg⟩ := hg 1
  have e := ef.symm.trans ((congrArg (fun a ↦ a.hom) he).trans eg)
  have q := Analytic.read_top u v hu hv e Prod.snd (fun _ ↦ analyticAt_snd) z
  have h := ((Analytic.polynomialAt_represents 1 V z).symm.trans
    (q.trans (Analytic.polynomialAt_represents 1 T z))) 1 (by decide)
  simpa only [coeff_evaluateSeries] using h

end FormalNeighborhoods
