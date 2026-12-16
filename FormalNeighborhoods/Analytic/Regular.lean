module

public import FormalNeighborhoods.Analytic.Cylinder

/-! Regularity is a consequence of the existence of the analytic maps. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}

open Analytic TauCeti.closedAnalyticSubspace

private theorem entire_of_polynomials {F : Series}
    (h : ∀ k, ∀ z, AnalyticAt ℂ (fun w : ℂ ↦ polynomialAt k F (w,1)) z) : Entire F := by
  intro k z
  cases k with
  | zero => simpa [polynomialAt] using h 0 z
  | succ k =>
    have e : coeff (k+1) F = (fun w : ℂ ↦ polynomialAt (k+1) F (w,1)) -
        (fun w : ℂ ↦ polynomialAt k F (w,1)) := by
      funext w
      simp [polynomialAt, Finset.sum_range_succ]
    rw [e]
    exact (h _ _).sub (h _ _)

/-- Coordinate series of a formal-plane morphism are entire, and its transverse series has zero
constant coefficient. -/
theorem HasCoordinates.regular {f : formalPlane ⟶ formalPlane} {Z V : Series}
    (hf : HasCoordinates f Z V) : Entire Z ∧ Entire V ∧ coeff 0 V = 0 := by
  have ha (m : ℕ) (z : ℂ) : AnalyticAt ℂ (fun w ↦ planeMap m Z V (w,1)) z := by
    obtain ⟨e,_,_⟩ := hf m
    have ep : AnalyticAt ℂ (planeMap m Z V) (z,1) :=
      (contMDiffAt_iff_contDiffAt.mp (e (z,1))).analyticAt
    exact ep.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  refine ⟨entire_of_polynomials fun m z ↦ analyticAt_fst.comp (ha m z),
    entire_of_polynomials fun m z ↦ analyticAt_snd.comp (ha m z), ?_⟩
  funext z
  obtain ⟨e,he,_⟩ := hf 0
  have ev := mapsTo_zeroLocus e he ((on_axis 0 (z,0)).mpr rfl)
  exact (polynomialAt_zero 0 V z).symm.trans ((on_axis 0 _).mp ev)

/-- On the reduced axis a coordinate morphism acts by the constant coefficient of its base series.
-/
theorem HasCoordinates.base_apply {f : formalPlane ⟶ formalPlane} {Z V : Series}
    (hf : HasCoordinates f Z V) (m : ℕ) (x : (formalPlane.obj m).obj.left) :
    ((f.app m).hom.left.base x).down.val.1 = coeff 0 Z x.down.val.1 := by
  obtain ⟨e,he,h⟩ := hf m
  erw [h,mapOver_left,AlgebraicGeometry.LocallyRingedSpace.uliftMap_base_apply,map_base_apply]
  change polynomialAt m Z x.down.val = _
  have hx : x.down.val = (x.down.val.1,0) := Prod.ext rfl ((on_axis m _).mp x.down.property)
  exact (congrArg (polynomialAt m Z) hx).trans (polynomialAt_zero m Z _)

end FormalNeighborhoods
