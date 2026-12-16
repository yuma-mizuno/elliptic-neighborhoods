module

public import FormalNeighborhoods.DegreeNine.Plane.Lifts
public import FormalNeighborhoods.Theta.Cubic.Transport
public import FormalNeighborhoods.Formal.Volume.Cubic
public import FormalNeighborhoods.Formal.PeriodicEvaluation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The standard wall chart of the cubic neighborhood -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

namespace CubicPresentation

theorem formalCoordinates_volume_leading (τ : UpperHalfPlane) (ν : TransverseField τ) :
    coeff 0 (cubicVolume (formalCoordinates τ ν)) = 1 := by
  funext z
  let e : Series →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp PowerSeries.constantCoeff
  rw [coeff_zero_eq_constantCoeff_apply]
  change e (cubicMatrix (formalCoordinates τ ν)).det = 1
  rw [RingHom.map_det, Matrix.det_fin_three]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have h := congrFun (congrArg Subtype.val ν.normalized) z
  have he := coordinates_cross_deriv τ z
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp only [cross_apply] at h0 h1 h2
  change coordinates τ 1 z * deriv (coordinates τ 2) z -
    coordinates τ 2 z * deriv (coordinates τ 1) z = _ at h0
  change coordinates τ 2 z * deriv (coordinates τ 0) z -
    coordinates τ 0 z * deriv (coordinates τ 2) z = _ at h1
  change coordinates τ 0 z * deriv (coordinates τ 1) z -
    coordinates τ 1 z * deriv (coordinates τ 0) z = _ at h2
  simp only [Fin.sum_univ_three, Subalgebra.coe_add, Subalgebra.coe_mul,
    Subalgebra.coe_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply] at h
  change (ν.coeffs 0).val z * (gradient τ 0).val z +
    (ν.coeffs 1).val z * (gradient τ 1).val z +
    (ν.coeffs 2).val z * (gradient τ 2).val z = 1 at h
  rw [← h0, ← h1, ← h2] at h
  have hm₀ (i : Fin 3) : e (cubicMatrix (formalCoordinates τ ν) i 0) = coordinates τ i z := by
    change constantCoeff (formalCoordinates τ ν i) z = _
    rw [← coeff_zero_eq_constantCoeff_apply, formalCoordinates_boundary]
  have hm₁ (i : Fin 3) : e (cubicMatrix (formalCoordinates τ ν) i 1) = deriv (coordinates τ i) z := by
    change constantCoeff (dz (formalCoordinates τ ν i)) z = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_dz, formalCoordinates_boundary]
  have hm₂ (i : Fin 3) : e (cubicMatrix (formalCoordinates τ ν) i 2) = (ν.coeffs i).val z := by
    change constantCoeff (derivative (formalCoordinates τ ν i)) z = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, formalCoordinates_first]
    simp
  simp only [hm₀, hm₁, hm₂]
  linear_combination h

end CubicPresentation
end FormalNeighborhoods

namespace DegreeNine

open PowerSeries MvPolynomial FormalNeighborhoods Matrix
open scoped Matrix

/-- The projective cubic admits a standard wall model, with the first wall still unnormalized. -/
theorem exists_planeModel_lifts_with_equation (τ : UpperHalfPlane) :
    ∃ (w : Walls) (C : PlaneModel τ τ.im_pos w), C.F = planeEquation τ ∧ Lifts τ w := by
  obtain ⟨ν⟩ := CubicPresentation.exists_transverseField τ
  let T := CubicPresentation.deckTransition τ ν
  let y := CubicPresentation.formalCoordinates τ ν
  have ey := CubicPresentation.formalCoordinates_entire τ ν
  have py := CubicPresentation.formalCoordinates_periodic τ ν
  have hu₀ := CubicPresentation.formalCoordinates_volume_leading τ ν
  have hu : T.chart.IsVolume (cubicVolume y) :=
    T.chart.isVolume_cubic y T.projectiveScale T.chart_regular.1 T.chart_regular.2.1
      ey py T.scale_entire T.chart_coordinates rfl hu₀
  let d := data τ τ.im_pos
  have hc : Differentiable ℂ (1 : ℂ → ℂ) ∧ Function.Periodic (1 : ℂ → ℂ) 1 ∧
      (∀ z, (1 : ℂ → ℂ) z ≠ 0) ∧
      ∀ z, coeff 0 T.chart.R z * (1 : ℂ → ℂ) (z+d.τ) = d.factor (0,1) z * (1 : ℂ → ℂ) z := by
    refine ⟨differentiable_const _, fun _ ↦ rfl, fun _ ↦ one_ne_zero, fun z ↦ ?_⟩
    change coeff 0 T.chart.R z * 1 = TauCeti.thetaFactor 9 τ 0 0 0 1 z * 1
    rw [T.chart_normal_leading]
  have hz : coeff 0 T.chart.Z = fun z ↦ z + d.τ := T.initZ
  obtain ⟨w, B, hB⟩ := ChartMap.normalizes_at_cut T.chart_regular hz hc hu hu₀ slopeCut
  obtain ⟨Y, hY, hEq, hI⟩ :=
    hB.transport_cubic y ey py T.projectiveScale T.chart_coordinates rfl
      (CubicPresentation.equation τ) (CubicPresentation.equation_homogeneous τ)
      (CubicPresentation.formalCoordinates_equation τ ν)
  let M := planeChange τ
  let N := M⁻¹
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (planeChange_det_ne_zero τ)
  let Yf := N.map (algebraMap ℂ Series) *ᵥ Y
  have hyf (i : Fin 3) : Yf i = aeval Y (linearSubst N (MvPolynomial.X i)) := by
    rw [aeval_linearSubst, aeval_X]
  have eYf (i : Fin 3) : Entire (Yf i) := by
    rw [hyf]
    exact Entire.aeval_polynomial Y (fun j ↦ (hY j).1) _
  have pYf (i : Fin 3) : PeriodicSeries (Yf i) := by
    rw [hyf]
    exact PeriodicSeries.aeval_polynomial Y (fun j ↦ (hY j).2.1) _
  have hb (i : Fin 3) (z : ℂ) : coeff 0 (Yf i) z = coordinates τ τ.im_pos z i := by
    let e : Series →+* ℂ := (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z).comp PowerSeries.constantCoeff
    have h : (fun j ↦ e (Y j)) = M *ᵥ coordinates τ τ.im_pos z := by
      rw [planeChange_mulVec_coordinates]
      funext j
      change constantCoeff (Y j) z = _
      rw [← coeff_zero_eq_constantCoeff_apply, (hY j).2.2, CubicPresentation.formalCoordinates_boundary]
    rw [coeff_zero_eq_constantCoeff_apply]
    change e (Yf i) = _
    have he (a : ℂ) : e (algebraMap ℂ Series a) = a := rfl
    simp only [Yf, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, he]
    change (N *ᵥ (fun j ↦ e (Y j))) i = _
    rw [h, mulVec_mulVec, Matrix.nonsing_inv_mul M hM, one_mulVec]
  have hn : aeval Yf (planeEquation τ) = PowerSeries.X := by
    rw [← aeval_linearSubst, planeEquation, ← linearSubst_mul_apply, Matrix.mul_nonsing_inv M hM,
      linearSubst_one, AlgHom.id_apply]
    exact hEq
  have hN (m : ℕ) (p : PlanePolynomial) (hp : p.IsHomogeneous (3*m)) : Numerator τ w m (aeval Yf p) := by
    apply (numerator_iff τ τ.im_pos w m _).2
    apply isPoleNumerator_of_act_eq w slopeCut m _
      (Entire.aeval_polynomial Yf eYf p) (PeriodicSeries.aeval_polynomial Yf pYf p)
    rw [← aeval_linearSubst]
    exact hI m _ (hp.linearSubst N)
  let C : PlaneModel τ τ.im_pos w :=
    ⟨planeEquation τ, planeEquation_cubic τ, planeEquation_smooth τ, planeCoordinates_baseFree τ,
      planeCoordinates_range τ, planeCoordinates_fibers τ, Yf,
      fun i ↦ (regular_iff _).2 ⟨eYf i, pYf i⟩, hb, hn,
      poles_bijective_of_lifted_coordinates τ w Yf hb hn hN⟩
  exact ⟨w, C, rfl, lifts_of_planeModel τ w C⟩

theorem exists_planeModel_lifts (τ : UpperHalfPlane) :
    ∃ w : Walls, Nonempty (PlaneModel τ τ.im_pos w) ∧ Lifts τ w := by
  obtain ⟨w, C, _, hL⟩ := exists_planeModel_lifts_with_equation τ
  exact ⟨w, ⟨C⟩, hL⟩

end DegreeNine
