module

public import FormalNeighborhoods.Theta.Cubic.Transport
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The first wall class of an invariant cubic lift -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm
open scoped Matrix

/-- Finite pole invariance yields the transformation of homogeneous numerators in the full chart. -/
theorem IsPoleNumerator.act_eq {d : Data} {h : Walls d} {μ : ℝ} {a : ℕ} {F : Series}
    (hF : IsPoleNumerator h μ a F) : (standardChart h μ).act F = (standardChart h μ).R ^ a * F := by
  ext j : 1
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ j
  have hact := standardChart_act_agree h hs hF.1
  rw [← finiteStandardChart_substitution h ss hF.1, finiteStandardChart_act_eq_mul_poleStep h ss a F hF.1] at hact
  refine (hact j (Nat.lt_succ_self j)).trans ?_
  refine (AgreeBelow.mul ((standardChart_agree h hs).2.symm.pow a) ?_) j (Nat.lt_succ_self j)
  exact jet_eq_jet_iff.mp (hF.2.2 _ _ hs)

/-- First Taylor coefficient of the substituted formal series. -/
theorem ChartMap.act_first (G : ChartMap) (U : Series) (z : ℂ) :
    coeff 1 (G.act U) z =
      deriv (coeff 0 U) (coeff 0 G.Z z) * coeff 1 G.Z z +
      coeff 1 U (coeff 0 G.Z z) * coeff 0 G.R z := by
  have hZ : AgreeBelow 1 G.Z (C (coeff 0 G.Z)) := fun j hj ↦ by
    rw [show j = 0 by omega, coeff_zero_C]
  have hV : AgreeBelow 1 (X * G.R) 0 := fun j hj ↦ by rw [show j = 0 by omega, coeff_zero_X_mul, map_zero]
  have h := Series.coeff_pull_linear_update (F := U) (m := 1) (by decide)
    hZ hV (map_zero _) z
  have hzero : coeff 1 (Series.pull (C (coeff 0 G.Z)) 0 U) = 0 := by
    funext w
    simp [Series.pull, Finset.sum_range_succ, coeff_C]
  have hX : coeff 1 (X * G.R) = coeff 0 G.R := coeff_succ_X_mul 0 _
  simpa only [ChartMap.act, hzero, Pi.zero_apply, sub_zero, coeff_C_of_ne_zero (by decide : (1:ℕ) ≠ 0),
    coeff_zero_C, hX, map_zero] using h

/-- The order-one coefficient is polynomial evaluation differentiated along the first coordinate vector. -/
theorem coeff_one_cubic_aeval {ι : Type*} [Fintype ι] (y : ι → Series) (p : MvPolynomial ι ℂ) :
    coeff 1 (MvPolynomial.aeval y p) =
      ∑ i, coeff 1 (y i) * MvPolynomial.aeval (fun j ↦ coeff 0 (y j)) (MvPolynomial.pderiv i p) := by
  let L : ι → Series := fun i ↦ C (coeff 0 (y i)) + C (coeff 1 (y i)) * X
  have h₀ (i : ι) : coeff 0 (y i) = coeff 0 (L i) := by simp [L]
  have h₁ (i : ι) : coeff 1 (y i) = coeff 1 (L i) := by simp [L, coeff_C]
  have he : coeff 0 (MvPolynomial.aeval y p) = coeff 0 (MvPolynomial.aeval L p) ∧
      coeff 1 (MvPolynomial.aeval y p) = coeff 1 (MvPolynomial.aeval L p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => simp only [map_add, hf.1, hf.2, hg.1, hg.2, and_self]
    | mul_X f i hf =>
      simp only [map_mul, MvPolynomial.aeval_X, coeff_zero_eq_constantCoeff_apply, coeff_one_mul] at *
      simp [hf.1, hf.2, h₀, h₁]
  exact he.2.trans (CubicPresentation.coeff_one_aeval_affine _ _ _)

namespace CubicPresentation

/-- The pointwise frame of the Weierstrass cubic and any normalized transverse field. -/
def boundaryFrame (τ : UpperHalfPlane) (ν : TransverseField τ) :
    Matrix (Fin 3) (Fin 3) CylinderFunctions :=
  fun i ↦ ![cylinderBoundary τ i, derivCylinder (cylinderBoundary τ i), ν.coeffs i]

theorem boundaryFrame_det (τ : UpperHalfPlane) (ν : TransverseField τ) :
    (boundaryFrame τ ν).det = 1 := by
  apply Subtype.ext
  funext z
  let ez : CylinderFunctions →+* ℂ := (Pi.evalRingHom _ z).comp cylinderFunctions.val.toRingHom
  change ez (boundaryFrame τ ν).det = 1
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
  have hm₀ (i : Fin 3) : ez (boundaryFrame τ ν i 0) = coordinates τ i z := rfl
  have hm₁ (i : Fin 3) : ez (boundaryFrame τ ν i 1) = deriv (coordinates τ i) z := rfl
  have hm₂ (i : Fin 3) : ez (boundaryFrame τ ν i 2) = (ν.coeffs i).val z := rfl
  simp only [hm₀, hm₁, hm₂]
  linear_combination h

/-- The transverse field read from the first jet of a lifted cubic equation. -/
def firstField (τ : UpperHalfPlane) (y : Fin 3 → Series) (ey : ∀ i, Entire (y i))
    (py : ∀ i, PeriodicSeries (y i)) (hy : ∀ i, coeff 0 (y i) = coordinates τ i)
    (hF : MvPolynomial.aeval y (equation τ) = X) : TransverseField τ := by
  refine ⟨fun i ↦ ⟨coeff 1 (y i), fun z ↦ (ey i 1 z).differentiableAt, py i 1⟩, ?_⟩
  apply Subtype.ext
  have h := coeff_one_cubic_aeval y (equation τ)
  rw [hF, coeff_one_X] at h
  simp_rw [hy] at h
  change cylinderFunctions.val (∑ i, (⟨coeff 1 (y i), _⟩ : CylinderFunctions) * gradient τ i) =
    (1 : ℂ → ℂ)
  rw [h, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change coeff 1 (y i) * (gradient τ i).val = _
  congr 1
  exact DFunLike.congr_fun (MvPolynomial.comp_aeval (cylinderBoundary τ) cylinderFunctions.val)
    (MvPolynomial.pderiv i (equation τ))

private theorem boundaryFrame_dual (τ : UpperHalfPlane) (ν : TransverseField τ) :
    (fun i ↦ gradient τ i) ᵥ* boundaryFrame τ ν = ![0,0,1] := by
  funext j
  have hB := ν.normalized
  have hcross := coordinates_cross_deriv τ
  have hprod_0 : ∑ i, gradient τ i * cylinderBoundary τ i = 0 := by
    apply Subtype.ext
    funext z
    have he := congrFun (hcross z)
    simp only [Fin.sum_univ_three, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_zero,
      Pi.add_apply, Pi.mul_apply, Pi.zero_apply]
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp only [cross_apply] at h₀ h₁ h₂
    change coordinates τ 1 z * deriv (coordinates τ 2) z - coordinates τ 2 z * deriv (coordinates τ 1) z = _ at h₀
    change coordinates τ 2 z * deriv (coordinates τ 0) z - coordinates τ 0 z * deriv (coordinates τ 2) z = _ at h₁
    change coordinates τ 0 z * deriv (coordinates τ 1) z - coordinates τ 1 z * deriv (coordinates τ 0) z = _ at h₂
    change (gradient τ 0).val z * coordinates τ 0 z + (gradient τ 1).val z * coordinates τ 1 z +
      (gradient τ 2).val z * coordinates τ 2 z = 0
    rw [← h₀, ← h₁, ← h₂]
    ring
  have hprod_1 : ∑ i, gradient τ i * derivCylinder (cylinderBoundary τ i) = 0 := by
    apply Subtype.ext
    funext z
    have he := congrFun (hcross z)
    simp only [Fin.sum_univ_three, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_zero,
      Pi.add_apply, Pi.mul_apply, Pi.zero_apply]
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    simp only [cross_apply] at h₀ h₁ h₂
    change coordinates τ 1 z * deriv (coordinates τ 2) z - coordinates τ 2 z * deriv (coordinates τ 1) z = _ at h₀
    change coordinates τ 2 z * deriv (coordinates τ 0) z - coordinates τ 0 z * deriv (coordinates τ 2) z = _ at h₁
    change coordinates τ 0 z * deriv (coordinates τ 1) z - coordinates τ 1 z * deriv (coordinates τ 0) z = _ at h₂
    change (gradient τ 0).val z * deriv (coordinates τ 0) z + (gradient τ 1).val z * deriv (coordinates τ 1) z +
      (gradient τ 2).val z * deriv (coordinates τ 2) z = 0
    rw [← h₀, ← h₁, ← h₂]
    ring
  fin_cases j
  · exact hprod_0
  · exact hprod_1
  · change (∑ i, gradient τ i * ν.coeffs i) = 1
    simpa only [gradient, mul_comm] using hB

theorem transverse_sub (τ : UpperHalfPlane) (ν ν' : TransverseField τ) :
    ∃ a b : CylinderFunctions, ∀ i, ν.coeffs i - ν'.coeffs i =
      a * derivCylinder (cylinderBoundary τ i) + b * cylinderBoundary τ i := by
  let P := boundaryFrame τ ν
  let u := ν.coeffs - ν'.coeffs
  let v := P⁻¹ *ᵥ u
  have hp : IsUnit P.det := by rw [boundaryFrame_det]; exact isUnit_one
  have hv : P *ᵥ v = u := by
    change P *ᵥ (P⁻¹ *ᵥ u) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hp, Matrix.one_mulVec]
  have he : v 2 = 0 := by
    have h := congrArg (fun w ↦ dotProduct (fun i ↦ gradient τ i) w) hv
    rw [Matrix.dotProduct_mulVec, boundaryFrame_dual] at h
    have hz : dotProduct (fun i ↦ gradient τ i) u = 0 := by
      simp only [u, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      simp_rw [mul_comm (gradient τ _), gradient]
      rw [ν.normalized, ν'.normalized, sub_self]
    rw [hz] at h
    simpa [dotProduct, Fin.sum_univ_three] using h
  refine ⟨v 1, v 0, fun i ↦ ?_⟩
  have h := congrFun hv i
  simp only [P, boundaryFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, he, mul_zero, add_zero, u, Pi.sub_apply] at h
  rw [← h]
  ring

end CubicPresentation
end FormalNeighborhoods
