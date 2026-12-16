module

public import FormalNeighborhoods.Theta.Cubic.Formal
public import Mathlib.LinearAlgebra.CrossProduct

/-! # The transverse gradient of the Weierstrass cubic on the periodic cylinder -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open EllipticPoleBasis Filter
open scoped Matrix Topology

/-- The gradient evaluated in the lifted cylinder's boundary coordinates. -/
def gradient (τ : UpperHalfPlane) (i : Fin 3) : CylinderFunctions :=
  MvPolynomial.aeval (cylinderBoundary τ) (MvPolynomial.pderiv i (equation τ))

theorem gradient_at (τ : UpperHalfPlane) (i : Fin 3) (z : ℂ) :
    (gradient τ i : ℂ → ℂ) z = MvPolynomial.aeval (fun j ↦ coordinates τ j z)
      (MvPolynomial.pderiv i (equation τ)) := by
  let ez : (ℂ → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom ℂ _ z
  change ((ez.comp cylinderFunctions.val).comp (MvPolynomial.aeval (cylinderBoundary τ))) _ = _
  rw [MvPolynomial.comp_aeval]
  rfl

private theorem analytic_coordinates (τ : UpperHalfPlane) (i : Fin 3) (z : ℂ) :
    AnalyticAt ℂ (coordinates τ i) z :=
  (cylinderBoundary τ i).property.1.analyticAt z

private theorem deriv_x (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (X τ) z = 2 * Y τ z := by
  have he : monomial τ 1 0 = X τ := by funext z; simp [monomial]
  rw [← he, deriv_monomial _ _ _ hz]
  norm_num

private theorem deriv_y (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (Y τ) z = 3 * X τ z ^ 2 + cubicA τ := by
  have he : monomial τ 0 1 = Y τ := by funext z; simp [monomial]
  rw [← he, deriv_monomial _ _ _ hz]
  norm_num

private theorem deriv_coordinates₀ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (coordinates τ 0) z = 3 * thetaOne τ z ^ 2 * deriv (thetaOne τ) z := by
  have h : coordinates τ 0 =ᶠ[𝓝 z] fun w ↦ thetaOne τ w ^ 3 := by
    filter_upwards [(thetaOne_analytic τ z).continuousAt.eventually_ne hz] with w hw
    exact coordinates₀ τ hw
  rw [h.deriv_eq]
  exact ((thetaOne_analytic τ z).differentiableAt.hasDerivAt.pow 3).deriv

private theorem deriv_coordinates₁ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (coordinates τ 1) z = 3 * thetaOne τ z ^ 2 * deriv (thetaOne τ) z * X τ z +
      thetaOne τ z ^ 3 * (2 * Y τ z) := by
  have h : coordinates τ 1 =ᶠ[𝓝 z] fun w ↦ thetaOne τ w ^ 3 * X τ w := by
    filter_upwards [(thetaOne_analytic τ z).continuousAt.eventually_ne hz] with w hw
    exact coordinates₁ τ hw
  rw [h.deriv_eq]
  have hx := (X_analytic_off τ hz).differentiableAt.hasDerivAt
  rw [deriv_x τ hz] at hx
  exact (((thetaOne_analytic τ z).differentiableAt.hasDerivAt.pow 3).mul hx).deriv

private theorem deriv_coordinates₂ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (coordinates τ 2) z = 3 * thetaOne τ z ^ 2 * deriv (thetaOne τ) z * Y τ z +
      thetaOne τ z ^ 3 * (3 * X τ z ^ 2 + cubicA τ) := by
  have h : coordinates τ 2 =ᶠ[𝓝 z] fun w ↦ thetaOne τ w ^ 3 * Y τ w := by
    filter_upwards [(thetaOne_analytic τ z).continuousAt.eventually_ne hz] with w hw
    exact coordinates₂ τ hw
  rw [h.deriv_eq]
  have hy := (Y_analytic_off τ hz).differentiableAt.hasDerivAt
  rw [deriv_y τ hz] at hy
  exact (((thetaOne_analytic τ z).differentiableAt.hasDerivAt.pow 3).mul hy).deriv

/-- The period derivative and the radial direction determine the gradient without a scalar factor. -/
theorem coordinates_cross_deriv (τ : UpperHalfPlane) (z : ℂ) :
    (fun i ↦ coordinates τ i z) ⨯₃ (fun i ↦ deriv (coordinates τ i) z) =
      fun i ↦ (gradient τ i : ℂ → ℂ) z := by
  have hf (i : Fin 3) : Differentiable ℂ (coordinates τ i) := (cylinderBoundary τ i).property.1
  have hd (i : Fin 3) : Differentiable ℂ (deriv (coordinates τ i)) :=
    fun z ↦ (analytic_coordinates τ i z).deriv.differentiableAt
  have he (i : Fin 3) : (fun z ↦ ((fun i ↦ coordinates τ i z) ⨯₃
      (fun i ↦ deriv (coordinates τ i) z)) i) = (gradient τ i : ℂ → ℂ) := by
    refine evaluate_eq_off τ ?_ (gradient τ i).property.1 ?_
    · fin_cases i
      · exact ((hf 1).mul (hd 2)).sub ((hf 2).mul (hd 1))
      · exact ((hf 2).mul (hd 0)).sub ((hf 0).mul (hd 2))
      · exact ((hf 0).mul (hd 1)).sub ((hf 1).mul (hd 0))
    · intro w hw
      rw [cross_apply, gradient_at]
      fin_cases i
      · change coordinates τ 1 w * deriv (coordinates τ 2) w -
          coordinates τ 2 w * deriv (coordinates τ 1) w =
          MvPolynomial.aeval (fun j ↦ coordinates τ j w) (MvPolynomial.pderiv 0 (equation τ))
        rw [equation_pderiv_zero, deriv_coordinates₂ τ hw, deriv_coordinates₁ τ hw,
          coordinates₀ τ hw, coordinates₁ τ hw, coordinates₂ τ hw]
        linear_combination -3 * thetaOne τ w ^ 6 * cubic_equation τ hw
      · change coordinates τ 2 w * deriv (coordinates τ 0) w -
          coordinates τ 0 w * deriv (coordinates τ 2) w =
          MvPolynomial.aeval (fun j ↦ coordinates τ j w) (MvPolynomial.pderiv 1 (equation τ))
        rw [equation_pderiv_one, deriv_coordinates₀ τ hw, deriv_coordinates₂ τ hw,
          coordinates₀ τ hw, coordinates₁ τ hw, coordinates₂ τ hw]
        ring
      · change coordinates τ 0 w * deriv (coordinates τ 1) w -
          coordinates τ 1 w * deriv (coordinates τ 0) w =
          MvPolynomial.aeval (fun j ↦ coordinates τ j w) (MvPolynomial.pderiv 2 (equation τ))
        rw [equation_pderiv_two, deriv_coordinates₀ τ hw, deriv_coordinates₁ τ hw,
          coordinates₀ τ hw, coordinates₁ τ hw, coordinates₂ τ hw]
        ring
  exact funext fun i ↦ congrFun (he i) z

/-- A Weierstrass monomial section, viewed as an entire function of period one. -/
def cylinderMonomial (τ : UpperHalfPlane) (n i j : ℕ) (h : 2*i+3*j ≤ n) : CylinderFunctions :=
  ⟨(monomialSection τ n i j h).val, (TauCeti.mem_thetaSections_iff.mp
      (monomialSection τ n i j h).property).1, fun z ↦ by
      simpa using (TauCeti.mem_thetaSections_iff.mp (monomialSection τ n i j h).property).2.1 z⟩

/-- The discriminant expression `4A³ + 27B²` of the short Weierstrass equation. -/
abbrev cubicDiscriminant (τ : UpperHalfPlane) : ℂ := 4*cubicA τ ^ 3+27*cubicB τ ^ 2

/-- The coefficient of the partial derivative in coordinate one in the cubic gradient identity. -/
def gradientBezout₁ (τ : UpperHalfPlane) : CylinderFunctions :=
  (- (cubicDiscriminant τ)⁻¹) • ((4*cubicA τ ^ 2 : ℂ) • cylinderMonomial τ 6 0 0 (by decide) +
    (6*cubicA τ : ℂ) • cylinderMonomial τ 6 2 0 (by decide) - (9*cubicB τ : ℂ) • cylinderMonomial τ 6 1 0 (by decide))

/-- The coefficient of the partial derivative in coordinate two in the cubic gradient identity. -/
def gradientBezout₂ (τ : UpperHalfPlane) : CylinderFunctions :=
  (2 * cubicDiscriminant τ)⁻¹ • ((-18*cubicA τ : ℂ) • cylinderMonomial τ 6 1 1 (by decide) +
    (27*cubicB τ : ℂ) • cylinderMonomial τ 6 0 1 (by decide))

/-- The basic order-one theta function on the cylinder. -/
def thetaCylinder (τ : UpperHalfPlane) : CylinderFunctions := cylinderMonomial τ 1 0 0 (by decide)

theorem thetaCylinder_eq (τ : UpperHalfPlane) : (thetaCylinder τ : ℂ → ℂ) = thetaOne τ := by
  apply evaluate_eq_off τ (thetaCylinder τ).property.1 (fun z ↦ (thetaOne_analytic τ z).differentiableAt)
  intro z hz
  change (monomialSection τ 1 0 0 (by decide)).val z = _
  simp [monomialSection_apply _ _ _ _ _ hz, monomial]

/-- The last two partial derivatives generate a power of the degree-one theta function. -/
theorem gradient_bezout (τ : UpperHalfPlane) :
    gradient τ 1 * gradientBezout₁ τ + gradient τ 2 * gradientBezout₂ τ = thetaCylinder τ ^ 12 := by
  apply Subtype.ext
  apply evaluate_eq_off τ
    (gradient τ 1 * gradientBezout₁ τ + gradient τ 2 * gradientBezout₂ τ).property.1
    ((thetaCylinder τ) ^ 12).property.1
  intro z hz
  change (gradient τ 1 : ℂ → ℂ) z * (gradientBezout₁ τ : ℂ → ℂ) z +
    (gradient τ 2 : ℂ → ℂ) z * (gradientBezout₂ τ : ℂ → ℂ) z = (thetaCylinder τ : ℂ → ℂ) z ^ 12
  rw [gradient_at, gradient_at, equation_pderiv_one, equation_pderiv_two, thetaCylinder_eq]
  simp only [coordinates₀ τ hz, coordinates₁ τ hz, coordinates₂ τ hz, gradientBezout₁, gradientBezout₂,
    Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have hm (i j : ℕ) (h : 2*i+3*j ≤ 6) : (cylinderMonomial τ 6 i j h : ℂ → ℂ) z =
      thetaOne τ z ^ 6 * (X τ z ^ i * Y τ z ^ j) := by
    change (monomialSection τ 6 i j h).val z = _
    rw [monomialSection_apply _ _ _ _ _ hz]
    rfl
  simp only [hm, pow_zero, pow_one, one_mul, mul_one]
  generalize heD : cubicDiscriminant τ = δ
  have hD : δ ≠ 0 := heD ▸ cubic_discriminant τ
  field_simp [hD]
  rw [← heD]
  linear_combination -144 * (2*cubicA τ*X τ z - 3*cubicB τ) * cubic_equation τ hz

/-- A reciprocal of the first gradient component modulo θ¹² determines a transverse field. -/
def transverseField_of_interpolation (τ : UpperHalfPlane) (f g : CylinderFunctions)
    (h : gradient τ 0 * f + thetaCylinder τ ^ 12 * g = 1) : TransverseField τ where
  coeffs := ![f, gradientBezout₁ τ * g, gradientBezout₂ τ * g]
  normalized := by
    rw [Fin.sum_univ_three]
    change f * gradient τ 0 + gradientBezout₁ τ * g * gradient τ 1 +
      gradientBezout₂ τ * g * gradient τ 2 = 1
    linear_combination h + g * gradient_bezout τ

end FormalNeighborhoods.CubicPresentation