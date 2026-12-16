module

public import FormalNeighborhoods.Harmonic.Projection.FiniteVariation
public import FormalNeighborhoods.Harmonic.Hamilton.Gaussian.Rectangle

/-! Initial-condition variations of the Gaussian Hamiltonians. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter

variable {d : Data}

private abbrev HamiltonParameter := RectangleParameter × ℂ

private def fieldA_line (h ξ : Walls d) (q : ℂ × HamiltonParameter) : ℂ⟦X⟧ :=
  let u := logVerticalParameter d q.2.1.2
  fieldA d (completion (h + q.1 • ξ) u) q.2.1.1 u (exponentialBase q.2.2)

private def fieldU_line (h ξ : Walls d) (q : ℂ × HamiltonParameter) : ℂ⟦X⟧ :=
  let u := logVerticalParameter d q.2.1.2
  fieldU d (completion (h + q.1 • ξ) u) q.2.1.1 u (exponentialBase q.2.2)

private theorem finiteVariation_fieldA_line (h ξ : Walls d) (m : ℕ) :
    FiniteVariation (fun t (p : HamiltonParameter) ↦ coeff m (fieldA_line h ξ (t,p))) := by
  simp only [fieldA_line, coeff_fieldA]
  refine (FiniteVariation.const _).mul (FiniteVariation.sum Finset.univ _ fun j _ ↦ ?_)
  exact ((FiniteVariation.of_line (separated_completion m j) h ξ).comp
    (fun p : HamiltonParameter ↦ logVerticalParameter d p.1.2)).mul (FiniteVariation.const _)

private theorem finiteVariation_fieldU_line (h ξ : Walls d) (m : ℕ) :
    FiniteVariation (fun t (p : HamiltonParameter) ↦ coeff m (fieldU_line h ξ (t,p))) := by
  simp only [fieldU_line, coeff_fieldU]
  refine (FiniteVariation.const _).mul (FiniteVariation.sum Finset.univ _ fun j _ ↦ ?_)
  exact ((FiniteVariation.of_line (separated_completion m j) h ξ).comp
    (fun p : HamiltonParameter ↦ logVerticalParameter d p.1.2)).mul (FiniteVariation.const _)

private def fieldCoordinate_line (h ξ : Walls d) (q : ℂ × HamiltonParameter) : TauCeti.FormalCoordinate ℂ :=
  let u := logVerticalParameter d q.2.1.2
  fieldCoordinate d (completion (h + q.1 • ξ) u) q.2.1.1 u (exponentialBase q.2.2)

private theorem fieldCoordinate_line_coeff_mem (h ξ : Walls d) (m : ℕ) :
    (fun q ↦ coeff m (fieldCoordinate_line h ξ q).toPowerSeries) ∈ FiniteVariation.algebra HamiltonParameter := by
  let L := fun q : ℂ × HamiltonParameter ↦ C (d.τ - logVerticalParameter d q.2.1.2)⁻¹ * fieldA_line h ξ q
  have hL (j : ℕ) : (fun q ↦ coeff j (L q)) ∈ FiniteVariation.algebra HamiltonParameter := by
    change FiniteVariation (fun t (p : HamiltonParameter) ↦ coeff j (L (t,p)))
    simp only [L, coeff_C_mul]
    exact (FiniteVariation.const _).mul (finiteVariation_fieldA_line h ξ j)
  have h0 (q : ℂ × HamiltonParameter) : constantCoeff (L q) = 0 := by
    exact constantCoeff_transverseLog ..
  exact exponentialCoordinate_coeff_mem (FiniteVariation.algebra HamiltonParameter) L hL h0 m

private theorem fieldCoordinate_line_strict (h ξ : Walls d) (q : ℂ × HamiltonParameter) :
    coeff 1 (fieldCoordinate_line h ξ q).toPowerSeries = 1 := by
  exact (coeff_succ_X_mul 0 _).trans ((coeff_zero_eq_constantCoeff_apply _).trans
    (constantCoeff_seriesExp (constantCoeff_transverseLog ..)))

/-- Horizontal Hamiltonian coefficients vary in a finite-dimensional differentiable
space along every affine line of wall data. -/
theorem finiteVariation_gaussianHorizontal (h ξ : Walls d) (m : ℕ) :
    FiniteVariation (fun t (q : RectangleParameter × ℂ) ↦
      coeff m (gaussianHorizontal d (completion (h+t • ξ)) q.1) q.2) := by
  have he := inverseSubstitution_coeff_mem (FiniteVariation.algebra HamiltonParameter)
    (fieldCoordinate_line h ξ) (fieldCoordinate_line_coeff_mem h ξ)
    (fieldCoordinate_line_strict h ξ) (fieldA_line h ξ) (finiteVariation_fieldA_line h ξ) m
  have h' : FiniteVariation (fun t (q : HamiltonParameter) ↦
      coeff m ((fieldCoordinate_line h ξ (t,q)).substAlgEquiv.symm (fieldA_line h ξ (t,q)))) := he
  simp only [gaussianHorizontal, coeff_C_mul, Pi.mul_apply, coeff_rectangleA]
  exact (FiniteVariation.const (fun _ : HamiltonParameter ↦ -kappa)).mul h'

/-- The same finite-dimensional dependence holds for the vertical Hamiltonian. -/
theorem finiteVariation_gaussianVertical (h ξ : Walls d) (m : ℕ) :
    FiniteVariation (fun t (q : RectangleParameter × ℂ) ↦
      coeff m (gaussianVertical d (completion (h+t • ξ)) q.1) q.2) := by
  have he := inverseSubstitution_coeff_mem (FiniteVariation.algebra HamiltonParameter)
    (fieldCoordinate_line h ξ) (fieldCoordinate_line_coeff_mem h ξ)
    (fieldCoordinate_line_strict h ξ) (fieldU_line h ξ) (finiteVariation_fieldU_line h ξ) m
  have h' : FiniteVariation (fun t (q : HamiltonParameter) ↦
      coeff m ((fieldCoordinate_line h ξ (t,q)).substAlgEquiv.symm (fieldU_line h ξ (t,q)))) := he
  simp only [gaussianVertical, coeff_C_mul, Pi.mul_apply, coeff_rectangleU]
  exact (FiniteVariation.const (fun q : HamiltonParameter ↦ Complex.I * kappa * (Real.exp q.1.2 : ℂ))).mul h'

end FormalNeighborhoods
