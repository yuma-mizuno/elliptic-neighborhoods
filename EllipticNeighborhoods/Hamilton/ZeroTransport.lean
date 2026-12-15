module

public import EllipticNeighborhoods.Hamilton.StrictTransport
import EllipticNeighborhoods.Hamilton.Constant

/-! The zero-wall specialization of the Gaussian construction. -/

public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter

/-- Zero wall data has zero theta potential in every transverse degree. -/
theorem thetaPotential_zero_walls (d : Data) : thetaPotential (0 : Walls d) = 0 := by
  ext m z
  simp [thetaPotential]

private theorem fieldA_zero (d : Data) (s : ℝ) (u x : ℂ) :
    fieldA d 0 s u x = 0 := by
  ext m
  rw [coeff_fieldA]
  simp

private theorem fieldU_zero (d : Data) (s : ℝ) (u x : ℂ) :
    fieldU d 0 s u x = 0 := by
  ext m
  rw [coeff_fieldU]
  simp

private theorem fieldCoordinate_zero (d : Data) (s : ℝ) (u x : ℂ) :
    fieldCoordinate d 0 s u x = 1 := by
  apply TauCeti.FormalCoordinate.ext
  change X * seriesExp (C (d.τ-u)⁻¹ * fieldA d 0 s u x) = X
  rw [fieldA_zero, mul_zero]
  have h : seriesExp (0 : ℂ⟦X⟧) = 1 := by
    ext m
    rw [seriesExp, coeff_subst_eq_sum_range _ (map_zero constantCoeff), Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  rw [h, mul_one]

private theorem rectangleA_zero (d : Data) (p : RectangleParameter) :
    rectangleA d (completion (0 : Walls d)) p = 0 := by
  ext m z
  rw [coeff_rectangleA, completion_zero, Pi.zero_apply, primedFieldA, fieldA_zero]
  simp

private theorem rectangleU_zero (d : Data) (p : RectangleParameter) :
    rectangleU d (completion (0 : Walls d)) p = 0 := by
  ext m z
  rw [coeff_rectangleU, completion_zero, Pi.zero_apply, primedFieldU, fieldU_zero]
  simp

private theorem horizontalPath_zero (d : Data) (t : ℝ) :
    (gaussianRectangle d (completion_spec (0 : Walls d))).horizontalPath t = HamiltonPath.zero := by
  apply HamiltonPath.ext
  intro s
  change gaussianHorizontal d (completion (0 : Walls d)) (s,t) = 0
  rw [gaussianHorizontal, rectangleA_zero, mul_zero]

private theorem verticalPath_zero (d : Data) (s : ℝ) :
    (gaussianRectangle d (completion_spec (0 : Walls d))).verticalPath s = HamiltonPath.zero := by
  apply HamiltonPath.ext
  intro t
  change gaussianVertical d (completion (0 : Walls d)) (s,t) = 0
  rw [gaussianVertical, rectangleU_zero, mul_zero]

private theorem verticalLimit_eq_of_zero {B : HamiltonPath} (h : B.SmallTail)
    (hB : B = HamiltonPath.zero) (t : ℝ) (F : entireSeries) :
    verticalLimit h t F = F := by
  subst B
  apply Subtype.ext
  ext m z
  have hh := (vertical_limit h t F m).point le_rfl z
  simp only [transport_zero_path] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

/-- When all wall coefficients are zero, the strict transport acts as the identity. -/
theorem strictTransport_zero_walls (d : Data) {b : ℝ} (hb : Irrational b) (F : entireSeries) :
    strictTransport (completion_spec (0 : Walls d)) hb F = F.val := by
  apply evaluateSeries_ext
  intro z
  rw [strictTransport_eval, standardTransport_apply, horizontalPath_zero, transport_zero_path,
    verticalLimit_eq_of_zero _ (verticalPath_zero d b), strictEval, completion_zero, Pi.zero_apply,
    fieldCoordinate_zero, TauCeti.FormalCoordinate.substAlgEquiv_one]
  rfl

end EllipticNeighborhoods
