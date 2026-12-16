module

public import FormalNeighborhoods.Harmonic.Walls.Step

/-! Compatibility between the exponential of the Poisson bracket on functions
and the action on pole numerators at pole order zero. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries
variable {d : Data}

theorem ad_zero_eq_bracket (H : Series) : WallConstantTerm.ad poleDerivative 0 H = bracket H := by
  have he (F : Series) :
      WallConstantTerm.liftCoeff poleDerivative F = C (fun _ ↦ kappa⁻¹) * dz F := by
    ext j z
    simp only [WallConstantTerm.liftCoeff, coeff_mk, poleDerivative, coeff_C_mul, Pi.mul_apply,
      coeff_dz, div_eq_mul_inv]
    ring
  funext F
  simp only [WallConstantTerm.ad, he, zero_smul, sub_zero, bracket]
  ring

theorem hamiltonFlow_eq_poleFlow (H F : Series) : hamiltonFlow H F = poleFlow 0 H F := by
  ext j z
  change coeff j (hamiltonFlow H F) z = coeff j (flow poleDerivative 0 H F) z
  rw [hamiltonFlow, coeff_mk, WallConstantTerm.coeff_flow, ad_zero_eq_bracket, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Algebra.smul_def, div_eq_mul_inv, mul_comm]

theorem hamiltonStep_eq_standardStep (h : Walls d) (ss : List ℚ) :
    hamiltonStep h ss = standardStep h ss := by
  funext F
  induction ss with
  | nil =>
    ext j z
    simp [hamiltonStep, standardStep, poleStandardStep]
  | cons s ss ih =>
    change rayFlow h s (hamiltonStep h ss F) = poleFlow 0 (wall h s) (standardStep h ss F)
    rw [rayFlow_eq_flow, hamiltonFlow_eq_poleFlow, ih]

end FormalNeighborhoods
