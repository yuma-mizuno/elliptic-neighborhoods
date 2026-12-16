module

public import FormalNeighborhoods.Polar.Coefficients
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Entire coefficients of polar series

The polar derivation, flow, and deck action preserve analyticity of every transverse coefficient. These closure properties apply in particular to series obtained from wall actions.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem Entire.sub {F G : Series} (hF : Entire F) (hG : Entire G) : Entire (F - G) := by
  intro j z
  rw [map_sub]
  exact (hF j z).sub (hG j z)

theorem Entire.mul {F G : Series} (hF : Entire F) (hG : Entire G) : Entire (F * G) := by
  intro j z
  rw [coeff_mul]
  exact Finset.analyticAt_sum _ fun p _ ↦ (hF p.1 z).mul (hG p.2 z)

theorem Entire.continuous {F : Series} (hF : Entire F) (j : ℕ) : Continuous (coeff j F) :=
  continuous_iff_continuousAt.mpr fun z ↦ (hF j z).continuousAt

theorem Entire.lift_poleDerivative {F : Series} (hF : Entire F) :
    Entire (liftCoeff poleDerivative F) := by
  intro j z
  rw [liftCoeff, coeff_mk]
  exact (hF j z).deriv.div_const

theorem Entire.euler {F : Series} (hF : Entire F) : Entire (euler F) := by
  intro j z
  rw [coeff_euler]
  exact analyticAt_const.mul (hF j z)

private theorem Entire.nsmul {F : Series} (hF : Entire F) (a : ℕ) : Entire (a • F) := by
  intro j z
  rw [map_nsmul, nsmul_eq_mul]
  change AnalyticAt ℂ (fun w ↦ (a : ℂ) * coeff j F w) z
  exact analyticAt_const.mul (hF j z)

theorem Entire.adPole {H F : Series} (hH : Entire H) (hF : Entire F) (a : ℕ) :
    Entire (ad poleDerivative a H F) :=
  (hH.euler.mul hF.lift_poleDerivative).sub (hH.lift_poleDerivative.mul (hF.euler.sub (hF.nsmul a)))

theorem Entire.poleFlow {H F : Series} (hH : Entire H) (hF : Entire F) (a : ℕ) :
    Entire (poleFlow a H F) := by
  have hit (i : ℕ) : Entire ((ad poleDerivative a H)^[i] F) := by
    induction i with
    | zero => exact hF
    | succ i ih => rw [Function.iterate_succ_apply']; exact hH.adPole ih a
  intro j z
  change AnalyticAt ℂ (coeff j (flow poleDerivative a H F)) z
  rw [coeff_flow]
  apply Finset.analyticAt_sum
  intro i hi
  rw [Algebra.smul_def]
  exact analyticAt_const.mul (hit i j z)

theorem entire_wall {d : Data} (h : Walls d) (s : ℚ) : Entire (wall h s) := by
  intro j z
  rw [wall, coeff_mk]
  dsimp only
  split_ifs
  · exact analyticAt_const.mul ((analyticAt_const.mul
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).cexp)
  · exact analyticAt_const

theorem periodic_wall {d : Data} (h : Walls d) (s : ℚ) : PeriodicSeries (wall h s) := by
  intro j z
  rw [wall, coeff_mk]
  dsimp only
  split_ifs
  · rw [show -kappa * (d.τ * (↑⌊s * j⌋ : ℂ)^2 / (2 * d.n * j) + ↑⌊s * j⌋ * (z + 1)) =
      -kappa * (d.τ * (↑⌊s * j⌋ : ℂ)^2 / (2 * d.n * j) + ↑⌊s * j⌋ * z) +
        (↑(-⌊s * j⌋) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; simp only [kappa]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

theorem Entire.deckNumerator {d : Data} {F : Series} (hF : Entire F) (a : ℕ) :
    Entire (deckNumerator d a F) := by
  intro j z
  rw [coeff_mk]
  have hFactor : AnalyticAt ℂ (d.factor (0, 1)) z := by
    apply Differentiable.analyticAt
    intro w
    exact (TauCeti.hasDerivAt_thetaFactor 0 1 w).differentiableAt
  have hN : d.factor (0, 1) z ≠ 0 := TauCeti.thetaFactor_ne_zero 0 1 z
  have hShift : AnalyticAt ℂ (fun w : ℂ ↦ w + d.τ) z := analyticAt_id.add analyticAt_const
  exact ((hFactor.pow j).mul ((hFactor.inv hN).pow a)).mul ((hF j _).comp hShift)

theorem Entire.poleStandardStep {d : Data} {F : Series} (hF : Entire F) (h : Walls d)
    (ss : List ℚ) (a : ℕ) : Entire (poleStandardStep h ss a F) := by
  induction ss with
  | nil => exact hF.deckNumerator a
  | cons s ss ih => exact (entire_wall h s).poleFlow ih a

end FormalNeighborhoods
