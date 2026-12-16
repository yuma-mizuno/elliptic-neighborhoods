module

public import FormalNeighborhoods.Polar.Deck.Difference
import TauCeti.Analysis.Complex.Laurent.Periodic

/-!
# The degree-zero deck equation

The constant Fourier coefficient is the obstruction to solving the difference equation of a translation in the period direction. A uniform lower bound for the nonzero multipliers controls the solution coefficients.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.LaurentDifference

open Function

private theorem periodicLaurentCoeff_zero {R : ℂ → ℂ} (pR : Periodic R 1) :
    periodicLaurentCoeff R 0 = ∫ x : ℝ in 0..1, R (x : ℂ) := by
  have hp : Periodic R ((1 : ℝ) : ℂ) := by simpa only [Complex.ofReal_one] using pR
  rw [periodicLaurentCoeff, TauCeti.circleLaurentCoeff_cuspFunction_eq_fourierCoeffOn zero_lt_one hp,
    AddCircle.fourierCoeffOn_eq_integral]
  simp

theorem norm_spectral_gap_of_le (τ : ℂ) {c : ℝ} (hc : 0 < c) (hcle : c ≤ 2*Real.pi*τ.im)
    {j : ℤ} (hj : j ≠ 0) :
    min (Real.exp c - 1) (1 - Real.exp (-c)) ≤
      ‖1 - Complex.exp (-(kappa * τ) * (j : ℂ))‖ := by
  let δ := min (Real.exp c - 1) (1 - Real.exp (-c))
  have hnorm (j : ℤ) : ‖Complex.exp (-(kappa * τ) * (j : ℂ))‖ =
      Real.exp ((2*Real.pi*τ.im) * j) := by
    rw [Complex.norm_exp]
    congr 1
    simp [kappa, Complex.mul_re, Complex.mul_im]
  rcases lt_or_gt_of_ne hj with hj | hj
  · have hj₁ : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hle : Real.exp ((2*Real.pi*τ.im) * j) ≤ Real.exp (-c) := by
      rw [Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hj₁ (hc.le.trans hcle)
      linarith
    calc
      δ ≤ 1 - Real.exp (-c) := min_le_right _ _
      _ ≤ 1 - ‖Complex.exp (-(kappa * τ) * (j : ℂ))‖ := by rw [hnorm]; linarith
      _ ≤ _ := by
        simpa only [norm_one] using
          norm_sub_norm_le (1 : ℂ) (Complex.exp (-(kappa * τ) * (j : ℂ)))
  · have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hle : Real.exp c ≤ Real.exp ((2*Real.pi*τ.im) * j) := by
      rw [Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left hj₁ (hc.le.trans hcle)
      linarith
    calc
      δ ≤ Real.exp c - 1 := min_le_left _ _
      _ ≤ ‖Complex.exp (-(kappa * τ) * (j : ℂ))‖ - 1 := by rw [hnorm]; linarith
      _ ≤ _ := by
        simpa only [norm_one, norm_sub_rev] using
          norm_sub_norm_le (Complex.exp (-(kappa * τ) * (j : ℂ))) (1 : ℂ)

theorem spectral_gap_pos {c : ℝ} (hc : 0 < c) :
    0 < min (Real.exp c - 1) (1 - Real.exp (-c)) :=
  lt_min (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)))

/-- The Laurent coefficient of the degree-zero deck solution with zero constant coefficient. -/
def zeroLaurentCoeff (τ : ℂ) (r : ℤ → ℂ) (j : ℤ) : ℂ :=
  r j / (1 - Complex.exp (-(kappa * τ) * (j : ℂ)))

theorem zeroDeck_series_spec (d : Data) {R : ℂ → ℂ} (hR : Differentiable ℂ R) (pR : Periodic R 1)
    (hmean : (∫ x : ℝ in 0..1, R (x : ℂ)) = 0) :
    let G (z : ℂ) := laurentSum (zeroLaurentCoeff d.τ (periodicLaurentCoeff R))
      (Complex.exp (kappa*z))
    Differentiable ℂ G ∧ Periodic G 1 ∧ ∀ z, G z - G (z+d.τ) = R z := by
  let r := periodicLaurentCoeff R
  let q (j : ℤ) := Complex.exp (-(kappa * d.τ) * (j : ℂ))
  let k := zeroLaurentCoeff d.τ r
  have hzero : r 0 = 0 := (periodicLaurentCoeff_zero pR).trans hmean
  let c := 2*Real.pi*d.τ.im
  have hc : 0 < c := mul_pos Real.two_pi_pos d.hτ
  let δ := min (Real.exp c - 1) (1 - Real.exp (-c))
  have hδ : 0 < δ := spectral_gap_pos hc
  have hgap (j : ℤ) (hj : j ≠ 0) : δ ≤ ‖1 - q j‖ := norm_spectral_gap_of_le _ hc le_rfl hj
  have hne (j : ℤ) (hj : j ≠ 0) : 1 - q j ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hgap j hj))
  have hr : LaurentSummable r := periodicLaurentCoeff_summable hR pR
  have hk : LaurentSummable k := by
    intro B hB
    refine ((hr B hB).mul_left δ⁻¹).of_nonneg_of_le (fun j ↦ by positivity) fun j ↦ ?_
    by_cases hj : j = 0
    · subst j
      simp [k, zeroLaurentCoeff, hzero]
    · change ‖r j / (1 - q j)‖ * B^j.natAbs ≤ δ⁻¹ * (‖r j‖ * B^j.natAbs)
      rw [norm_div, div_eq_mul_inv, mul_comm (‖r j‖), mul_assoc]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hgap j hj)) (by positivity)
  have hcoef (j : ℤ) : k j - degreeDeckCoeff d 0 k j = r j := by
    have he : degreeDeckCoeff d 0 k j = q j * k j := by simp [degreeDeckCoeff, q]
    rw [he, ← one_sub_mul]
    change (1 - q j) * (r j / (1 - q j)) = r j
    by_cases hj : j = 0
    · subst j
      simp [hzero]
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hne j hj)]
  have hG := LaurentSummable.entire_periodic hk
  refine ⟨hG.1, hG.2, fun z ↦ ?_⟩
  have hz := Complex.exp_ne_zero (kappa * z)
  have hx := (hk.summable_at hz).hasSum.sub (hasSum_degreeDeck d 0 hk z)
  simp only [pow_zero, one_mul] at hx
  have hrz := (hr.summable_at hz).hasSum
  change HasSum _ (laurentSum (periodicLaurentCoeff R) (Complex.exp (kappa * z))) at hrz
  rw [periodicLaurentCoeff_sum hR pR] at hrz
  apply (hx.congr_fun ?_).unique hrz
  intro j
  rw [← sub_mul, hcoef]

/-- In degree zero the period mean is the sole obstruction to solving the difference equation. -/
theorem zeroDeck_solvable (d : Data) {R : ℂ → ℂ} (hR : Differentiable ℂ R) (pR : Periodic R 1)
    (hmean : (∫ x : ℝ in 0..1, R (x : ℂ)) = 0) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Periodic G 1 ∧ ∀ z, G z - G (z+d.τ) = R z :=
  ⟨_, zeroDeck_series_spec d hR pR hmean⟩

end FormalNeighborhoods.LaurentDifference
