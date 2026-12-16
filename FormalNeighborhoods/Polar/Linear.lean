module

public import FormalNeighborhoods.Polar.Pairing
public import FormalNeighborhoods.Polar.Graded
public import FormalNeighborhoods.Polar.PoleAlgebra

/-! Linearity on series with entire coefficients. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
variable {d : Data} {H F G : Series} {ι : Type}

theorem Entire.smul (eF : Entire F) (c : ℂ) : Entire (c • F) := by
  intro j z
  rw [coeff_smul]
  exact analyticAt_const.smul (eF j z)

theorem Entire.sum (s : Finset ι) {U : ι → Series} (eU : ∀ i, Entire (U i)) :
    Entire (∑ i ∈ s, U i) := by
  intro j z
  rw [map_sum]
  simpa only [← Finset.sum_apply] using Finset.analyticAt_fun_sum s (fun i _ ↦ eU i j z)

theorem ad_complex_smul (H : Series) (m : ℕ) (eF : Entire F) (c : ℂ) :
    ad poleDerivative m H (c • F) = c • ad poleDerivative m H F := by
  have he : euler (c • F) = c • euler F := by
    ext j
    simp only [coeff_euler, coeff_smul, mul_smul_comm]
  have hl : liftCoeff poleDerivative (c • F) = c • liftCoeff poleDerivative F := by
    ext j z
    simp only [liftCoeff, coeff_mk, coeff_smul, poleDerivative, Pi.smul_apply, smul_eq_mul]
    rw [deriv_const_smul c (eF j z).differentiableAt]
    simp [mul_div_assoc]
  simp only [ad, hl, he, smul_comm m c, ← smul_sub, mul_smul_comm]

theorem poleFlow_smul (m : ℕ) (eH : Entire H) (eF : Entire F) (c : ℂ) :
    poleFlow m H (c • F) = c • poleFlow m H F := by
  have he (i : ℕ) : (ad poleDerivative m H)^[i] (c • F) = c • (ad poleDerivative m H)^[i] F := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, ad_complex_smul H m (eH.iterate_ad eF m i),
        Function.iterate_succ_apply']
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative m H (c • F)) = coeff j (c • flow poleDerivative m H F)
  simp only [coeff_smul, coeff_flow, he, Finset.smul_sum, smul_comm (_ : ℚ) c]

theorem poleFlow_sum (m : ℕ) (eH : Entire H) (s : Finset ι) (U : ι → Series) (eU : ∀ i, Entire (U i)) :
    poleFlow m H (∑ i ∈ s, U i) = ∑ i ∈ s, poleFlow m H (U i) := by
  have he (j : ℕ) : (ad poleDerivative m H)^[j] (∑ i ∈ s, U i) =
      ∑ i ∈ s, (ad poleDerivative m H)^[j] (U i) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [Function.iterate_succ_apply', ih]
      exact ad_sum s _ (fun i ↦ eH.iterate_ad (eU i) m j) H m
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative m H _) = coeff j (∑ i ∈ s, flow poleDerivative m H (U i))
  simp only [map_sum, coeff_flow, he, Finset.smul_sum]
  rw [Finset.sum_comm]

theorem poleStandardStep_smul (h : Walls d) (ss : List ℚ) (m : ℕ) (eF : Entire F) (c : ℂ) :
    poleStandardStep h ss m (c • F) = c • poleStandardStep h ss m F := by
  induction ss with
  | nil =>
    change deckNumerator d m (c • F) = c • deckNumerator d m F
    ext j z
    simp only [coeff_mk, coeff_smul, Pi.smul_apply, smul_eq_mul]
    ring
  | cons s ss ih =>
    simp only [poleStandardStep_cons, ih]
    exact poleFlow_smul _ (entire_wall h s) (eF.poleStandardStep h ss m) c

theorem transverseCT_smul (m : ℕ) (c : ℂ) (F : Series) :
    transverseCT m (c • F) = c * transverseCT m F := by
  simp [transverseCT, intervalIntegral.integral_const_mul]

theorem transverseCT_sum (m : ℕ) (s : Finset ι) (U : ι → Series) (eU : ∀ i, Entire (U i)) :
    transverseCT m (∑ i ∈ s, U i) = ∑ i ∈ s, transverseCT m (U i) := by
  simp only [transverseCT, map_sum, Finset.sum_apply]
  exact intervalIntegral.integral_finsetSum (fun i _ ↦
    (((eU i).continuous m).comp Complex.continuous_ofReal).intervalIntegrable _ _)

end FormalNeighborhoods
