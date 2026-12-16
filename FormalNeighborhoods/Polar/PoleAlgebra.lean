module

public import FormalNeighborhoods.Polar.Entire

/-!
# Algebraic identities for polar actions

The polar wall action is additive on entire series and respects multiplication by the normal variable when the pole order shifts. Constant series are fixed at pole order zero.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data}

theorem ad_neg_left (a : ℕ) (H U : Series) :
    ad poleDerivative a (-H) U = -ad poleDerivative a H U := by
  have hl : liftCoeff poleDerivative (-H) = -liftCoeff poleDerivative H := by
    ext j z
    simp [liftCoeff, poleDerivative, neg_div]
  have he : euler (-H) = -euler H := by
    ext j
    simp only [coeff_euler, map_neg, mul_neg]
  simp only [ad, hl, he, neg_mul]
  abel

theorem liftCoeff_pole_sub {F G : Series} (hF : Entire F) (hG : Entire G) :
    liftCoeff poleDerivative (F - G) = liftCoeff poleDerivative F - liftCoeff poleDerivative G := by
  ext j z
  simp only [liftCoeff, coeff_mk, map_sub, poleDerivative, Pi.sub_apply]
  rw [deriv_sub (hF j z).differentiableAt (hG j z).differentiableAt, sub_div]

theorem adPole_sub {B F G : Series} (hF : Entire F) (hG : Entire G) (a : ℕ) :
    ad poleDerivative a B (F - G) = ad poleDerivative a B F - ad poleDerivative a B G := by
  have he : euler (F - G) = euler F - euler G := by
    ext j
    simp only [coeff_euler, map_sub, mul_sub]
  rw [ad, ad, ad, liftCoeff_pole_sub hF hG, he]
  simp only [nsmul_eq_mul]
  ring

theorem poleFlow_sub {B F G : Series} (hB : Entire B) (hF : Entire F) (hG : Entire G) (a : ℕ) :
    poleFlow a B (F - G) = poleFlow a B F - poleFlow a B G := by
  have hEntire {P : Series} (hP : Entire P) (i : ℕ) : Entire ((ad poleDerivative a B)^[i] P) := by
    induction i with
    | zero => exact hP
    | succ i ih => rw [Function.iterate_succ_apply']; exact hB.adPole ih a
  have he (i : ℕ) : (ad poleDerivative a B)^[i] (F - G) =
      (ad poleDerivative a B)^[i] F - (ad poleDerivative a B)^[i] G := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply', ih, adPole_sub (hEntire hF i) (hEntire hG i)]
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative a B (F - G)) = coeff j (flow poleDerivative a B F - flow poleDerivative a B G)
  simp only [map_sub, coeff_flow, he, smul_sub, Finset.sum_sub_distrib]

theorem poleStandardStep_sub (h : Walls d) (ss : List ℚ) (a : ℕ) {F G : Series}
    (hF : Entire F) (hG : Entire G) :
    poleStandardStep h ss a (F - G) = poleStandardStep h ss a F - poleStandardStep h ss a G := by
  induction ss with
  | nil =>
    change deckNumerator d a (F - G) = deckNumerator d a F - deckNumerator d a G
    ext j z
    simp only [coeff_mk, map_sub, Pi.sub_apply, mul_sub]
  | cons s ss ih =>
    simp only [poleStandardStep_cons, ih]
    exact poleFlow_sub (entire_wall h s) (hF.poleStandardStep h ss a) (hG.poleStandardStep h ss a) a

theorem poleStandardStep_x_mul (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) :
    poleStandardStep h ss (a + 1) (X * F) = X * poleStandardStep h ss a F := by
  induction ss with
  | nil =>
    change deckNumerator d (a + 1) (X * F) = X * deckNumerator d a F
    ext j z
    cases j with
    | zero => simp [coeff_zero_X_mul]
    | succ j =>
      simp only [coeff_succ_X_mul, coeff_mk, pow_succ]
      have hN : d.factor (0, 1) z ≠ 0 := TauCeti.thetaFactor_ne_zero 0 1 z
      rw [show (d.factor (0, 1) z ^ j * d.factor (0, 1) z) *
          ((d.factor (0, 1) z)⁻¹ ^ a * (d.factor (0, 1) z)⁻¹) =
        d.factor (0, 1) z ^ j * (d.factor (0, 1) z)⁻¹ ^ a *
          (d.factor (0, 1) z * (d.factor (0, 1) z)⁻¹) by ring,
        mul_inv_cancel₀ hN, mul_one]
  | cons s ss ih =>
    simp only [poleStandardStep_cons, ih, poleFlow]
    exact flow_x_mul poleDerivative poleDerivative_zero a _ _ (coeff_wall_zero h s)

theorem x_mul_tail_of_zero {F : Series} (hF : coeff 0 F = 0) : X * Series.tail F = F := by
  ext j
  cases j with
  | zero => rw [coeff_zero_X_mul, hF]
  | succ j => rw [coeff_succ_X_mul, Series.tail, coeff_mk]

theorem AgreeBelow.x_mul_series {M : ℕ} {F G : Series} (h : AgreeBelow M F G) :
    AgreeBelow (M + 1) (X * F) (X * G) := by
  intro j hj
  cases j with
  | zero => simp [coeff_zero_X_mul]
  | succ j => simpa only [coeff_succ_X_mul] using h j (by omega)

theorem AgreeBelow.of_x_mul_series {M : ℕ} {F G : Series}
    (h : AgreeBelow (M + 1) (X * F) (X * G)) : AgreeBelow M F G := by
  intro j hj
  simpa only [coeff_succ_X_mul] using h (j + 1) (by omega)

theorem poleFlow_scalar (B : Series) (c : ℂ) : poleFlow 0 B (C fun _ ↦ c) = C (fun _ ↦ c) := by
  have hLift : liftCoeff poleDerivative (C fun _ ↦ c) = 0 := by
    ext j z
    simp only [liftCoeff, coeff_mk, map_zero, coeff_C, Pi.zero_apply]
    split_ifs
    · simp [poleDerivative]
    · simp [poleDerivative]
  have hAd : ad poleDerivative 0 B (C fun _ ↦ c) = 0 := by
    simp [ad, hLift, euler]
  apply PowerSeries.ext
  intro j
  change coeff j (flow poleDerivative 0 B (C fun _ ↦ c)) = _
  have hIter (i : ℕ) : (ad poleDerivative 0 B)^[i + 1] (C fun _ ↦ c) = 0 := by
    rw [Function.iterate_succ_apply, hAd]
    apply Function.iterate_fixed
    have hL : liftCoeff poleDerivative (0 : Series) = 0 := by
      ext k
      simp [liftCoeff, poleDerivative_zero]
    simp [ad, euler, hL]
  rw [coeff_flow, Finset.sum_range_succ']
  simp [hIter]

theorem poleStandardStep_scalar (h : Walls d) (ss : List ℚ) (c : ℂ) :
    poleStandardStep h ss 0 (C fun _ ↦ c) = C (fun _ ↦ c) := by
  induction ss with
  | nil =>
    change deckNumerator d 0 (C fun _ ↦ c) = C fun _ ↦ c
    ext j z
    simp only [coeff_mk, coeff_C, pow_zero, mul_one]
    split_ifs with hj
    · simp [hj]
    · simp
  | cons s ss ih =>
    rw [poleStandardStep_cons, ih, poleFlow_scalar]

end FormalNeighborhoods
