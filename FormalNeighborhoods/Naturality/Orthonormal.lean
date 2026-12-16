module

public import FormalNeighborhoods.Naturality.Mean.Basic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Unfolding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The normalized theta basis and its dual

The period pairing of the Gaussian-normalized theta basis with its dual is the identity matrix. This provides coefficient extraction for an arbitrary theta section and linearity of the pairing.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology Interval

private theorem thetaTerm_real_translate (d : Data) (m : ℕ) (i : Fin (d.n * m))
    (z : ℂ) (r : ℝ) (p : ℤ) :
    thetaTerm d m i (r + z) p = thetaTerm d m i z p * Complex.exp (kappa * p * r) := by
  rw [thetaTerm_eq_amplitude, thetaTerm_eq_amplitude d m i z, mul_assoc _ (Complex.exp _) _,
    ← Complex.exp_add]
  congr 2
  ring

private theorem conjugate_exp_frequency (p : ℤ) (r : ℝ) :
    conj (Complex.exp (kappa * (p : ℂ) * r)) = Complex.exp (-kappa * p * r) := by
  rw [← Complex.exp_conj]
  have hk : conj kappa = -kappa := by
    simp only [kappa, map_mul, map_ofNat, conj_ofReal, conj_I, mul_neg]
  simp [hk]

set_option maxHeartbeats 1000000 in
private theorem integral_theta_pair (d : Data) (m : ℕ) (i j : Fin (d.n * m)) (z : ℂ) :
    HasSum (fun p : ℤ ↦ thetaTerm d m i z p * conj (thetaTerm d m j z p))
      (∫ r in (0 : ℝ)..1, (sigma d m i).val (r + z) * conj ((sigma d m j).val (r + z))) := by
  let A := thetaTerm d m i z
  let B := thetaTerm d m j z
  let F (pq : ℤ × ℤ) : C(ℝ, ℂ) :=
    ⟨fun t ↦ A pq.1 * conj (B pq.2) * Complex.exp (kappa * ((pq.1 - pq.2 : ℤ) : ℂ) * t),
      by fun_prop⟩
  have hnA : Summable (fun p ↦ ‖A p‖) :=
    summable_norm_iff.mpr (sigma_hasSum d m i z).summable
  have hnB : Summable (fun p ↦ ‖B p‖) :=
    summable_norm_iff.mpr (sigma_hasSum d m j z).summable
  have hbound : Summable (fun pq : ℤ × ℤ ↦ ‖A pq.1‖ * ‖B pq.2‖) :=
    summable_mul_of_summable_norm (f := fun p ↦ ‖A p‖) (g := fun q ↦ ‖B q‖)
      (by simpa using hnA) (by simpa using hnB)
  have hnorm (pq : ℤ × ℤ) (t : ℝ) : ‖F pq t‖ = ‖A pq.1‖ * ‖B pq.2‖ := by
    change ‖A pq.1 * conj (B pq.2) * Complex.exp (kappa * ((pq.1 - pq.2 : ℤ) : ℂ) * t)‖ = _
    rw [norm_mul, norm_mul, norm_conj, norm_exp_integer_frequency, mul_one]
  have hsum : Summable (fun pq : ℤ × ℤ ↦
      ‖(F pq).restrict (⟨[[(0 : ℝ), 1]], isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) :=
    hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun pq ↦
      (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun t ↦ by
        simp only [ContinuousMap.restrict_apply, hnorm, le_refl]
  have hpoint (r : ℝ) : HasSum (fun pq : ℤ × ℤ ↦ F pq r)
      ((sigma d m i).val (r + z) * conj ((sigma d m j).val (r + z))) := by
    have hsa := sigma_hasSum d m i (r + z)
    have hsb := Complex.hasSum_conj'.mpr (sigma_hasSum d m j (r + z))
    have hprod : Summable fun pq : ℤ × ℤ ↦
        thetaTerm d m i (r + z) pq.1 * conj (thetaTerm d m j (r + z) pq.2) := by
      exact summable_mul_of_summable_norm (summable_norm_iff.mpr hsa.summable)
        (summable_norm_iff.mpr hsb.summable)
    refine (hsa.mul hsb hprod).congr_fun fun pq ↦ ?_
    symm
    change thetaTerm d m i (r + z) pq.1 * conj (thetaTerm d m j (r + z) pq.2) =
      A pq.1 * conj (B pq.2) * Complex.exp (kappa * ((pq.1 - pq.2 : ℤ) : ℂ) * r)
    have hfreq : kappa * ((pq.1 - pq.2 : ℤ) : ℂ) * (r : ℂ) =
        kappa * (pq.1 : ℂ) * r + -kappa * (pq.2 : ℂ) * r := by push_cast; ring
    rw [thetaTerm_real_translate, thetaTerm_real_translate, map_mul, conjugate_exp_frequency,
      hfreq, Complex.exp_add]
    dsimp [A, B]
    ac_rfl
  have hint := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  rw [show (∫ r in (0 : ℝ)..1, ∑' pq, F pq r) =
      ∫ r in (0 : ℝ)..1, (sigma d m i).val (r + z) * conj ((sigma d m j).val (r + z)) from
    intervalIntegral.integral_congr fun t _ ↦ (hpoint t).tsum_eq] at hint
  refine hint.prod_fiberwise fun p ↦ ?_
  refine (hasSum_ite_eq p (A p * conj (B p))).congr_fun fun q ↦ ?_
  symm
  change (if q = p then A p * conj (B p) else 0) =
    ∫ t in (0 : ℝ)..1, A p * conj (B q) *
      Complex.exp (kappa * ((p - q : ℤ) : ℂ) * (t : ℂ))
  rw [intervalIntegral.integral_const_mul, integral_exp_integer_frequency]
  by_cases hp : q = p
  · simp [hp]
  · simp [hp, sub_ne_zero.mpr (Ne.symm hp)]

private theorem weighted_thetaTerm_norm (d : Data) (m : ℕ) (i : Fin (d.n * m))
    (s : ℝ) (p : ℤ) (hp : p % (↑(d.n * m) : ℤ) = i.val) :
    (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) *
      (TauCeti.thetaMetric (d.n * (m : ℤ)) d.τ (s * d.τ) : ℂ) *
      (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m i (s * d.τ) p)) =
        (gaussianDensity (2 * d.n * m * d.τ.im) (s + (p : ℝ) / (d.n * m)) : ℂ) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun he ↦ by have hi := i.isLt; simp [he] at hi)
  let E := kappa * (d.τ * (↑p : ℂ) ^ 2 / (2 * d.n * m) + ↑p * (s * d.τ))
  have hE : E = kappa * d.τ *
      (((p : ℝ) ^ 2 / (2 * d.n * m) + p * s : ℝ) : ℂ) := by
    push_cast
    dsimp [E]
    ring
  have hEr : E.re = -(2 * Real.pi * d.τ.im) *
      ((p : ℝ) ^ 2 / (2 * d.n * m) + p * s) := by
    rw [hE]
    change ((((2 : ℝ) : ℂ) * Real.pi * I * d.τ) *
      (((p : ℝ) ^ 2 / (2 * d.n * m) + p * s : ℝ) : ℂ)).re = _
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_sub, sub_zero, add_zero, zero_add,
      mul_one]
  rw [thetaTerm, ite_eq_left hp, Complex.mul_conj', Complex.norm_exp, sq,
    TauCeti.thetaMetric_def, gaussianDensity]
  simp only [← Complex.ofReal_mul]
  rw [← Real.exp_add, mul_assoc (Real.sqrt _) (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 3
  simp only [Int.cast_mul, Int.cast_natCast]
  change -2 * Real.pi * (d.n * (m : ℝ)) * (s * d.τ).im ^ 2 / d.τ.im +
      (E.re + E.re) =
    -Real.pi * (2 * d.n * m * d.τ.im) * (s + ↑p / (d.n * m)) ^ 2
  rw [hEr, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp [show (d.n : ℝ) ≠ 0 by exact_mod_cast d.hn.ne',
    show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne', d.hτ.ne']
  ring

private theorem integral_gaussian_periodization {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ s in (0 : ℝ)..1, ∑' n : ℤ, gaussianDensity b (s + (c + n))) = 1 := by
  have hD := isAddFundamentalDomain_Ioc (T := 1) zero_lt_one 0 (volume : Measure ℝ)
  have h := hD.integral_eq_setIntegral_tsum (integrable_gaussianDensity hb (-c))
  rw [rho_mass hb (-c), zero_add] at h
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_).trans h.symm
  let e := (AddSubgroup.zmultiplesEquivInt (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm
  rw [← e.toEquiv.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  change gaussianDensity b (s + (c + n)) = gaussianDensity b (((e n : _) : ℝ) + s - -c)
  rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply]
  simp [sub_neg_eq_add, add_comm, add_left_comm]

/-- In the normalized theta frame, the specified dual modes pair to the Kronecker delta. -/
theorem torusMean_sigma_eta (d : Data) (m : ℕ) (i j : Fin (d.n * m)) :
    (torusMean d fun z ↦ frame d m z * (sigma d m i).val z * eta d m j z) =
      if i = j then 1 else 0 := by
  classical
  let b : ℝ := 2 * d.n * m * d.τ.im
  let N := (Real.sqrt b : ℂ)
  let weight (z : ℂ) : ℂ := N * (TauCeti.thetaMetric (d.n * (m : ℤ)) d.τ z : ℂ)
  have hw (z : ℂ) : frame d m z * (sigma d m i).val z * eta d m j z =
      weight z * ((sigma d m i).val z * conj ((sigma d m j).val z)) := by
    change _ = (N * (TauCeti.thetaMetric (d.n * (m : ℤ)) d.τ z : ℂ)) * _
    rw [eta, ← frame_metric, Complex.ofReal_pow, ← Complex.mul_conj', map_mul]
    dsimp [N, b]
    ring
  have hbase (r s : ℝ) : weight (r + s * d.τ) = weight (s * d.τ) := by
    simp [weight, TauCeti.thetaMetric_def, Complex.add_im]
  have hval (s : ℝ) :
      (∫ r in (0 : ℝ)..1, frame d m (r + s * d.τ) * (sigma d m i).val (r + s * d.τ) *
        eta d m j (r + s * d.τ)) =
      ∑' p : ℤ, weight (s * d.τ) *
        (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m j (s * d.τ) p)) := by
    simp_rw [hw, hbase, intervalIntegral.integral_const_mul,
      ← (integral_theta_pair d m i j (s * d.τ)).tsum_eq, ← tsum_mul_left]
  simp only [torusMean, hval]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hgauss (s : ℝ) :
        (∑' p : ℤ, weight (s * d.τ) *
          (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m i (s * d.τ) p))) =
        ∑' l : ℤ, (gaussianDensity b (s + ((i.val : ℝ) / (d.n * m) + l)) : ℂ) := by
      let S : Set ℤ := {p | p % (↑(d.n * m) : ℤ) = i.val}
      let f (p : ℤ) := (gaussianDensity b (s + (p : ℝ) / (d.n * m)) : ℂ)
      have hterm (p : ℤ) : weight (s * d.τ) *
          (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m i (s * d.τ) p)) =
          S.indicator f p := by
        by_cases hp : p ∈ S
        · rw [indicator_of_mem hp]
          exact weighted_thetaTerm_norm d m i s p hp
        · rw [indicator_of_notMem hp]
          change ¬p % (↑(d.n * m) : ℤ) = i.val at hp
          simp only [thetaTerm, ite_eq_right hp, zero_mul, mul_zero]
      simp_rw [hterm]
      rw [← tsum_subtype]
      change (∑' p : {p : ℤ // p % (↑(d.n * m) : ℤ) = i.val}, f p.val) = _
      rw [((residueParam (d.n * m) i).tsum_eq (fun p ↦ f p.val)).symm]
      refine tsum_congr fun l ↦ ?_
      have hD : (d.n : ℝ) * m ≠ 0 := by exact_mod_cast i.pos.ne'
      simp only [f, residueParam_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ hD]
    simp_rw [hgauss, ← Complex.ofReal_tsum, intervalIntegral.integral_ofReal]
    have hD : 0 < (d.n : ℝ) * m := by exact_mod_cast i.pos
    have hb : 0 < b := by
      dsimp [b]
      rw [mul_assoc (2 : ℝ)]
      exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hD) d.hτ
    rw [integral_gaussian_periodization hb, Complex.ofReal_one]
  · rw [ite_eq_right hij]
    have hzero (s : ℝ) : (∑' p : ℤ, weight (s * d.τ) *
        (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m j (s * d.τ) p))) = 0 := by
      have hterm (p : ℤ) : weight (s * d.τ) *
          (thetaTerm d m i (s * d.τ) p * conj (thetaTerm d m j (s * d.τ) p)) = 0 := by
        by_cases hp : p % (↑(d.n * m) : ℤ) = i.val
        · have hp' : ¬p % (↑(d.n * m) : ℤ) = j.val :=
            fun he ↦ hij (Fin.ext (by exact_mod_cast hp.symm.trans he))
          simp only [thetaTerm, ite_eq_left hp, ite_eq_right hp', map_zero, mul_zero]
        · simp only [thetaTerm, ite_eq_right hp, zero_mul, mul_zero]
      simp [hterm]
    simp [hzero]

/-- Every positive-level theta section has an expansion in the Gaussian-normalized basis. -/
theorem exists_sigma_expansion (d : Data) {k : ℕ} (hk : 0 < k)
    (σ : TauCeti.thetaSections (d.n * k) d.τ 0 0) :
    ∃ a : Fin (d.n * k) → ℂ, σ.val = fun z ↦ ∑ j, a j * (sigma d k j).val z := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hk) d.hτ 0 0
  let C (j : Fin (d.n * k)) :=
    Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k))
  refine ⟨fun j ↦ B.repr σ j / C j, funext fun z ↦ ?_⟩
  have h := congrFun (congrArg Subtype.val (B.sum_repr σ).symm) z
  rw [Submodule.coe_sum, Finset.sum_apply] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  change ((B.repr σ j • B j) : TauCeti.thetaSections _ _ _ _).val z =
    (B.repr σ j / C j) * ((C j • B j) : TauCeti.thetaSections _ _ _ _).val z
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [div_mul_cancel₀ _ (show C j ≠ 0 from Complex.exp_ne_zero _)]

theorem thetaPairing_add (d : Data) (k : ℕ) {f g : ℂ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (j : Fin (d.n * k)) :
    thetaPairing d k (f + g) j = thetaPairing d k f j + thetaPairing d k g j := by
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (f + g) z * eta d k j z) =
      (fun z ↦ frame d k z * f z * eta d k j z) + (fun z ↦ frame d k z * g z * eta d k j z)
      by funext z; simp [mul_add, add_mul] ]
  exact torusMean_add d (((continuous_frame d k).mul hf).mul (continuous_eta d k j))
    (((continuous_frame d k).mul hg).mul (continuous_eta d k j))

theorem thetaPairing_smul (d : Data) (k : ℕ) (c : ℂ) (f : ℂ → ℂ) (j : Fin (d.n * k)) :
    thetaPairing d k (c • f) j = c • thetaPairing d k f j := by
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (c • f) z * eta d k j z) =
    c • (fun z ↦ frame d k z * f z * eta d k j z) by funext z; simp [smul_eq_mul]; ring,
    torusMean_smul]

theorem thetaPairing_apply_expansion (d : Data) (k : ℕ) (a : Fin (d.n * k) → ℂ)
    (j : Fin (d.n * k)) :
    thetaPairing d k (fun z ↦ ∑ i, a i * (sigma d k i).val z) j = a j := by
  classical
  unfold thetaPairing
  rw [show (fun z ↦ frame d k z * (∑ i, a i * (sigma d k i).val z) * eta d k j z) =
      ∑ i, a i • (fun z ↦ frame d k z * (sigma d k i).val z * eta d k j z) by
      funext z
      simp only [Pi.smul_apply, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  rw [torusMean_sum]
  · simp only [torusMean_smul, torusMean_sigma_eta, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro i _
    exact (((continuous_frame d k).mul (continuous_sigma d k i)).mul (continuous_eta d k j)).const_smul _

end FormalNeighborhoods
