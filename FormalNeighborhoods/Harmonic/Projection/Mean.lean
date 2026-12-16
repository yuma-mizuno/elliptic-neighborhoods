module

public import FormalNeighborhoods.Harmonic.Projection.Deck
public import FormalNeighborhoods.Completion.Weight

/-! Continuity and finite theta pairings in the harmonic coordinate. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Series
open scoped ComplexConjugate
variable {d : Data} {h : Walls d} {b μ : ℝ} {m : ℕ}

open scoped ContDiff

private theorem continuous_sum_functions {ι : Type*} (I : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ I, Continuous (f i)) : Continuous (∑ i ∈ I, f i) := by
  change Continuous (fun z ↦ (∑ i ∈ I, f i) z)
  simp only [Finset.sum_apply]
  exact continuous_finsetSum _ hf

private theorem eq_continuous_coeff_pow {P : Series}
    (hP : ∀ i, Continuous (coeff i P)) (k i : ℕ) : Continuous (coeff i (P ^ k)) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    split <;> exact continuous_const
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply continuous_sum_functions
    exact fun p _ ↦ (ih _).mul (hP _)

theorem HarmonicChart.continuous_numerator (s : HarmonicChart h μ) (m : ℕ)
    {F : Series} (eF : Entire F) (i : ℕ) : Continuous (coeff i (s.numerator m F)) := by
  let U := tail s.T ^ m
  have hU (j : ℕ) : Continuous (coeff j U) := eq_continuous_coeff_pow
    (fun k ↦ by rw [coeff_tail]; exact (s.smoothT _).continuous) m j
  have h₀ : coeff 0 U = 1 := by
    rw [show U = tail s.T ^ m from rfl, coeff_zero_eq_constantCoeff_apply, map_pow,
      ← coeff_zero_eq_constantCoeff_apply, coeff_tail, s.normal_one, one_pow]
  have hp (k : ℕ) : Continuous (coeff k (pull s.Z s.T F)) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (contDiffAt_coeff_pull (fun j ↦ (s.smoothZ j).contDiffAt)
        (fun j ↦ (s.smoothT j).contDiffAt) (fun j ↦ eF j _) k).continuousAt
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := congrArg (coeff i) (s.numerator_eq m F)
    change coeff i (U * s.numerator m F) = _ at e
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, h₀, mul_one, add_comm, ← eq_sub_iff_add_eq] at e
    rw [e]
    refine (hp _).sub ?_
    apply continuous_sum_functions
    exact fun j hj ↦ (ih j (Finset.mem_range.mp hj)).mul (hU _)

theorem torusMean_add (d : Data) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    torusMean d (f + g) = torusMean d f + torusMean d g := by
  have hi (s : ℝ) : (∫ r in (0 : ℝ)..1, (f + g) (r + s * d.τ)) =
      (∫ r in (0 : ℝ)..1, f (r + s * d.τ)) + ∫ r in (0 : ℝ)..1, g (r + s * d.τ) :=
    intervalIntegral.integral_add ((hf.comp (by fun_prop)).intervalIntegrable _ _)
      ((hg.comp (by fun_prop)).intervalIntegrable _ _)
  have hfc : Continuous (fun q : ℝ × ℝ ↦ f (q.2 + q.1 * d.τ)) := hf.comp (by fun_prop)
  have hgc : Continuous (fun q : ℝ × ℝ ↦ g (q.2 + q.1 * d.τ)) := hg.comp (by fun_prop)
  simp_rw [torusMean, hi]
  exact intervalIntegral.integral_add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfc 0 1
      |>.intervalIntegrable _ _)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgc 0 1
      |>.intervalIntegrable _ _)

theorem torusMean_smul (d : Data) (c : ℂ) (f : ℂ → ℂ) :
    torusMean d (c • f) = c • torusMean d f := by
  simp only [torusMean, Pi.smul_apply, intervalIntegral.integral_smul]

theorem torusMean_sub (d : Data) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    torusMean d (f - g) = torusMean d f - torusMean d g := by
  rw [sub_eq_add_neg, torusMean_add d hf hg.neg, ← neg_one_smul ℂ g, torusMean_smul, neg_one_smul]
  abel

theorem torusMean_sum (d : Data) {ι : Type*} (I : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ x ∈ I, Continuous (f x)) :
    torusMean d (∑ x ∈ I, f x) = ∑ x ∈ I, torusMean d (f x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [torusMean]
  | insert j J hj ih =>
      have hsum : Continuous (∑ i ∈ J, f i) := by
        change Continuous (fun z ↦ (∑ i ∈ J, f i) z)
        simp only [Finset.sum_apply]
        exact continuous_finsetSum _ fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        torusMean_add d (hf j (Finset.mem_insert_self _ _)) hsum]
      rw [ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

theorem continuous_frame (d : Data) (k : ℕ) : Continuous (frame d k) := by
  unfold frame Data.s
  fun_prop

theorem continuous_sigma (d : Data) (k : ℕ) (j : Fin (d.n * k)) :
    Continuous (sigma d k j).val := (TauCeti.mem_thetaSections_iff.mp (sigma d k j).property).1.continuous

theorem continuous_eta (d : Data) (k : ℕ) (j : Fin (d.n * k)) : Continuous (eta d k j) :=
  continuous_const.mul (Complex.continuous_conj.comp ((continuous_frame d k).mul (continuous_sigma d k j)))

private theorem coeff_normalized_potential (ξ : Walls d) (m : ℕ) :
    coeff m (C (fun _ ↦ -kappa) * thetaPotential ξ) =
      fun z ↦ ∑ j : Fin (d.n * m), ξ m j * (frame d m z * eta d m j z) := by
  ext z
  simp only [coeff_C_mul, Pi.mul_apply, thetaPotential, coeff_mk, ← mul_assoc, neg_mul_neg]
  rw [mul_inv_cancel₀ kappa_ne_zero, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring


theorem HarmonicChart.pair_thetaPotential (s : HarmonicChart h μ) {F : Series}
    (eF : Entire F) (m : ℕ) (ξ : Walls d) :
    torusMean d (coeff m (C (fun _ ↦ -kappa) * thetaPotential ξ * s.numerator m F)) =
      pair ξ (s.value m F) := by
  let A := s.numerator m F
  have hA := s.continuous_numerator m eF
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, torusMean_sum]
  · rw [← Fin.sum_univ_eq_sum_range, pair, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have e : coeff k.val (C (fun _ ↦ -kappa) * thetaPotential ξ) * coeff (m - k.val) A =
        ∑ j : Fin (d.n * k.val), ξ k.val j •
          (fun z ↦ frame d k.val z * coeff (m - k.val) A z * eta d k.val j z) := by
      rw [coeff_normalized_potential]
      funext z
      simp only [Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_mul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e, torusMean_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [torusMean_smul]
      rfl
    · intro j _
      exact (((continuous_frame d _).mul (hA _)).mul (continuous_eta d _ j)).const_smul _
  · intro k _
    rw [coeff_normalized_potential]
    have hcont : Continuous fun z ↦
        ∑ j : Fin (d.n * k), ξ k j * (frame d k z * eta d k j z) :=
      continuous_finsetSum _ fun j _ ↦ ((continuous_frame d k).mul (continuous_eta d k j)).const_mul _
    exact hcont.mul (hA _)

theorem euler_thetaPotential (ξ : Walls d) :
    euler (thetaPotential ξ) = thetaPotential (Walls.weight ξ) := by
  ext m z
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, thetaPotential, coeff_mk, Walls.weight]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring


theorem HarmonicChart.euler_thetaPotential_mean (s : HarmonicChart h μ) {F : Series}
    (eF : Entire F) (m : ℕ) (ξ : Walls d) :
    torusMean d (coeff m (euler (thetaPotential ξ) * s.numerator m F)) =
      -kappa⁻¹ * pair (Walls.weight ξ) (s.value m F) := by
  have he := s.pair_thetaPotential eF m (Walls.weight ξ)
  rw [← euler_thetaPotential, mul_assoc, coeff_C_mul] at he
  change torusMean d ((-kappa) • (coeff m (euler (thetaPotential ξ) * s.numerator m F))) = _ at he
  rw [torusMean_smul, smul_eq_mul] at he
  apply (mul_left_cancel₀ (neg_ne_zero.mpr kappa_ne_zero))
  rw [he, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ kappa_ne_zero, one_mul]

theorem HarmonicChart.normalJacobian_mean (s : HarmonicChart h μ) {G : Series}
    (eG : Entire G) (m : ℕ) (ξ : Walls d) (u : ℂ) :
    torusMean d (coeff m ((1 + C (fun _ ↦ (d.τ - u)⁻¹) * euler (thetaPotential ξ)) *
      s.numerator m G)) =
      (s.value m G).1 - pair (Walls.weight ξ) (s.value m G) / (kappa * (d.τ - u)) := by
  let F := s.numerator m G
  have hF := s.continuous_numerator m eG
  let c := (d.τ - u)⁻¹
  let T := coeff m (euler (thetaPotential ξ) * F)
  have hc : Continuous T := by
    change Continuous (coeff m (euler (thetaPotential ξ) * F))
    rw [euler_thetaPotential, coeff_mul]
    change Continuous (fun z ↦ (∑ q ∈ Finset.antidiagonal m,
      coeff q.1 (thetaPotential (Walls.weight ξ)) * coeff q.2 F) z)
    simp only [Finset.sum_apply]
    exact continuous_finsetSum (Finset.antidiagonal m) fun q _ ↦
      ((smooth_thetaPotential (Walls.weight ξ) q.1).continuous.mul (hF q.2))
  have he := s.euler_thetaPotential_mean eG m ξ
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul]
  change torusMean d (coeff m F + c • T) = _
  rw [torusMean_add d (hF m) (hc.const_smul c),
    torusMean_smul]
  change torusMean d (coeff m F) + c • torusMean d (coeff m (euler (thetaPotential ξ) * F)) = _
  rw [he, smul_eq_mul, div_eq_mul_inv, mul_inv]
  dsimp only [c, value, F]
  ring

end FormalNeighborhoods
