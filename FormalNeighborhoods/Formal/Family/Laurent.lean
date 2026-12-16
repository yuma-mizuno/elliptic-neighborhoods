module

public import FormalNeighborhoods.Formal.Family.Calculus
import TauCeti.Analysis.Complex.Laurent.Periodic
import TauCeti.Analysis.Fourier.Decay
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Laurent expansions with analytic parameters

Periodic Laurent coefficients and locally uniformly convergent Laurent expansions depend analytically on the parameter. These estimates apply to families of periodic solutions of deck equations.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open LaurentDifference Filter Function MeasureTheory
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
theorem periodicLaurentCoeff_eq_integral {R : ℂ → ℂ} (pR : Periodic R 1) (j : ℤ) :
    periodicLaurentCoeff R j = ∫ x : ℝ in 0..1, Complex.exp (kappa * (j : ℂ) * x) * R x := by
  have hp : Periodic R ((1 : ℝ) : ℂ) := by simpa only [Complex.ofReal_one] using pR
  rw [periodicLaurentCoeff, TauCeti.circleLaurentCoeff_cuspFunction_eq_fourierCoeffOn zero_lt_one hp]
  have h : TauCeti.twistedFourierCoeff 0 R (-j) =
      AddCircle.fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun x : ℝ ↦ R x) (-j) := by
    simp [TauCeti.twistedFourierCoeff_def]
  rw [← h, TauCeti.twistedFourierCoeff_eq_integral]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [kappa, Complex.ofReal_zero, add_zero, Int.cast_neg]
  congr 2
  ring

theorem periodicLaurentCoeff_analyticAt {R : P → ℂ → ℂ} {τ : P}
    (hR : ∀ z, AnalyticAt ℂ (fun p : P × ℂ ↦ R p.1 p.2) (τ,z))
    (pR : ∀ᶠ t in 𝓝 τ, Periodic (R t) 1) (j : ℤ) :
    AnalyticAt ℂ (fun t ↦ periodicLaurentCoeff (R t) j) τ := by
  have hA (z : ℂ) : AnalyticAt ℂ
      (fun p : P × ℂ ↦ Complex.exp (kappa * (j : ℂ) * p.2) * R p.1 p.2) (τ,z) :=
    ((analyticAt_const.mul analyticAt_snd).cexp : AnalyticAt ℂ
      (fun p : P × ℂ ↦ Complex.exp (kappa * (j : ℂ) * p.2)) (τ,z)).mul (hR z)
  exact (analyticAt_period_integral hA).congr
    (pR.mono fun t ht ↦ (periodicLaurentCoeff_eq_integral ht j).symm)

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
private theorem uniform_line_bound {R : P → ℂ → ℂ} {τ : P}
    (hR : ∀ z, ContinuousAt (fun p : P × ℂ ↦ R p.1 p.2) (τ,z)) (s : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 τ, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖R t ((x : ℂ)+s)‖ ≤ C := by
  have hC (x : ℝ) : ContinuousAt (fun p : ℝ ↦ R τ ((p : ℂ)+s)) x := by
    have hp : ContinuousAt (fun p : ℝ ↦ (τ,(p : ℂ)+s)) x :=
      continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.add_const _)
    exact ContinuousAt.comp (g := fun p : P × ℂ ↦ R p.1 p.2)
      (f := fun p : ℝ ↦ (τ,(p : ℂ)+s)) (hR ((x : ℂ)+s)) hp
  obtain ⟨C, hbound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun x (_ : x ∈ Set.Icc (0 : ℝ) 1) ↦ (hC x).continuousWithinAt)
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hbound 0 (by simp))
  refine ⟨C+1, by linarith, ?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro x hx
  have hp : ContinuousAt (fun p : P × ℝ ↦ (p.1,(p.2 : ℂ)+s)) (τ,x) :=
    continuousAt_fst.prodMk ((Complex.continuous_ofReal.continuousAt.comp
      continuousAt_snd).add_const s)
  have he : ContinuousAt (fun p : P × ℝ ↦ ‖R p.1 ((p.2 : ℂ)+s)‖) (τ,x) :=
    (ContinuousAt.comp (g := fun p : P × ℂ ↦ R p.1 p.2)
      (f := fun p : P × ℝ ↦ (p.1,(p.2 : ℂ)+s)) (hR ((x : ℂ)+s)) hp).norm
  have hlt : ‖R τ ((x : ℂ)+s)‖ < C+1 := by linarith [hbound x hx]
  exact (he.eventually (Iio_mem_nhds hlt)).mono fun _ ht ↦ ht.le

theorem shifted_coeff_bound {R : ℂ → ℂ} (hR : Differentiable ℂ R) (pR : Periodic R 1)
    {C : ℝ} (y : ℝ) (hy : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖R ((x : ℂ) + y*Complex.I)‖ ≤ C)
    (j : ℤ) :
    ‖periodicLaurentCoeff R j‖ ≤ C * Real.exp (-(2 * Real.pi * (j : ℝ) * y)) := by
  let F (z : ℂ) := Complex.exp (kappa * (j : ℂ) * z) * R z
  have hFp : Periodic F ((1 : ℝ) : ℂ) := by
    intro z
    rw [Complex.ofReal_one]
    dsimp only [F]
    rw [mul_add, mul_one, Complex.exp_add, mul_comm kappa,
      show Complex.exp ((j : ℂ) * kappa) = 1 from Complex.exp_int_mul_two_pi_mul_I j, mul_one, pR]
  have hFd : Differentiable ℂ F := (by fun_prop : Differentiable ℂ
    (fun z : ℂ ↦ Complex.exp (kappa * (j : ℂ) * z))).mul hR
  have hshift := hFp.intervalIntegral_comp_add_eq_of_differentiable hFd (y*Complex.I)
  rw [periodicLaurentCoeff_eq_integral pR, ← show (∫ x : ℝ in 0..1, F x) =
      ∫ x : ℝ in 0..1, Complex.exp (kappa * (j : ℂ) * x) * R x from rfl, ← hshift]
  have hnorm (x : ℝ) :
      ‖Complex.exp (kappa * (j : ℂ) * ((x : ℂ) + y*Complex.I))‖ =
        Real.exp (-(2 * Real.pi * (j : ℝ) * y)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [kappa, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
  have hEst := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun x ↦ F ((x : ℂ)+y*Complex.I))
    (C := C * Real.exp (-(2 * Real.pi * (j : ℝ) * y))) (fun x hx ↦ by
      dsimp only [F]
      rw [norm_mul, hnorm, mul_comm]
      have hx' : x ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hx
      exact mul_le_mul_of_nonneg_right (hy x ⟨hx'.1.le, hx'.2⟩) (Real.exp_pos _).le)
  simpa using hEst

omit [FiniteDimensional ℂ P] in
/-- Faster-than-exponential Fourier decay is uniform for periods in a neighborhood
of a point where the periodic function is jointly analytic. -/
theorem periodicLaurentCoeff_locally_bounded {R : P → ℂ → ℂ} {τ : P}
    (hR : ∀ z, AnalyticAt ℂ (fun p : P × ℂ ↦ R p.1 p.2) (τ,z))
    (hEntire : ∀ᶠ t in 𝓝 τ, Differentiable ℂ (R t) ∧ Periodic (R t) 1)
    {B : ℝ} (hB : 1 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 τ, ∀ j : ℤ, ‖periodicLaurentCoeff (R t) j‖ * B^j.natAbs ≤ C := by
  let y := Real.log B / (2 * Real.pi)
  have hy : 2 * Real.pi * y = Real.log B := by
    dsimp [y]
    field_simp [Real.two_pi_pos.ne']
  obtain ⟨Cpos, hCpos, hpos⟩ := uniform_line_bound (fun z ↦ (hR z).continuousAt) (y * Complex.I)
  obtain ⟨Cneg, _, hneg⟩ := uniform_line_bound (fun z ↦ (hR z).continuousAt) ((-y) * Complex.I)
  refine ⟨max Cpos Cneg, hCpos.trans (le_max_left _ _), ?_⟩
  filter_upwards [hEntire, hpos, hneg] with t ht htpos htneg
  intro j
  have hpow : B^j.natAbs = Real.exp ((j.natAbs : ℝ) * Real.log B) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have hnorm : ‖periodicLaurentCoeff (R t) j‖ ≤
      max Cpos Cneg * Real.exp (-((j.natAbs : ℝ) * Real.log B)) := by
    rcases le_or_gt 0 j with hj | hj
    · have hJ := congrArg (fun u : ℤ ↦ (u : ℝ)) (Int.ofNat_natAbs_of_nonneg hj)
      simp only [Int.cast_natCast] at hJ
      have hex : -(2 * Real.pi * (j : ℝ) * y) = -((j.natAbs : ℝ) * Real.log B) := by
        rw [hJ, ← hy]
        ring
      rw [← hex]
      exact shifted_coeff_bound ht.1 ht.2 y
        (fun x hx ↦ (htpos x hx).trans (le_max_left Cpos Cneg)) j
    · have hJ := congrArg (fun u : ℤ ↦ (u : ℝ)) (Int.ofNat_natAbs_of_nonpos hj.le)
      simp only [Int.cast_natCast, Int.cast_neg] at hJ
      have hex : -(2 * Real.pi * (j : ℝ) * (-y)) = -((j.natAbs : ℝ) * Real.log B) := by
        rw [hJ, ← hy]
        ring
      rw [← hex]
      exact shifted_coeff_bound ht.1 ht.2 (-y)
        (fun x hx ↦ by simpa only [Complex.ofReal_neg] using (htneg x hx).trans (le_max_right Cpos Cneg)) j
  calc
    _ ≤ max Cpos Cneg * Real.exp (-((j.natAbs : ℝ) * Real.log B)) * B^j.natAbs :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by rw [hpow, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem analyticAt_tsum_on {ι : Type*} {F : ι → P → ℂ} {u : ι → ℝ} {S : Set P}
    {p : P} (hS : IsOpen S) (hp : p ∈ S) (hu : Summable u)
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) S) (hFu : ∀ j q, q ∈ S → ‖F j q‖ ≤ u j) :
    AnalyticAt ℂ (fun q ↦ ∑' j, F j q) p := by
  have hc := continuousOn_tsum (fun j ↦ (hF j).continuousOn) hu hFu
  refine hc.analyticAt_of_lineDifferentiableAt (hS.mem_nhds hp) fun q hq v ↦ ?_
  let L (w : ℂ) := q + w • v
  let S' := L ⁻¹' S
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hS' : IsOpen S' := hS.preimage hL.continuous
  have hin : (0 : ℂ) ∈ S' := by simpa [S', L] using hq
  have hd j : DifferentiableOn ℂ (fun w ↦ F j (L w)) S' :=
    ((hF j).differentiableOn.comp hL.differentiableOn (fun _ hw ↦ hw))
  have hSum := Complex.differentiableOn_tsum_of_summable_norm hu hd hS' fun j w hw ↦ hFu j (L w) hw
  exact hSum.differentiableAt (hS'.mem_nhds hin)

private theorem norm_exp_laurent_le {B : ℝ} {z : ℂ}
    (hB₁ : ‖Complex.exp (kappa*z)‖ ≤ B) (hB₂ : ‖Complex.exp (kappa*z)‖⁻¹ ≤ B) (j : ℤ) :
    ‖Complex.exp (kappa*z)^(-j)‖ ≤ B^j.natAbs := by
  rw [norm_zpow]
  by_cases hj : 0 ≤ j
  · rw [← inv_zpow', ← Int.ofNat_natAbs_of_nonneg hj, zpow_natCast]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hB₂ _
  · rw [← Int.ofNat_natAbs_of_nonpos (not_le.mp hj).le, zpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) hB₁ _

theorem jointly_analyticAt_laurentSum {k : P → ℤ → ℂ} {τ : P} {z : ℂ} {S : Set P}
    (hS : IsOpen S) (hτ : τ ∈ S)
    (hk : ∀ j, AnalyticOnNhd ℂ (fun t ↦ k t j) S)
    (hbound : ∀ B, 1 < B → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in 𝓝 τ, ∀ j, ‖k t j‖ * B^j.natAbs ≤ C) :
    AnalyticAt ℂ (fun p : P × ℂ ↦ laurentSum (k p.1) (Complex.exp (kappa*p.2))) (τ,z) := by
  let q (w : ℂ) := Complex.exp (kappa*w)
  let B := 2 + max ‖q z‖ ‖q z‖⁻¹
  have hB : 1 < B := by dsimp [B]; linarith [le_max_left ‖q z‖ ‖q z‖⁻¹, norm_nonneg (q z)]
  have h2B : 1 < 2*B := by linarith
  obtain ⟨C, hC, hCbound⟩ := hbound (2*B) h2B
  obtain ⟨O, hOsub, hOopen, hOmem⟩ := mem_nhds_iff.mp hCbound
  let W := {w : ℂ | ‖q w‖ < B ∧ ‖q w‖⁻¹ < B}
  have hq : Continuous q := by unfold q; fun_prop
  have hW : IsOpen W := (isOpen_lt hq.norm continuous_const).inter
    (isOpen_lt (hq.norm.inv₀ (fun _ ↦ norm_ne_zero_iff.mpr (Complex.exp_ne_zero _))) continuous_const)
  have hz : z ∈ W := by
    change ‖q z‖ < B ∧ ‖q z‖⁻¹ < B
    constructor <;> dsimp [B] <;> linarith [le_max_left ‖q z‖ ‖q z‖⁻¹, le_max_right ‖q z‖ ‖q z‖⁻¹]
  let F (j : ℤ) (p : P × ℂ) := k p.1 j * q p.2^(-j)
  have hF (j : ℤ) : AnalyticOnNhd ℂ (F j) ((S ∩ O) ×ˢ W) := by
    intro p hp
    have h₁ : AnalyticAt ℂ (fun p : P × ℂ ↦ k p.1 j) p :=
      (hk j p.1 hp.1.1).comp (g := fun t ↦ k t j) ((ContinuousLinearMap.fst ℂ P ℂ).analyticAt p)
    have h₂ : AnalyticAt ℂ (fun p : P × ℂ ↦ q p.2) p :=
      (analyticAt_const.mul ((ContinuousLinearMap.snd ℂ P ℂ).analyticAt p)).cexp
    exact h₁.mul (h₂.zpow (Complex.exp_ne_zero _))
  have hgeom : Summable (fun j : ℤ ↦ (1/2 : ℝ)^j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have hFu (j : ℤ) (p : P × ℂ) (hp : p ∈ (S ∩ O) ×ˢ W) :
      ‖F j p‖ ≤ C * (1/2 : ℝ)^j.natAbs := by
    have hpw : ‖q p.2‖ < B ∧ ‖q p.2‖⁻¹ < B := hp.2
    have hnorm := norm_exp_laurent_le hpw.1.le hpw.2.le j
    have h := hOsub hp.1.2 j
    rw [mul_pow, mul_left_comm, mul_comm ((2 : ℝ)^j.natAbs),
      ← le_div_iff₀ (by positivity : 0 < (2 : ℝ)^j.natAbs), div_eq_mul_inv, ← inv_pow] at h
    change ‖k p.1 j * q p.2^(-j)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans (by simpa only [one_div] using h)
  exact analyticAt_tsum_on ((hS.inter hOopen).prod hW) ⟨⟨hτ,hOmem⟩,hz⟩
    (hgeom.mul_left C) hF hFu

end FormalNeighborhoods
