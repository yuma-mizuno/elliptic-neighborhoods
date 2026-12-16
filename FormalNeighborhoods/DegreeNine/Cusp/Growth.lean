module

public import FormalNeighborhoods.DegreeNine.Fourier.Rationality
import Mathlib.Topology.Order.Compact

/-!
# Cusp growth of holomorphic wall components

Meromorphy in a ramified cusp coordinate implies an exponential bound in
the imaginary part of the period. At a fixed height this bound can be taken
uniform over the reduced components and over the real part of the period.
-/

public section
noncomputable section
namespace DegreeNine

open Function Filter UpperHalfPlane TauCeti.UpperHalfPlane
open scoped Topology Manifold

/-- Meromorphy allows exponential growth uniformly in the real direction. -/
theorem norm_le_exp_of_meromorphic_cusp {f : ℍ → ℂ}
    (hPer : Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hHol : MDiff f)
    (hM : MeromorphicAt (UpperHalfPlane.cuspFunction 1 f) 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ Real.exp (B*τ.im) := by
  obtain ⟨k,hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction 1 f
  let g (τ : ℍ) := Periodic.qParam 1 τ ^ k * f τ
  have hgper : Periodic (g ∘ UpperHalfPlane.ofComplex) 1 := periodic_qParam_pow_mul_comp_ofComplex hPer k
  have hghol : MDiff g :=
    ((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow k).mul hHol
  have hga : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 g) 0 := analyticAt_cuspFunction_qParam_pow_mul hM hk
  have hgb : IsBoundedAtImInfty g := by
    refine ((hga.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).isBigO_one ℝ).congr_left
      fun τ ↦ ?_
    exact eq_cuspFunction τ one_ne_zero hgper
  let R := Real.exp (-2*Real.pi)
  have hR : R < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hc : ContinuousOn (fun z ↦ ‖UpperHalfPlane.cuspFunction 1 g z‖) (Metric.closedBall 0 R) :=
    ((differentiableOn_cuspFunction_ball one_pos hgper hghol hgb).mono
      (Metric.closedBall_subset_ball hR)).continuousOn.norm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hc
  let C₀ := max C 1
  have hC₀ : 0 < C₀ := zero_lt_one.trans_le (le_max_right ..)
  let B := C₀+2*Real.pi*k
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,fun τ hτ ↦ ?_⟩
  let q := Periodic.qParam 1 (τ : ℂ)
  have hq : q ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, Periodic.norm_qParam, div_one]
    exact Real.exp_le_exp.mpr (by dsimp [R]; nlinarith [Real.pi_pos])
  have hBound : ‖g τ‖ ≤ C₀ := (hC ⟨q,hq,congrArg norm (eq_cuspFunction τ one_ne_zero hgper)⟩).trans
    (le_max_left ..)
  have hPow : ‖q‖^k = Real.exp (-(2*Real.pi*k)*τ.im) := by
    rw [Periodic.norm_qParam, div_one, ← Real.exp_natCast_mul, UpperHalfPlane.coe_im]
    congr 1
    ring
  change ‖q^k*f τ‖ ≤ C₀ at hBound
  rw [norm_mul,norm_pow,hPow] at hBound
  calc
    ‖f τ‖ ≤ C₀ * Real.exp ((2*Real.pi*k)*τ.im) := by
      have h : ‖f τ‖ ≤ C₀ / Real.exp (-(2*Real.pi*k)*τ.im) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact hBound)
      rwa [div_eq_mul_inv, ← Real.exp_neg, neg_mul, neg_neg] at h
    _ ≤ Real.exp (B*τ.im) := by
      have hce : C₀ ≤ Real.exp (C₀*τ.im) := by
        have hle : C₀ ≤ C₀*τ.im := le_mul_of_one_le_right hC₀.le hτ
        linarith [Real.add_one_le_exp (C₀*τ.im)]
      calc
        _ ≤ Real.exp (C₀*τ.im) * Real.exp ((2*Real.pi*k)*τ.im) :=
          mul_le_mul_of_nonneg_right hce (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [B]; ring

/-- A fixed reduced wall component is exponentially bounded as the imaginary part of the period
grows, uniformly in its real part. -/
theorem g_cusp_growth (m : ℕ) (k : Fin m) :
    ∃ B : ℝ, 0 < B ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖g τ m k‖ ≤ Real.exp (B*τ.im) := by
  obtain ⟨hPer,hM,-⟩ := fourier_expansion m k
  obtain ⟨B,hB,hGrowth⟩ := norm_le_exp_of_meromorphic_cusp hPer (untwist_mdifferentiable k (holomorphic m k)) hM
  let p : ℝ := phase m k.val
  refine ⟨B+2*Real.pi*|p|,by positivity,fun τ hτ ↦ ?_⟩
  let t : ℍ := ⟨τ,zero_lt_one.trans_le hτ⟩
  have he : ‖Periodic.qParam 1 (-(phase m k.val : ℂ)*τ)‖ = Real.exp (2*Real.pi*p*τ.im) := by
    rw [Periodic.norm_qParam,div_one]
    congr 1
    simp only [p,neg_mul,Complex.neg_im,Complex.mul_im,Complex.ratCast_re,Complex.ratCast_im]
    ring
  have hg := hGrowth t hτ
  change ‖Periodic.qParam 1 (-(phase m k.val : ℂ)*τ)*g τ m k‖ ≤ Real.exp (B*τ.im) at hg
  rw [norm_mul,he,mul_comm] at hg
  refine ((le_div_iff₀ (Real.exp_pos _)).mpr hg).trans ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hp : -p ≤ |p| := neg_le_abs _
  nlinarith [mul_nonneg (sub_nonneg.mpr hp)
    (mul_nonneg (show 0 ≤ (2 : ℝ)*Real.pi by positivity) (zero_le_one.trans hτ))]

/-- A single exponential bound can be used for every component of one height. -/
theorem g_cusp_growth_uniform (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : Fin m) (τ : ℂ), 1 ≤ τ.im → ‖g τ m k‖ ≤ Real.exp (B*τ.im) := by
  choose B hB hGrowth using fun k : Fin m ↦ g_cusp_growth m k
  let C := 1 + ∑ k : Fin m, B k
  have hsum : 0 ≤ ∑ k : Fin m, B k := Finset.sum_nonneg fun k _ ↦ (hB k).le
  refine ⟨C,by dsimp [C]; linarith,fun k τ hτ ↦ (hGrowth k τ hτ).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hK : B k ≤ ∑ k : Fin m, B k := Finset.single_le_sum (fun i _ ↦ (hB i).le) (Finset.mem_univ _)
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (zero_le_one.trans hτ)

end DegreeNine
