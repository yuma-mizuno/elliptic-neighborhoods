module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-! Time primitives of families of entire functions. -/

public section
noncomputable section

namespace EllipticNeighborhoods

open Complex MeasureTheory Set
open scoped Interval ContDiff

/-- In a jointly continuous family of entire functions, the complex derivative is jointly
continuous in the parameter and the complex variable. -/
theorem continuous_deriv_family {P : Type*} [TopologicalSpace P] {f : P × ℂ → ℂ}
    (hf : Continuous f) (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ ↦ f (p, z))) :
    Continuous (fun q : P × ℂ ↦ deriv (fun z : ℂ ↦ f (q.1, z)) q.2) := by
  let g : (P × ℂ) × ℝ → ℂ := fun q ↦
    (circleMap 0 1 q.2 * I) *
      ((1 / (circleMap 0 1 q.2) ^ 2) * f (q.1.1, q.1.2 + circleMap 0 1 q.2))
  have hg : Continuous g := by
    have hc : Continuous (fun q : (P × ℂ) × ℝ ↦ circleMap 0 1 q.2) :=
      (continuous_circleMap 0 1).comp continuous_snd
    have hz (q : (P × ℂ) × ℝ) : (circleMap 0 1 q.2) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      exact fun he ↦ by
        have hnorm := congrArg norm he
        simp at hnorm
    exact (hc.mul continuous_const).mul
      ((continuous_const.div (hc.pow 2) hz).mul
        (hf.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add hc))))
  let c : ℂ := 2 * Real.pi * I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have he (q : P × ℂ) :
      deriv (fun z : ℂ ↦ f (q.1, z)) q.2 = c⁻¹ * (∫ θ in 0..2 * Real.pi, g (q, θ)) := by
    have h := (hd q.1).differentiableOn.deriv_eq_smul_circleIntegral
      (c := q.2) (R := 1) zero_lt_one
    unfold circleIntegral at h
    have hg' (θ : ℝ) : circleMap q.2 1 θ = q.2 + circleMap 0 1 θ := by
      simp [circleMap]
    have hi : (∫ θ in 0..2 * Real.pi, g (q, θ)) = c * deriv (fun z : ℂ ↦ f (q.1, z)) q.2 := by
      simpa only [deriv_circleMap, smul_eq_mul, hg', add_sub_cancel_left, g, c] using h
    rw [hi, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun q θ ↦ g (q, θ)) hg 0 (2 * Real.pi)).const_mul _

private theorem continuous_fderiv_family {P : Type*} [TopologicalSpace P] {f : P × ℂ → ℂ}
    (hf : Continuous f) (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ ↦ f (p, z))) :
    Continuous (fun q : P × ℂ ↦ fderiv ℂ (fun z : ℂ ↦ f (q.1, z)) q.2) := by
  have he (q : P × ℂ) :
      fderiv ℂ (fun z : ℂ ↦ f (q.1, z)) q.2 =
        ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun z : ℂ ↦ f (q.1, z)) q.2) :=
    ((hd q.1 q.2).hasDerivAt).hasFDerivAt.fderiv
  simp_rw [he]
  exact (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp (continuous_deriv_family hf hd)

/-- Integrating a jointly continuous family of entire functions over a real interval
preserves holomorphy. The formula holds for both orientations of the interval. -/
theorem deriv_parametricPrimitive {f : ℝ × ℂ → ℂ} (hf : Continuous f)
    (hd : ∀ t : ℝ, Differentiable ℂ (fun z : ℂ ↦ f (t, z))) (a b : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ t in a..b, f (t, w))
      (∫ t in a..b, deriv (fun w : ℂ ↦ f (t, w)) z) z := by
  let F := fun w : ℂ ↦ fun t : ℝ ↦ f (t, w)
  have hF : Continuous F.uncurry := hf.comp continuous_swap
  have hFD : Continuous (fun q : ℂ × ℝ ↦ fderiv ℂ (fun w : ℂ ↦ f (q.2, w)) q.1) :=
    (continuous_fderiv_family hf hd).comp continuous_swap
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (f := F) (x₀ := z) (u := univ) (Filter.univ_mem) (a := a) (b := b) (μ := volume)
    hF.continuousOn (fun t _ ↦ (hd t).differentiableOn) hFD.continuousOn
  refine h.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · simp only [F, fderiv_apply_one_eq_deriv]
  · exact (hFD.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- Differentiating the holomorphic variable preserves jointly smooth dependence on all
the parameters. -/
theorem contDiff_deriv_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ ↦ f (p, z))) :
    ContDiff ℝ ∞ (fun q : P × ℂ ↦ deriv (fun z : ℂ ↦ f (q.1, z)) q.2) := by
  have hcur : ContDiff ℝ ∞ (fun p : (P × ℂ) × ℂ ↦ f (p.1.1, p.2)) :=
    hf.comp (by fun_prop)
  have hc : ContDiff ℝ ∞ (fun q : P × ℂ ↦ fderiv ℝ (fun z : ℂ ↦ f (q.1, z)) q.2) :=
    ContDiff.fderiv (f := fun q z ↦ f (q.1, z)) hcur contDiff_snd (by simp)
  have he (q : P × ℂ) :
      fderiv ℝ (fun z : ℂ ↦ f (q.1, z)) q.2 1 = deriv (fun z : ℂ ↦ f (q.1, z)) q.2 := by
    rw [((hd q.1 q.2).hasDerivAt.complexToReal_fderiv).fderiv]
    simp
  simpa only [he] using hc.clm_apply (contDiff_const (c := (1 : ℂ)))

theorem fderiv_family_right {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℂ → ℂ} {q : P × ℂ} (h : DifferentiableAt ℝ f q) (w : ℂ) :
    fderiv ℝ (fun z : ℂ ↦ f (q.1, z)) q.2 w = fderiv ℝ f q (0, w) := by
  have hI : HasFDerivAt (fun z : ℂ ↦ (q.1, z)) (ContinuousLinearMap.inr ℝ P ℂ) q.2 := by
    simpa only [ContinuousLinearMap.inr, id_eq] using
      (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hd := h.hasFDerivAt.comp q.2 hI
  change HasFDerivAt (fun z : ℂ ↦ f (q.1, z)) _ q.2 at hd
  rw [hd.fderiv]
  rfl

theorem fderiv_direction_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (p u v : E) :
    fderiv ℝ (fun q ↦ fderiv ℝ f q u) p v =
      fderiv ℝ (fun q ↦ fderiv ℝ f q v) p u := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p := hc.differentiable one_ne_zero p
  simp [fderiv_clm_apply hd (differentiableAt_const _), ContinuousLinearMap.flip_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u

theorem real_fderiv_of_holomorphic {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) (w : ℂ) :
    fderiv ℝ F z w = w * deriv F z := by
  rw [h.hasDerivAt.complexToReal_fderiv.fderiv]
  simp [smul_eq_mul, mul_comm]

/-- Real parameter derivatives of a smooth family of entire functions are entire. -/
theorem differentiable_family_direction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p : P, Differentiable ℂ (fun z : ℂ ↦ f (p, z))) (p v : P) :
    Differentiable ℂ (fun z : ℂ ↦ fderiv ℝ f (p, z) (v, 0)) := by
  let g (q : P × ℂ) := fderiv ℝ f q (v, 0)
  let D (w : ℂ) (q : P × ℂ) := fderiv ℝ f q (0, w)
  have hdF : ∀ w : P × ℂ, DifferentiableAt ℝ f w := fun _ ↦ hf.differentiable (by simp) _
  have hD (q : P × ℂ) : D I q = I * D 1 q := by
    unfold D
    rw [← fderiv_family_right (hdF q) I, ← fderiv_family_right (hdF q) 1,
      real_fderiv_of_holomorphic (hd q.1 q.2) I, real_fderiv_of_holomorphic (hd q.1 q.2) 1, one_mul]
  have hg : ContDiff ℝ ∞ g :=
    (hf.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  intro z
  let q := (p, z)
  have hgr : DifferentiableAt ℝ g q := hg.differentiable (by simp) q
  have hgz : DifferentiableAt ℝ (fun z : ℂ ↦ g (p, z)) z :=
    hgr.comp z ((differentiableAt_const p).prodMk differentiableAt_id)
  apply (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hgz).mpr
  suffices hi : fderiv ℝ (fun z : ℂ ↦ g (p, z)) z I =
      I * fderiv ℝ (fun z : ℂ ↦ g (p, z)) z 1 by
    refine (TauCeti.conjWirtingerDeriv_apply_one_eq_of_fderiv_one_add_I_smul_fderiv_I_eq ?_).trans (smul_zero _)
    rw [hi, smul_eq_mul]
    linear_combination fderiv ℝ (fun z : ℂ ↦ g (p, z)) z 1 * I_sq
  change fderiv ℝ (fun z : ℂ ↦ g (q.1, z)) q.2 I = I * fderiv ℝ (fun z : ℂ ↦ g (q.1, z)) q.2 1
  rw [fderiv_family_right hgr I, fderiv_family_right hgr 1]
  change fderiv ℝ (fun q ↦ fderiv ℝ f q (v, 0)) q (0, I) =
    I * fderiv ℝ (fun q ↦ fderiv ℝ f q (v, 0)) q (0, 1)
  rw [fderiv_direction_comm hf q (v, 0) (0, I), fderiv_direction_comm hf q (v, 0) (0, 1)]
  change fderiv ℝ (D I) q (v, 0) = I * fderiv ℝ (D 1) q (v, 0)
  rw [funext hD]
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hcd : ContDiff ℝ 1 (D 1) := hc.clm_apply contDiff_const
  have h1 : DifferentiableAt ℝ (D 1) q := hcd.differentiable one_ne_zero q
  rw [fderiv_const_mul h1]
  simp [smul_eq_mul]

end EllipticNeighborhoods
