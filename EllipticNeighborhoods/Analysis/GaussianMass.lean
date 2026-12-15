module

public import EllipticNeighborhoods.Geometry.Atlas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The complex Gaussian and its mass on the vertical parameter line. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter MeasureTheory Set
open scoped Topology

/-- The imaginary distance between the two periods, divided by `2i`. -/
def gaussianY (τ u : ℂ) : ℂ := (τ - u) / (2 * Complex.I)

/-- The Gaussian with positive real normalization on the vertical line. -/
def rho (D : ℝ) (τ u : ℂ) (z : ℝ) : ℂ :=
  (Real.sqrt (2 * D) : ℂ) * Complex.sqrt (gaussianY τ u) *
    Complex.exp ((Real.pi : ℂ) * Complex.I * D * (τ - u) * (z : ℂ) ^ 2)

/-- The real Gaussian of width parameter `b`, evaluated at displacement `z`. -/
def gaussianDensity (b z : ℝ) : ℝ := Real.sqrt b * Real.exp (-Real.pi * b * z ^ 2)

/-- The parameter on the line directly below the real part of the upper period. -/
def verticalParameter (τ : ℂ) (β : ℝ) : ℂ := (τ.re : ℂ) - (β : ℂ) * Complex.I

theorem gaussianY_re (τ u : ℂ) : (gaussianY τ u).re = (τ.im - u.im) / 2 := by
  simp [gaussianY, Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem gaussianY_sqrt_deriv {τ u : ℂ} (h : u.im < τ.im) :
    HasDerivAt (fun v ↦ Complex.sqrt (gaussianY τ v))
      (-Complex.sqrt (gaussianY τ u) / (2 * (τ - u))) u := by
  have hY : HasDerivAt (gaussianY τ) (-(1 : ℂ) / (2 * Complex.I)) u :=
    ((hasDerivAt_id u).const_sub τ).div_const _
  have hYre : 0 < (gaussianY τ u).re := by rw [gaussianY_re]; positivity
  have hYne : gaussianY τ u ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hYre
    exact lt_irrefl _ hYre
  have hT : τ - u ≠ 0 := by
    intro he
    exact hYne (by simp [gaussianY, he])
  have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hYre))).comp u hY
  have hexp := (hlog.div_const 2).cexp
  refine (hexp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hY.continuousAt.eventually_ne hYne] with v hv
    exact sqrt_eq_exp hv
  · rw [sqrt_eq_exp hYne]
    simp only [Function.comp_apply, gaussianY]
    have hi := Complex.I_ne_zero
    field_simp [hT, hi]

theorem rho_deriv_s (D : ℝ) (τ u : ℂ) (z : ℝ) :
    HasDerivAt (rho D τ u)
      (kappa * D * (τ - u) * (z : ℂ) * rho D τ u z) z := by
  have hz : HasDerivAt ((↑) : ℝ → ℂ) 1 z := (hasDerivAt_id (z : ℂ)).comp_ofReal
  have h := (((hz.fun_pow 2).const_mul ((Real.pi : ℂ) * Complex.I * D * (τ - u))).cexp)
    |>.const_mul ((Real.sqrt (2 * D) : ℂ) * Complex.sqrt (gaussianY τ u))
  refine h.congr_deriv ?_
  simp [rho, kappa]
  ring

/-- The derivative in the lower period is a derivative in the real displacement. -/
theorem rho_deriv (D : ℝ) {τ u : ℂ} (h : u.im < τ.im) (z : ℝ) :
    HasDerivAt (fun v ↦ rho D τ v z)
      (deriv (fun s : ℝ ↦ -(s : ℂ) * rho D τ u s / (2 * (τ - u))) z) u := by
  have hT : τ - u ≠ 0 := by
    intro he
    have him := congrArg Complex.im (sub_eq_zero.mp he)
    linarith
  have hroot := (gaussianY_sqrt_deriv h).const_mul (Real.sqrt (2 * D) : ℂ)
  have he := ((((hasDerivAt_id u).const_sub τ).const_mul
    ((Real.pi : ℂ) * Complex.I * D)).mul_const ((z : ℂ) ^ 2)).cexp
  have hz : HasDerivAt ((↑) : ℝ → ℂ) 1 z := (hasDerivAt_id (z : ℂ)).comp_ofReal
  have hs := (hz.neg.mul (rho_deriv_s D τ u z)).div_const (2 * (τ - u))
  change HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * rho D τ u s / (2 * (τ - u))) _ z at hs
  rw [hs.deriv]
  refine (hroot.mul he).congr_deriv ?_
  simp only [rho, kappa, id_eq, Pi.neg_apply]
  field_simp [hT]

theorem sub_verticalParameter (τ : ℂ) (β : ℝ) :
    τ - verticalParameter τ β = ((τ.im + β : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [verticalParameter, Complex.mul_re, Complex.mul_im]

theorem rho_vertical {D : ℝ} (hD : 0 ≤ D) {τ : ℂ} {β : ℝ}
    (hβ : 0 ≤ τ.im + β) (z : ℝ) :
    rho D τ (verticalParameter τ β) z = (gaussianDensity (D * (τ.im + β)) z : ℂ) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hY : gaussianY τ (verticalParameter τ β) = (((τ.im + β) / 2 : ℝ) : ℂ) := by
    rw [gaussianY, sub_verticalParameter]
    push_cast
    field_simp
  unfold rho gaussianDensity
  rw [hY, sub_verticalParameter,
    Complex.sqrt_of_nonneg (by exact_mod_cast (show 0 ≤ (τ.im + β) / 2 by positivity))]
  simp only [Complex.ofReal_re]
  have hroot : Real.sqrt (2 * D) * Real.sqrt ((τ.im + β) / 2) =
      Real.sqrt (D * (τ.im + β)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [← Complex.ofReal_mul, hroot]
  push_cast
  congr 2
  linear_combination ((Real.pi : ℂ) * D * ((τ.im : ℂ) + β) * (z : ℂ) ^ 2) *
    Complex.I_sq

theorem gaussianDensity_nonneg (b z : ℝ) : 0 ≤ gaussianDensity b z := by
  unfold gaussianDensity
  positivity

theorem integrable_gaussianDensity {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Integrable (fun s : ℝ ↦ gaussianDensity b (s - c)) := by
  have h : Integrable (gaussianDensity b) := by
    change Integrable (fun s : ℝ ↦ Real.sqrt b * Real.exp (-Real.pi * b * s ^ 2))
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hb)).const_mul (Real.sqrt b)
  simpa only [sub_eq_add_neg] using h.comp_add_right (-c)

/-- The total mass is one for every center and every positive width parameter. -/
theorem rho_mass {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∫ s : ℝ, gaussianDensity b (s - c) = 1 := by
  rw [show (fun s : ℝ ↦ gaussianDensity b (s - c)) =
      (fun s : ℝ ↦ gaussianDensity b (s + -c)) by simp [sub_eq_add_neg],
    integral_add_right_eq_self]
  unfold gaussianDensity
  rw [integral_const_mul, show (fun s : ℝ ↦ Real.exp (-Real.pi * b * s ^ 2)) =
      (fun s : ℝ ↦ Real.exp (-(Real.pi * b) * s ^ 2)) by simp only [neg_mul],
    integral_gaussian]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show Real.pi / (Real.pi * b) = b⁻¹ by field_simp,
    ← Real.sqrt_mul hb.le, mul_inv_cancel₀ hb.ne', Real.sqrt_one]

/-- A uniform mass bound on any measurable region at distance at least `δ` from the center. -/
theorem rho_offCenter {b δ c : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    {E : Set ℝ} (hE : MeasurableSet E) (hdist : ∀ s ∈ E, δ ≤ |s - c|) :
    ∫ s in E, gaussianDensity b (s - c) ≤
      Real.sqrt 2 * Real.exp (-Real.pi * b * δ ^ 2 / 2) := by
  let C := Real.sqrt 2 * Real.exp (-Real.pi * b * δ ^ 2 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb' : 0 < b / 2 := by positivity
  have hg := (integrable_gaussianDensity hb' c).const_mul C
  calc
    _ ≤ ∫ s in E, C * gaussianDensity (b / 2) (s - c) := by
      refine setIntegral_mono_on (integrable_gaussianDensity hb c).integrableOn
        hg.integrableOn hE fun s hs ↦ ?_
      have hsq : δ ^ 2 ≤ (s - c) ^ 2 := by
        rw [← sq_abs (s - c)]
        exact pow_le_pow_left₀ hδ (hdist s hs) 2
      have hroot : Real.sqrt 2 * Real.sqrt (b / 2) = Real.sqrt b := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      have hexp : -Real.pi * b * (s - c) ^ 2 ≤
          -Real.pi * b * δ ^ 2 / 2 + -Real.pi * (b / 2) * (s - c) ^ 2 := by
        have := mul_nonneg (mul_pos Real.pi_pos hb).le (sub_nonneg.mpr hsq)
        nlinarith
      change gaussianDensity b (s - c) ≤ C * gaussianDensity (b / 2) (s - c)
      unfold gaussianDensity C
      rw [mul_mul_mul_comm, hroot, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.sqrt_nonneg _)
    _ ≤ ∫ s : ℝ, C * gaussianDensity (b / 2) (s - c) :=
      setIntegral_le_integral hg (Eventually.of_forall fun s ↦
        mul_nonneg hC (gaussianDensity_nonneg _ _))
    _ = _ := by rw [integral_const_mul, rho_mass hb', mul_one]

/-- Every fixed interval containing the center in its interior captures the mass in the
large-width limit. Its endpoints may be arbitrarily close to the center. -/
theorem rho_interval_mass {a c e : ℝ} (ha : a < c) (he : c < e) :
    Tendsto (fun b : ℝ ↦ ∫ s in Icc a e, gaussianDensity b (s - c)) atTop (𝓝 1) := by
  let δ := min (c - a) (e - c)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr he)
  have hdist : ∀ s ∈ (Icc a e)ᶜ, δ ≤ |s - c| := by
    intro s hs
    simp only [mem_compl_iff, mem_Icc, not_and, not_le] at hs
    by_cases h : a ≤ s
    · exact (min_le_right _ _).trans ((by linarith [hs h] : e - c ≤ s - c).trans (le_abs_self _))
    · exact (min_le_left _ _).trans ((by linarith : c - a ≤ -(s - c)).trans (neg_le_abs _))
  have hbound : Tendsto (fun b : ℝ ↦ Real.sqrt 2 * Real.exp (-Real.pi * b * δ ^ 2 / 2))
      atTop (𝓝 0) := by
    have hcoeff : -Real.pi * δ ^ 2 / 2 < 0 := by
      have := mul_pos Real.pi_pos (sq_pos_of_pos hδ)
      linarith
    have hb : Tendsto (fun b : ℝ ↦ (-Real.pi * δ ^ 2 / 2) * b) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg hcoeff
    convert (Real.tendsto_exp_atBot.comp hb).const_mul (Real.sqrt 2) using 1
    · ext b
      congr 2
      ring
    · simp
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hbound
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  have hf := integrable_gaussianDensity hb c
  have htail := rho_offCenter hb hδ.le measurableSet_Icc.compl hdist
  rw [setIntegral_compl measurableSet_Icc hf, rho_mass hb] at htail
  have hle : (∫ s in Icc a e, gaussianDensity b (s - c)) ≤ 1 := by
    rw [← rho_mass hb c]
    exact setIntegral_le_integral hf (Eventually.of_forall fun s ↦ gaussianDensity_nonneg _ _)
  simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] using htail

end EllipticNeighborhoods
