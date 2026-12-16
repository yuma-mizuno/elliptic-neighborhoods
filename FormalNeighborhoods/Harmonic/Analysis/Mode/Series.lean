module

public import FormalNeighborhoods.Harmonic.Analysis.Mode.Basic
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Differentiation of integer Gaussian series with holomorphic parameter coefficients. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter Set
open scoped Topology

/-- A Gaussian Fourier term with an affine weight and a prescribed set of integer indices. -/
def holomorphicModeTerm {V : Type*} (P : ℤ → Prop) [DecidablePred P]
    (A B α β γ x : V → ℂ) (p : ℤ) (w : V) : ℂ :=
  if P p then (A w + B w * p) *
    Complex.exp (α w * (p : ℂ) ^ 2 + β w * p + γ w) * (x w) ^ (-p) else 0

private theorem holomorphicModeTerm_local_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : ℤ → Prop) [DecidablePred P]
    {A B α β γ x : V → ℂ} {U : Set V} {z : V}
    (hU : IsOpen U) (hz : z ∈ U) (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ x U) (hneg : (α z).re < 0) (hx0 : x z ≠ 0) :
    let F := holomorphicModeTerm P A B α β γ x
    ∃ (W : Set V) (M : ℤ → ℝ), IsOpen W ∧ z ∈ W ∧ Summable M ∧
      (∀ p, DifferentiableOn ℂ (F p) W) ∧ (∀ p w, w ∈ W → ‖F p w‖ ≤ M p) := by
  intro F
  let c := -(α z).re / 2
  let D := ‖A z‖ + 1 + (‖B z‖ + 1)
  let E := ‖β z‖ + 1 + (|Real.log ‖x z‖| + 1)
  let G := ‖γ z‖ + 1
  have hc : 0 < c := by dsimp [c]; linarith
  have hzU := hU.mem_nhds hz
  have bound {f : V → ℂ} (hf : DifferentiableOn ℂ f U) : ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ ‖f z‖ + 1 :=
    ((hf.continuousOn.continuousAt hzU).norm).eventually (Iic_mem_nhds (lt_add_one _))
  have haBound : ∀ᶠ w in 𝓝 z, (α w).re ≤ -c := by
    have hcont := Complex.continuous_re.continuousAt.comp (hα.continuousOn.continuousAt hzU)
    exact hcont.eventually (Iic_mem_nhds (by dsimp [c]; linarith))
  have hxc := hx.continuousOn.continuousAt hzU
  have hlog : ∀ᶠ w in 𝓝 z, |Real.log ‖x w‖| ≤ |Real.log ‖x z‖| + 1 :=
    ((hxc.norm.log (norm_ne_zero_iff.mpr hx0)).abs).eventually (Iic_mem_nhds (lt_add_one _))
  have he : ∀ᶠ w in 𝓝 z, w ∈ U ∧ x w ≠ 0 ∧ (α w).re ≤ -c ∧
      ‖A w‖ ≤ ‖A z‖ + 1 ∧ ‖B w‖ ≤ ‖B z‖ + 1 ∧ ‖β w‖ ≤ ‖β z‖ + 1 ∧
      ‖γ w‖ ≤ G ∧ |Real.log ‖x w‖| ≤ |Real.log ‖x z‖| + 1 := by
    filter_upwards [hzU, hxc.eventually_ne hx0, haBound, bound hA, bound hB, bound hβ, bound hγ, hlog]
      with w hw hn ha hA' hB' hβ' hγ' hlog'
    exact ⟨hw, hn, ha, hA', hB', hβ', hγ', hlog'⟩
  obtain ⟨ε, hε, hlocal⟩ := Metric.mem_nhds_iff.mp he
  let W := Metric.ball z ε
  let M := fun p : ℤ ↦ (D * Real.exp G) *
    ((1 + |(p : ℝ)|) ^ (1 : ℕ) * Real.exp (-c * (p : ℝ) ^ 2 + E * |(p : ℝ)|))
  have hs : Summable M := (summable_gaussian_polynomial hc E 1).mul_left _
  have hd (p : ℤ) : DifferentiableOn ℂ (F p) W := by
    intro w hw
    obtain ⟨hwu, hxw, _⟩ := hlocal hw
    unfold F holomorphicModeTerm
    split_ifs
    · have hcont (f : V → ℂ) (hf : DifferentiableOn ℂ f U) :=
        hf.differentiableAt (hU.mem_nhds hwu)
      have hpow : DifferentiableAt ℂ (fun w ↦ x w ^ (-p)) w :=
        (differentiableAt_zpow.mpr (.inl hxw)).comp w (hcont x hx)
      exact ((((hcont A hA).add ((hcont B hB).mul_const _)).mul
        (((hcont α hα).mul_const _).add ((hcont β hβ).mul_const _) |>.add (hcont γ hγ) |>.cexp)).mul
          hpow).differentiableWithinAt
    · exact differentiableWithinAt_const _
  have hM (p : ℤ) (w : V) (hw : w ∈ W) : ‖F p w‖ ≤ M p := by
    obtain ⟨_, hxw, haw, hAw, hBw, hβw, hγw, hxlog⟩ := hlocal hw
    unfold F holomorphicModeTerm
    split_ifs
    · have hp : ‖(p : ℂ)‖ = |(p : ℝ)| := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      have hAx : ‖A w + B w * (p : ℂ)‖ ≤ D * (1 + |(p : ℝ)|) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, hp]
        dsimp [D]
        nlinarith [mul_nonneg (abs_nonneg (p : ℝ)) (sub_nonneg.mpr hBw),
          mul_nonneg (abs_nonneg (p : ℝ)) (show (0 : ℝ) ≤ ‖A z‖ + 1 by positivity),
          norm_nonneg (B z)]
      have hβx : (β w * (p : ℂ)).re ≤ (‖β z‖ + 1) * |(p : ℝ)| := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, hp]
        gcongr
      have hlogx : -(p : ℝ) * Real.log ‖x w‖ ≤ (|Real.log ‖x z‖| + 1) * |(p : ℝ)| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_neg, mul_comm]
        gcongr
      have hαx : (α w * (p : ℂ) ^ 2).re ≤ -c * (p : ℝ) ^ 2 := by
        have hreal : (α w * (p : ℂ) ^ 2).re = (α w).re * (p : ℝ) ^ 2 := by
          simp [Complex.mul_re, pow_two, Complex.mul_im]
        rw [hreal]
        gcongr
      have hzpow : ‖(x w) ^ (-p)‖ = Real.exp (-(p : ℝ) * Real.log ‖x w‖) := by
        rw [norm_zpow, ← Real.exp_log (zpow_pos (norm_pos_iff.mpr hxw) _), Real.log_zpow]
        push_cast
        rfl
      simp only [norm_mul, Complex.norm_exp, hzpow, Complex.add_re, M, pow_one]
      calc
        _ ≤ D * (1 + |(p : ℝ)|) *
            (Real.exp ((α w * (p : ℂ) ^ 2).re + (β w * (p : ℂ)).re + (γ w).re) *
              Real.exp (-(p : ℝ) * Real.log ‖x w‖)) := by
          rw [← mul_assoc]
          gcongr
        _ ≤ D * (1 + |(p : ℝ)|) *
            Real.exp (G + (-c * (p : ℝ) ^ 2 + E * |(p : ℝ)|)) := by
          rw [← Real.exp_add]
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by dsimp [D]; positivity)
          change _ ≤ G + (-c * (p : ℝ) ^ 2 + (‖β z‖ + 1 + (|Real.log ‖x z‖| + 1)) * |(p : ℝ)|)
          linarith [Complex.re_le_norm (γ w)]
        _ = _ := by rw [Real.exp_add]; ring
    · simp only [norm_zero, M]
      dsimp [D]
      positivity
  exact ⟨W, M, Metric.isOpen_ball, Metric.mem_ball_self hε, hs, hd, hM⟩

/-- A locally Gaussian-dominated mode series is analytic in its complex parameters. -/
theorem analyticAt_tsum_holomorphicModeTerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (P : ℤ → Prop) [DecidablePred P]
    {A B α β γ x : V → ℂ} {U : Set V} {z : V}
    (hU : IsOpen U) (hz : z ∈ U) (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ x U) (hneg : (α z).re < 0) (hx0 : x z ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ∑' p, holomorphicModeTerm P A B α β γ x p w) z := by
  let F := holomorphicModeTerm P A B α β γ x
  obtain ⟨W, M, hW, hzW, hs, hd, hM⟩ :=
    holomorphicModeTerm_local_bound P hU hz hA hB hα hβ hγ hx hneg hx0
  refine (continuousOn_tsum (fun p ↦ (hd p).continuousOn) hs hM)
    |>.analyticAt_of_lineDifferentiableAt (hW.mem_nhds hzW) fun y hy v ↦ ?_
  let l := fun r : ℂ ↦ y + r • v
  have hl : Differentiable ℂ l := (differentiable_const y).add (differentiable_id.smul_const v)
  have hlo : IsOpen (l ⁻¹' W) := hW.preimage hl.continuous
  have hzero : (0 : ℂ) ∈ l ⁻¹' W := by simpa [l] using hy
  exact (Complex.differentiableOn_tsum_of_summable_norm hs
    (fun p ↦ (hd p).comp hl.differentiableOn (mapsTo_preimage l W)) hlo
    (fun p r hr ↦ hM p (l r) hr)).differentiableAt (hlo.mem_nhds hzero)

/-- On a neighborhood where the quadratic coefficient has negative real part, Gaussian
Fourier terms and their derivatives can be summed in any order. -/
theorem hasDerivAt_tsum_holomorphicModeTerm (P : ℤ → Prop) [DecidablePred P]
    {A B α β γ x : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (hU : IsOpen U) (hz : z ∈ U) (hA : DifferentiableOn ℂ A U) (hB : DifferentiableOn ℂ B U)
    (hα : DifferentiableOn ℂ α U) (hβ : DifferentiableOn ℂ β U) (hγ : DifferentiableOn ℂ γ U)
    (hx : DifferentiableOn ℂ x U) (hneg : (α z).re < 0) (hx0 : x z ≠ 0) :
    let F := holomorphicModeTerm P A B α β γ x
    (∀ p, DifferentiableAt ℂ (F p) z) ∧ Summable (fun p ↦ deriv (F p) z) ∧
      HasDerivAt (fun w : ℂ ↦ ∑' p, F p w) (∑' p, deriv (F p) z) z := by
  intro F
  obtain ⟨V, M, hV, hzV, hs, hd, hM⟩ :=
    holomorphicModeTerm_local_bound P hU hz hA hB hα hβ hγ hx hneg hx0
  have hsum := Complex.hasSum_deriv_of_summable_norm hs hd hV hM hzV
  have hdiff := DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm hs hd hV hM)
    (hV.mem_nhds hzV)
  exact ⟨fun p ↦ (hd p).differentiableAt (hV.mem_nhds hzV),
    hsum.summable, hsum.tsum_eq.symm ▸ hdiff.hasDerivAt⟩

end FormalNeighborhoods
