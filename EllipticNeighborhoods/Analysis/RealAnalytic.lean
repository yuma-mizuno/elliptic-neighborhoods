module

public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate Topology

/-- An analytic function of the two real coordinates has a holomorphic extension with the
original coordinate and its conjugate as independent variables. -/
private theorem exists_complexification_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℝ f z) :
    ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (z, conj z) ∧
      ∀ᶠ w in 𝓝 z, G (w, conj w) = f w := by
  let a : Fin 2 → ℝ := ![z.re, z.im]
  let L : (Fin 2 → ℝ) → ℂ := fun u ↦ (u 0 : ℂ) + (u 1 : ℂ) * I
  have hL : AnalyticAt ℝ L a :=
    have hc (j : Fin 2) : AnalyticAt ℝ (fun u : Fin 2 → ℝ ↦ (u j : ℂ)) a :=
      (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)).analyticAt a
    (hc 0).add ((hc 1).mul analyticAt_const)
  have ha : L a = z := by simp [L, a]
  have hfre : AnalyticAt ℝ (fun u ↦ (f (L u)).re) a :=
    (reCLM.analyticAt _).comp (hf.comp_of_eq hL ha)
  have hfim : AnalyticAt ℝ (fun u ↦ (f (L u)).im) a :=
    (imCLM.analyticAt _).comp (hf.comp_of_eq hL ha)
  obtain ⟨r, hr, G, hG, hGr, _⟩ := hfre.exists_complexification
  obtain ⟨s, hs, H, hH, hHr, _⟩ := hfim.exists_complexification
  let Lc : ℂ × ℂ → Fin 2 → ℂ := fun p ↦ ![(p.1 + p.2) / 2, (p.1 - p.2) / (2 * I)]
  have hLc : AnalyticAt ℂ Lc (z, conj z) := by
    refine analyticAt_pi_iff.2 fun j ↦ ?_
    fin_cases j
    · exact (analyticAt_fst.add analyticAt_snd).div_const (c := 2)
    · exact (analyticAt_fst.sub analyticAt_snd).div_const (c := 2 * I)
  have hLc_apply (w : ℂ) : Lc (w, conj w) = fun j ↦ ((![(w.re), (w.im)] : Fin 2 → ℝ) j : ℂ) := by
    funext j
    fin_cases j
    · apply Complex.ext <;> simp [Lc, Complex.add_re, Complex.add_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
    · have h : (w - conj w) = 2 * I * (w.im : ℂ) := by
        apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
        ring
      change (w - conj w) / (2 * I) = (w.im : ℂ)
      rw [h, mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero I_ne_zero)]
  refine ⟨fun p ↦ G (Lc p) + H (Lc p) * I, ?_, ?_⟩
  · have hGa := hG _ (mem_ball_self hr)
    have hHa := hH _ (mem_ball_self hs)
    exact (hGa.comp_of_eq hLc (hLc_apply z)).add
      ((hHa.comp_of_eq hLc (hLc_apply z)).mul analyticAt_const)
  · let p : ℂ → Fin 2 → ℝ := fun w ↦ ![w.re, w.im]
    have hp : Continuous p := by
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_re
      · exact continuous_im
    filter_upwards [hp.continuousAt.preimage_mem_nhds (ball_mem_nhds (p z) hr),
      hp.continuousAt.preimage_mem_nhds (ball_mem_nhds (p z) hs)] with w hw hw'
    rw [hLc_apply, hGr _ (show p w ∈ ball a r from hw), hHr _ (show p w ∈ ball a s from hw')]
    have he : L (p w) = w := by simp [L, p]
    simp [p, he]

/-- The holomorphic primitive with respect to the second coordinate, normalized to vanish on the
slice whose second coordinate is the center of the ball. -/
private theorem exists_analytic_partialPrimitive {G : ℂ × ℂ → ℂ} {a b : ℂ} {r : ℝ}
    (hr : 0 < r) (hG : AnalyticOnNhd ℂ G (ball a r ×ˢ ball b r)) :
    ∃ P : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ P (ball a r ×ˢ ball b r) ∧
      ∀ p ∈ ball a r ×ˢ ball b r, HasDerivAt (fun w ↦ P (p.1, w)) (G p) p.2 := by
  let P : ℂ × ℂ → ℂ := fun p ↦ (p.2 - b) • ∫ t : ℝ in 0..1, G (p.1, b + t • (p.2 - b))
  have hseg (p : ℂ × ℂ) (hp : p ∈ ball a r ×ˢ ball b r) {t : ℝ} (ht : t ∈ Icc 0 1) :
      (p.1, b + t • (p.2 - b)) ∈ ball a r ×ˢ ball b r :=
    ⟨hp.1, (convex_ball b r).segment_subset (mem_ball_self hr) hp.2
      (by simpa [AffineMap.lineMap_apply_module', add_comm] using lineMap_mem_segment ℝ b p.2 ht)⟩
  refine ⟨P, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · let clamp : ℝ → ℂ := fun t ↦ ((projIcc 0 1 zero_le_one t : ℝ) : ℂ)
    have hclamp : Continuous clamp :=
      continuous_ofReal.comp (continuous_subtypeVal.comp continuous_projIcc)
    have hclamp_mem (t : ℝ) : clamp t ∈ ofReal '' Icc (0 : ℝ) 1 :=
      ⟨_, (projIcc 0 1 zero_le_one t).property, rfl⟩
    let K : (ℂ × ℂ) × ℂ → ℂ := fun q ↦ G (q.1.1, b + q.2 * (q.1.2 - b))
    have hK : ∀ t ∈ ofReal '' Icc (0 : ℝ) 1, AnalyticAt ℂ K (p, t) := by
      rintro _ ⟨t, ht, rfl⟩
      have hA := hG _ (hseg p hp ht)
      refine hA.comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_const.add (analyticAt_snd.mul ((analyticAt_snd.comp analyticAt_fst).sub
          analyticAt_const)))) ?_
      simp [Complex.real_smul]
    have hone : Integrable (fun _ : ℝ ↦ (1 : ℂ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      integrable_const 1
    have hI := TauCeti.analyticAt_integral_smul (isCompact_Icc.image continuous_ofReal)
      hclamp hclamp_mem hK hone
    have hE (q : ℂ × ℂ) : (∫ t, (1 : ℂ) • K (q, clamp t) ∂volume.restrict (Ioc (0 : ℝ) 1)) =
        ∫ t : ℝ in 0..1, G (q.1, b + t • (q.2 - b)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp [K, clamp, projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht), Complex.real_smul]
    have hI' := hI.congr (Filter.Eventually.of_forall hE)
    exact (analyticAt_snd.sub analyticAt_const).smul hI'
  · have hG₁ : DifferentiableOn ℂ (fun w ↦ G (p.1, w)) (ball b r) := by
      intro w hw
      exact ((hG (p.1, w) ⟨hp.1, hw⟩).comp_of_eq (analyticAt_const.prod analyticAt_id)
        rfl).differentiableAt.differentiableWithinAt
    obtain ⟨Q, hQ⟩ := hG₁.isExactOn_ball
    refine ((hQ _ hp.2).sub_const (Q b)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hp.2] with w hw
    have hcont : ContinuousOn (fun t : ℝ ↦ G (p.1, b + t • (w - b))) (Icc 0 1) :=
      hG.continuousOn.comp (by fun_prop) fun t ht ↦ hseg (p.1, w) ⟨hp.1, hw⟩ ht
    simpa [P] using (intervalIntegral.integral_unitInterval_deriv_eq_sub
      (f := Q) (f' := fun w ↦ G (p.1, w)) (z₀ := b) (z₁ := w - b) hcont
      (fun t ht ↦ hQ _ (hseg (p.1, w) ⟨hp.1, hw⟩ ht).2))

private theorem conjWirtingerDeriv_comp_pair_conj {P : ℂ × ℂ → ℂ} {w c : ℂ}
    (hP : DifferentiableAt ℂ P (w, conj w))
    (hc : HasDerivAt (fun y ↦ P (w, y)) c (conj w)) :
    TauCeti.conjWirtingerDeriv (fun y ↦ P (y, conj y)) w 1 = c := by
  let D := fderiv ℂ P (w, conj w)
  let B : ℂ →L[ℝ] ℂ × ℂ := (1 : ℂ →L[ℝ] ℂ).prod conjCLE.toContinuousLinearMap
  have hD : HasFDerivAt P D (w, conj w) := hP.hasFDerivAt
  have hd : fderiv ℝ (fun y ↦ P (y, conj y)) w = (D.restrictScalars ℝ).comp B :=
    ((hD.restrictScalars ℝ).comp w B.hasFDerivAt).fderiv
  have hpar : D (0, 1) = c := by
    have hsec : HasDerivAt (fun y : ℂ ↦ (w, y)) (0, 1) (conj w) :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) w (conj w)).hasDerivAt
    exact (hD.comp_hasDerivAt (conj w) hsec).unique hc
  have h₁ : B 1 = (1, 1) := by simp [B]
  have hI : B I = (I, -I) := by simp [B]
  have hsum : (1, 1) + I • ((I, -I) : ℂ × ℂ) = (2 : ℂ) • ((0, 1) : ℂ × ℂ) := by
    apply Prod.ext <;> simp [smul_eq_mul, mul_neg]
    norm_num
  have hf : fderiv ℝ (fun y ↦ P (y, conj y)) w 1 +
      I • fderiv ℝ (fun y ↦ P (y, conj y)) w I = (2 : ℂ) • c := by
    rw [hd]
    change D (B 1) + I • D (B I) = (2 : ℂ) • c
    rw [h₁, hI, ← map_smul, ← map_add, hsum, map_smul, hpar]
  rw [TauCeti.conjWirtingerDeriv_apply_one_eq_of_fderiv_one_add_I_smul_fderiv_I_eq hf,
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Local analytic solvability of the inhomogeneous conjugate Cauchy–Riemann equation. -/
theorem exists_analyticAt_conjWirtingerDeriv_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℝ f z) :
    ∃ p : ℂ → ℂ, AnalyticAt ℝ p z ∧ ∀ᶠ w in 𝓝 z, TauCeti.conjWirtingerDeriv p w 1 = f w := by
  obtain ⟨G, hG, hGf⟩ := exists_complexification_conj hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hG.eventually_analyticAt
  rw [← ball_prod_same] at hball
  obtain ⟨P, hP, hder⟩ := exists_analytic_partialPrimitive hr hball
  have hzz : (z, conj z) ∈ ball z r ×ˢ ball (conj z) r :=
    ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hpair : AnalyticAt ℝ (fun w : ℂ ↦ (w, conj w)) z :=
    analyticAt_id.prod (conjCLE.analyticAt z)
  refine ⟨fun w ↦ P (w, conj w),
    (hP _ hzz).contDiffAt.restrict_scalars ℝ |>.analyticAt.comp_of_eq hpair rfl, ?_⟩
  have he : ∀ᶠ w in 𝓝 z, (w, conj w) ∈ ball z r ×ˢ ball (conj z) r :=
    hpair.continuousAt.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds hzz)
  filter_upwards [he, hGf] with w hw hwf
  rw [conjWirtingerDeriv_comp_pair_conj (hP _ hw).differentiableAt (hder _ hw), hwf]

/-- A locally real-differentiable function with real-analytic conjugate Wirtinger derivative is
itself real analytic. -/
theorem analyticAt_of_conjWirtingerDeriv {f g : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w) (hg : AnalyticAt ℝ g z)
    (he : ∀ᶠ w in 𝓝 z, TauCeti.conjWirtingerDeriv f w 1 = g w) :
    AnalyticAt ℝ f z := by
  obtain ⟨p, hp, hpd⟩ := exists_analyticAt_conjWirtingerDeriv_eq hg
  have hhol : AnalyticAt ℂ (f - p) z := by
    refine DifferentiableOn.analyticAt ?_ (hf.and (hp.eventually_analyticAt.and (he.and hpd)))
    intro w hw
    have hpw := hw.2.1.differentiableAt
    refine ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      (hw.1.sub hpw)).2 ?_).differentiableWithinAt
    rw [TauCeti.conjWirtingerDeriv_sub hw.1 hpw, sub_apply, hw.2.2.1, hw.2.2.2, sub_self]
  have hreal := (hhol.contDiffAt.restrict_scalars ℝ).analyticAt.add hp
  simpa only [sub_add_cancel] using hreal

end EllipticNeighborhoods
