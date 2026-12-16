module

public import FormalNeighborhoods.Harmonic.Hamilton.Strict.Basic
public import FormalNeighborhoods.Harmonic.Geometry.SmoothForm

/-! The kernel equation in the strict coordinates restricted to the real slice. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set Series
open scoped Topology ContDiff ComplexConjugate

private theorem fixedPeriod_im_neg (d : Data) : (conj d.τ).im < 0 := by
  simpa only [Complex.conj_im] using neg_neg_of_pos d.hτ

private theorem normPeriod_ne_zero (d : Data) : d.τ - conj d.τ ≠ 0 :=
  sub_ne_zero.mpr (period_ne_conj d.hτ)

private theorem subst_C_eq (φ : TauCeti.FormalCoordinate ℂ) (a : ℂ) :
    φ.substAlgEquiv (C a) = C a := by
  have he : algebraMap ℂ ℂ⟦X⟧ a = C a := by simp
  rw [← he, AlgEquiv.commutes]

private theorem HasSeriesDerivAt.subst_exponential {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {F B : 𝕜 → ℂ⟦X⟧} {F' B' : ℂ⟦X⟧} {z : 𝕜}
    (hF : HasSeriesDerivAt F F' z) (hB : HasSeriesDerivAt B B' z)
    (h0 : ∀ w, constantCoeff (B w) = 0) :
    let I := fun w ↦ (FormalNeighborhoods.exponentialCoordinate (B w) (h0 w)).substAlgEquiv
    HasSeriesDerivAt (fun w ↦ I w (F w))
      (I z F' + B' * I z (euler (F z))) z := by
  intro I
  let W := fun w ↦ (FormalNeighborhoods.exponentialCoordinate (B w) (h0 w)).toPowerSeries
  have hW : ∀ w, constantCoeff (W w) = 0 := fun w ↦
    (FormalNeighborhoods.exponentialCoordinate (B w) (h0 w)).constantCoeff_toPowerSeries
  have h := hF.subst (hB.exponentialCoordinate h0) (Eventually.of_forall hW)
  have he : I z (euler (F z)) = W z * I z (d⁄dX (F z)) := by
    rw [euler, map_mul, TauCeti.FormalCoordinate.substAlgEquiv_X]
  rw [he, ← mul_assoc]
  simpa only [I, W, TauCeti.FormalCoordinate.substAlgEquiv_apply] using h

/-- The strict substitution with the center parameter still independent of the base point. -/
def strictFamilyEval (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) (F : entireSeries) : ℂ⟦X⟧ :=
  (fieldCoordinate d ξ s (conj d.τ) (exponentialBase z)).substAlgEquiv (evaluateSeries z F.val)

private def depthA (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) : ℂ⟦X⟧ :=
  fieldA d ξ s (conj d.τ) (exponentialBase z)

private def depthLog (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) : ℂ⟦X⟧ :=
  transverseLog d ξ s (conj d.τ) (exponentialBase z)

private def depthSubst (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) : ℂ⟦X⟧ ≃ₐ[ℂ] ℂ⟦X⟧ :=
  (fieldCoordinate d ξ s (conj d.τ) (exponentialBase z)).substAlgEquiv

private def smoothCoefficients : Subalgebra ℂ (ℝ × ℂ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ × ℂ ↦ (0 : ℂ))
    exact contDiff_const
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : ℝ × ℂ ↦ (1 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  mul_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.mul hg
  algebraMap_mem' := fun c ↦ by
    change ContDiff ℝ ∞ (fun _ : ℝ × ℂ ↦ c)
    exact contDiff_const

private theorem smooth_depthA (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (m : ℕ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff m (depthA d (H (conj d.τ)) w.1 w.2)) := by
  let f := fun w : ℝ × ℂ ↦ ((w.1 : ℂ), conj d.τ, exponentialBase w.2)
  have hc : ContDiff ℝ ∞ f := by
    have h₁ : ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ (w.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h₂ : ContDiff ℂ ∞ exponentialBase := by
      exact Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact h₁.prodMk (contDiff_const.prodMk ((h₂.restrict_scalars ℝ).comp contDiff_snd))
  apply contDiff_iff_contDiffAt.mpr
  intro w
  have ha := ((analyticAt_extendedFields d hH m (f w) (fixedPeriod_im_neg d)
    (exponentialBase_ne_zero w.2)).1.contDiffAt (n := ∞)).restrict_scalars ℝ
  have he := ha.fun_comp w hc.contDiffAt
  simpa only [f, depthA, extendedFieldA_ofReal] using he

/-- Joint smoothness of horizontal transport, including the additive base coordinate. -/
theorem smooth_horizontal_transport (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (a : ℝ) (F : entireSeries) (m : ℕ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff m (transport ((gaussianRectangle d hH).horizontalPath
      (realDepth d)) a w.1 F).val w.2) := by
  let B := (gaussianRectangle d hH).horizontalPath (realDepth d)
  have hB (j : ℕ) : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℂ ↦ coeff j (B.field w.1.2) w.2) := by
    change ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℂ ↦
      coeff j (gaussianHorizontal d H (w.1.2,realDepth d)) w.2)
    have he : ContDiff ℝ ∞ (fun w : RectangleParameter × ℂ ↦ coeff j (gaussianHorizontal d H w.1) w.2) :=
      (smooth_gaussianHamiltonians d hH).1 j
    have hs : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℂ ↦ w.1.2) :=
      (contDiff_snd (E := ℝ) (F := ℝ)).comp (contDiff_fst (E := ℝ × ℝ) (F := ℂ))
    have hf : ContDiff ℝ ∞ (fun w : (ℝ × ℝ) × ℂ ↦ ((w.1.2,realDepth d),w.2)) :=
      (hs.prodMk (contDiff_const (c := realDepth d))).prodMk contDiff_snd
    simpa only [Function.comp_def] using he.comp hf
  have hF (j : ℕ) : ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff j F.val w.2) := by
    have hd : Differentiable ℂ (coeff j F.val) := fun z ↦ (F.property j z).differentiableAt
    exact (hd.contDiff.restrict_scalars ℝ).comp contDiff_snd
  exact (contDiff_transport_family (fun _ : ℝ ↦ B) a (fun _ : ℝ ↦ F) hB hF m).comp
    (by fun_prop : ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ (((0 : ℝ),w.1),w.2)))

private theorem smooth_strictFamily (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (S : ℝ → entireSeries)
    (hS : ∀ j, ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff j (S w.1).val w.2)) (m : ℕ) :
    ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff m (strictFamilyEval d (H (conj d.τ)) w.1 w.2 (S w.1))) := by
  let ξ := H (conj d.τ)
  let F := fun w : ℝ × ℂ ↦ evaluateSeries w.2 (S w.1).val
  let L := fun w : ℝ × ℂ ↦ depthLog d ξ w.1 w.2
  have hL (j : ℕ) : (fun w ↦ coeff j (L w)) ∈ smoothCoefficients := by
    show ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff j (L w))
    simp only [L, depthLog, transverseLog, coeff_C_mul]
    exact contDiff_const.mul (smooth_depthA d hH j)
  have h0 (w : ℝ × ℂ) : constantCoeff (L w) = 0 := constantCoeff_transverseLog ..
  let W := fun w : ℝ × ℂ ↦ (exponentialCoordinate (L w) (h0 w)).toPowerSeries
  have hW (j : ℕ) : ContDiff ℝ ∞ (fun w ↦ coeff j (W w)) := by
    have he := exponentialCoordinate_coeff_mem smoothCoefficients L hL h0 j
    exact (show ContDiff ℝ ∞ (fun w ↦ coeff j (W w)) from he)
  have hW0 (w : ℝ × ℂ) : constantCoeff (W w) = 0 := (exponentialCoordinate ..).constantCoeff_toPowerSeries
  have hWF (k : ℕ) := (hW k)
  have hPow (n k : ℕ) : ContDiff ℝ ∞ (fun w ↦ coeff k ((W w)^n)) := by
    induction n generalizing k with
    | zero => simpa only [pow_zero] using (contDiff_const (c := coeff k (1 : ℂ⟦X⟧)))
    | succ n ih =>
      simp only [pow_succ, coeff_mul]
      exact ContDiff.sum (fun p _ ↦ (ih p.1).mul (hWF p.2))
  have hr (w : ℝ × ℂ) : coeff m (strictFamilyEval d ξ w.1 w.2 (S w.1)) =
      ∑ j ∈ Finset.range (m+1), coeff j (F w) * coeff m ((W w)^j) := by
    rw [strictFamilyEval, TauCeti.FormalCoordinate.substAlgEquiv_apply]
    change coeff m ((F w).subst (W w)) = _
    rw [coeff_subst_eq_sum_range _ (hW0 w)]
    rfl
  change ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff m (strictFamilyEval d ξ w.1 w.2 (S w.1)))
  simp_rw [hr, F, coeff_evaluateSeries]
  exact ContDiff.sum (fun j _ ↦ (hS j).mul (hPow j m))

private def sliceMap (d : Data) : ℂ →L[ℝ] ℝ × ℂ :=
  ((d.τ.im)⁻¹ • Complex.imCLM).prod (ContinuousLinearMap.id ℝ ℂ)

private theorem sliceMap_apply (d : Data) (z : ℂ) : sliceMap d z = (d.s z,z) := by
  simp [sliceMap, Data.s, div_eq_mul_inv, mul_comm]

/-- The strict substitution has smooth coefficients after restriction to the real slice. -/
theorem smooth_strictRead_transport (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (a : ℝ) (F : entireSeries) (m : ℕ) :
    ContDiff ℝ ∞ (coeff m (strictRead d (H (conj d.τ))
      (fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) a r F))) := by
  let S := fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) a r F
  have h := smooth_strictFamily d hH S (smooth_horizontal_transport d hH a F) m
  have he := h.comp (sliceMap d).contDiff
  simpa only [Function.comp_def, sliceMap_apply, strictRead, coeff_mk, strictEval, strictFamilyEval, S] using he

private theorem restriction_derivatives (d : Data) {f : ℝ × ℂ → ℂ} {z : ℂ} {a b : ℂ}
    (hf : DifferentiableAt ℝ f (d.s z,z))
    (ha : HasDerivAt (fun s : ℝ ↦ f (s,z)) a (d.s z))
    (hb : HasDerivAt (fun w : ℂ ↦ f (d.s z,w)) b z) :
    normalD d.τ (fun w ↦ f (d.s w,w)) z = a ∧
      TauCeti.wirtingerDeriv (fun w ↦ f (d.s w,w)) z 1 = b + (d.τ - conj d.τ)⁻¹ * a := by
  let L := fderiv ℝ f (d.s z,z)
  have hL : L (1,0) = a := by
    have hp : HasDerivAt (fun r : ℝ ↦ (r,z)) ((1 : ℝ),(0 : ℂ)) (d.s z) := by
      exact ((hasFDerivAt_id (d.s z)).prodMk (hasFDerivAt_const (𝕜 := ℝ) z (d.s z))).hasDerivAt
    have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq (d.s z) hp rfl
    exact hh.unique ha
  have hr (w : ℂ) : L (0,w) = w*b := by
    rw [← fderiv_family_right hf w, real_fderiv_of_holomorphic hb.differentiableAt w, hb.deriv]
  have htot (w : ℂ) : fderiv ℝ (fun w ↦ f (d.s w,w)) z w = (d.s w : ℂ) * a + w*b := by
    have hh' : HasFDerivAt f L (sliceMap d z) := by
      rw [sliceMap_apply]
      exact hf.hasFDerivAt
    have hh := hh'.comp z ((sliceMap d).hasFDerivAt (x := z))
    have hcomp : HasFDerivAt (fun w ↦ f (d.s w,w)) (L.comp (sliceMap d)) z := by
      simpa only [Function.comp_def, sliceMap_apply] using hh
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, sliceMap_apply]
    change L (d.s w,w) = _
    rw [show (d.s w,w) = d.s w • ((1 : ℝ),(0 : ℂ)) + (0,w) by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero, zero_add]]
    rw [map_add, map_smul, hL, hr, Complex.real_smul]
  have h1 := htot 1
  have hi := htot Complex.I
  simp only [Data.s, Complex.one_im, Complex.I_im, zero_div, one_div, Complex.ofReal_zero,
    Complex.ofReal_inv, zero_mul, zero_add, one_mul] at h1 hi
  have hy : (d.τ.im : ℂ) ≠ 0 := by exact_mod_cast d.hτ.ne'
  constructor
  · simp only [normalD, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one, Data.s, h1, hi,
      Complex.sub_conj]
    push_cast
    field_simp [hy]
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ,Complex.I_sq]; simp, Complex.I_sq]
    ring
  · simp only [TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one, Data.s, h1, hi,
      Complex.sub_conj]
    push_cast
    field_simp [hy, Complex.I_ne_zero]
    ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ,Complex.I_sq]; simp, Complex.I_sq]
    ring

private theorem fieldA_hasSeriesDerivAt_s (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) :
    HasSeriesDerivAt (fun r : ℝ ↦ depthA d ξ r z)
      (seriesDeriv (fun r : ℝ ↦ depthA d ξ r z) s) s :=
  HasSeriesDerivAt.of_differentiable (fun m ↦ differentiableAt_fieldA_s d ξ m s
    (fixedPeriod_im_neg d) (exponentialBase_ne_zero z))

private theorem fieldA_hasSeriesDerivAt_z (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) :
    HasSeriesDerivAt (depthA d ξ s)
      (seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)) z := by
  let x := exponentialBase z
  intro j
  have h := (differentiableAt_fieldA_x d ξ j s (fixedPeriod_im_neg d) (exponentialBase_ne_zero z)).hasDerivAt
  have hx : HasDerivAt exponentialBase (kappa*x) z := by
    have hh := (Complex.hasDerivAt_exp (kappa*z)).comp z ((hasDerivAt_id z).const_mul kappa)
    change HasDerivAt (fun w : ℂ ↦ Complex.exp (kappa*w)) (kappa * Complex.exp (kappa*z)) z
    simpa only [Function.comp_def, id_eq, mul_one, mul_comm] using hh
  rw [seriesZ, coeff_C_mul, coeff_seriesDeriv, mul_comm]
  exact h.comp z hx

private theorem depthA_horizontal (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) :
    seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z) +
      C (d.τ - conj d.τ)⁻¹ * seriesDeriv (fun r : ℝ ↦ depthA d ξ r z) s =
        C (TauCeti.thetaConnectionForm d.n d.τ z) * euler (depthA d ξ s z) +
          C (kappa * d.n * ((s : ℂ) - d.s z)) * euler (depthA d ξ s z) := by
  have hc : TauCeti.thetaConnectionForm d.n d.τ z = kappa * d.n * (d.s z : ℂ) := by
    simp only [TauCeti.thetaConnectionForm_def, kappa, Int.cast_natCast, Data.s, Complex.ofReal_div]
    ring
  ext m
  rw [hc]
  simp only [map_add, coeff_seriesZ, coeff_C_mul, coeff_seriesDeriv, coeff_euler]
  have h := (field_horizontal_equations d ξ m s (fixedPeriod_im_neg d) (exponentialBase_ne_zero z)).1
  change _ = _ at h
  dsimp only [depthA]
  linear_combination h

private theorem transport_hasSeriesDerivAt_s (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (p s : ℝ) (z : ℂ) (F : entireSeries) :
    let B := (gaussianRectangle d hH).horizontalPath (realDepth d)
    let G := fun r ↦ transport B p r F
    HasSeriesDerivAt (fun r ↦ evaluateSeries z (G r).val)
      (evaluateSeries z (bracket (gaussianHorizontal d H (s,realDepth d)) (G s).val)) s := by
  intro B G j
  simp only [coeff_evaluateSeries]
  exact (transport_solves B p F).equation j s z

private theorem eval_hasSeriesDerivAt_z (z : ℂ) (F : entireSeries) :
    HasSeriesDerivAt (fun w ↦ evaluateSeries w F.val) (evaluateSeries z (dz F.val)) z := by
  intro j
  simp only [coeff_evaluateSeries, coeff_dz]
  exact (F.property j z).differentiableAt.hasDerivAt

private theorem hasSeriesDerivAt_strict_s (d : Data) (ξ : Walls d) (S : ℝ → entireSeries)
    (s : ℝ) (z : ℂ) {Fs : ℂ⟦X⟧}
    (h : HasSeriesDerivAt (fun r ↦ evaluateSeries z (S r).val) Fs s) :
    HasSeriesDerivAt (fun r ↦ strictFamilyEval d ξ r z (S r))
      (depthSubst d ξ s z Fs + (C (d.τ - conj d.τ)⁻¹ *
        seriesDeriv (fun r : ℝ ↦ depthA d ξ r z) s) *
          depthSubst d ξ s z (euler (evaluateSeries z (S s).val))) s := by
  have hL : HasSeriesDerivAt (fun r : ℝ ↦ depthLog d ξ r z)
      (C (d.τ - conj d.τ)⁻¹ * seriesDeriv (fun r : ℝ ↦ depthA d ξ r z) s) s := by
    simpa only [depthLog, transverseLog, depthA, zero_mul, zero_add] using
      (HasSeriesDerivAt.const (C (d.τ - conj d.τ)⁻¹) s).mul (fieldA_hasSeriesDerivAt_s d ξ s z)
  exact h.subst_exponential hL (fun r ↦ constantCoeff_transverseLog d ξ r _ _)

private theorem hasSeriesDerivAt_strict_z (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) (F : entireSeries) :
    HasSeriesDerivAt (fun w ↦ strictFamilyEval d ξ s w F)
      (depthSubst d ξ s z (evaluateSeries z (dz F.val)) +
        (C (d.τ - conj d.τ)⁻¹ * seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)) *
          depthSubst d ξ s z (euler (evaluateSeries z F.val))) z := by
  have hL : HasSeriesDerivAt (fun w : ℂ ↦ depthLog d ξ s w)
      (C (d.τ - conj d.τ)⁻¹ * seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)) z := by
    simpa only [depthLog, transverseLog, depthA, zero_mul, zero_add] using
      (HasSeriesDerivAt.const (C (d.τ - conj d.τ)⁻¹) z).mul (fieldA_hasSeriesDerivAt_z d ξ s z)
  exact (eval_hasSeriesDerivAt_z z F).subst_exponential hL (fun w ↦ constantCoeff_transverseLog d ξ s _ _)

private theorem restriction_strictRead (d : Data) (ξ : Walls d) (S : ℝ → entireSeries)
    (z : ℂ) {Ds Dz : ℂ⟦X⟧}
    (hS : ∀ j, ContDiff ℝ ∞ (fun w : ℝ × ℂ ↦ coeff j (strictFamilyEval d ξ w.1 w.2 (S w.1))))
    (hs : HasSeriesDerivAt (fun r ↦ strictFamilyEval d ξ r z (S r)) Ds (d.s z))
    (hz : HasSeriesDerivAt (fun w ↦ strictFamilyEval d ξ (d.s z) w (S (d.s z))) Dz z) :
    evaluateSeries z (Series.D d (strictRead d ξ S)) = Ds ∧
      evaluateSeries z (Series.nabla d (strictRead d ξ S)) =
        Dz + C (d.τ - conj d.τ)⁻¹ * Ds -
          C (TauCeti.thetaConnectionForm d.n d.τ z) * euler (evaluateSeries z (strictRead d ξ S)) := by
  have hd (j : ℕ) := restriction_derivatives d ((hS j).differentiable (by simp) (d.s z,z)) (hs j) (hz j)
  constructor
  · ext j
    rw [coeff_evaluateSeries, Series.D, coeff_mk, strictRead, coeff_mk]
    exact (hd j).1
  · ext j
    rw [coeff_evaluateSeries, Series.nabla, coeff_mk, strictRead, coeff_mk]
    have he := (hd j).2
    change TauCeti.wirtingerDeriv (fun w : ℂ ↦ coeff j (strictEval d ξ w (S (d.s w)))) z 1 = _ at he
    rw [he]
    simp only [map_sub, map_add, coeff_C_mul, coeff_euler, coeff_evaluateSeries, coeff_mk]
    ring

private theorem depthSubst_euler (d : Data) (ξ : Walls d) (s : ℝ) (z : ℂ) (F : ℂ⟦X⟧) :
    euler (depthSubst d ξ s z F) =
      (1 + C (d.τ - conj d.τ)⁻¹ * euler (depthA d ξ s z)) *
        depthSubst d ξ s z (euler F) := by
  have h := euler_subst_exponentialCoordinate F (constantCoeff_transverseLog d ξ s (conj d.τ)
    (exponentialBase z))
  have he (c : ℂ) (G : ℂ⟦X⟧) : euler (C c * G) = C c * euler G := by
    ext j
    simp only [coeff_euler, coeff_C_mul]
    ring
  simpa only [depthSubst, fieldCoordinate, depthA, transverseLog, he] using h

private theorem transported_bracket_eval (d : Data) {H : ℂ → Walls d}
    (s : ℝ) (z : ℂ) (F : entireSeries) :
    let ξ := H (conj d.τ)
    let I := depthSubst d ξ s z
    let B := rectangleA d H (s,realDepth d)
    I (evaluateSeries z (bracket (gaussianHorizontal d H (s,realDepth d)) F.val)) =
      -(I (euler (evaluateSeries z B)) * I (evaluateSeries z (dz F.val)) -
        I (evaluateSeries z (dz B)) * I (euler (evaluateSeries z F.val))) := by
  intro ξ I B
  have hA : gaussianHorizontal d H (s,realDepth d) = C (fun _ ↦ -kappa) * B := rfl
  have hI : ∀ c : ℂ, I (C c) = C c := fun c ↦ subst_C_eq _ c
  rw [hA, bracket, euler_const_C_mul, dz_const_C_mul]
  simp only [map_mul, map_sub, evaluateSeries_C, evaluateSeries_euler, hI]
  have hc : C (kappa⁻¹ : ℂ) * C (-kappa) = (-1 : ℂ⟦X⟧) := by
    rw [← map_mul, mul_neg, inv_mul_cancel₀ kappa_ne_zero, map_neg, map_one]
  rw [show ∀ E F G K : ℂ⟦X⟧,
      C kappa⁻¹ * (C (-kappa) * E * F - C (-kappa) * G * K) =
        (C kappa⁻¹ * C (-kappa)) * (E * F - G * K) by intros; ring, hc]
  ring

/-- The diagonal of the transported strict series satisfies the harmonic kernel equation. -/
theorem kernel_strictRead_transport (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (p : ℝ) (F : entireSeries) :
    kernelOp d (thetaPotential (H (conj d.τ))) (strictRead d (H (conj d.τ))
      (fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) p r F)) = 0 := by
  let ξ := H (conj d.τ)
  let B := (gaussianRectangle d hH).horizontalPath (realDepth d)
  let S := fun r ↦ transport B p r F
  let Y := strictRead d ξ S
  change kernelOp d (thetaPotential ξ) Y = 0
  have hEval (z : ℂ) : evaluateSeries z (kernelOp d (thetaPotential ξ) Y) = 0 := by
    let s := d.s z
    let L := C (d.τ - conj d.τ)⁻¹
    let θ := C (TauCeti.thetaConnectionForm d.n d.τ z)
    let I := depthSubst d ξ s z
    let A := depthA d ξ s z
    let J := 1 + L * euler A
    let As := seriesDeriv (fun r : ℝ ↦ depthA d ξ r z) s
    let Az := seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)
    let Xp := evaluateSeries z (S s).val
    let Xz := I (evaluateSeries z (dz (S s).val))
    let lX := I (euler Xp)
    let R := rectangleA d H (s,realDepth d)
    let Ap := evaluateSeries z R
    let lA := I (euler Ap)
    let A'z := I (evaluateSeries z (dz R))
    let Ds := -(lA * Xz - A'z * lX) + (L * As) * lX
    let Dz := Xz + (L * Az) * lX
    have hS := hasSeriesDerivAt_strict_s d ξ S s z (transport_hasSeriesDerivAt_s d hH p s z F)
    have hZ := hasSeriesDerivAt_strict_z d ξ s z (S s)
    have hB := transported_bracket_eval d (H := H) s z (S s)
    have hs : HasSeriesDerivAt (fun r ↦ strictFamilyEval d ξ r z (S r)) Ds s := by
      change HasSeriesDerivAt (fun r ↦ strictFamilyEval d ξ r z (S r))
        (I (evaluateSeries z (bracket (gaussianHorizontal d H (s,realDepth d)) (S s).val)) + (L * As) * lX) s at hS
      rw [hB] at hS
      exact hS
    have hdz : HasSeriesDerivAt (fun w ↦ strictFamilyEval d ξ s w (S s)) Dz z := hZ
    have ⟨hDY,hNY⟩ := restriction_strictRead d ξ S z
      (fun j ↦ smooth_strictFamily d hH S (smooth_horizontal_transport d hH p F) j) hs hdz
    have hA : I Ap = A := by
      have hh : Ap = primedFieldA d ξ s (conj d.τ) (exponentialBase z) := by
        ext j
        simp only [Ap,R,coeff_evaluateSeries,coeff_rectangleA,logVerticalParameter_realDepth,ξ]
      rw [hh]
      exact I.apply_symm_apply _
    have hlA : euler A = J * lA := by rw [← depthSubst_euler, hA]
    have hlX : euler (evaluateSeries z Y) = J * lX := by
      rw [← depthSubst_euler, evaluateSeries_strictRead]
      rfl
    have hThetaA : evaluateSeries z (thetaPotential ξ) = A := by
      ext j
      rw [coeff_evaluateSeries]
      exact (potential_at_conj d ξ z j).symm
    have hAz : Az = A'z + (L*Az)*lA := by
      have hW (w : ℂ) : strictFamilyEval d ξ s w
          ⟨R, (entire_rectangleFields d hH (s,realDepth d)).1⟩ = depthA d ξ s w := by
        have hAp : evaluateSeries w R = primedFieldA d ξ s (conj d.τ) (exponentialBase w) := by
          ext j
          simp only [R,coeff_evaluateSeries,coeff_rectangleA,logVerticalParameter_realDepth,ξ]
        change depthSubst d ξ s w (evaluateSeries w R) = _
        rw [hAp]
        exact (depthSubst d ξ s w).apply_symm_apply _
      have h1 := hasSeriesDerivAt_strict_z d ξ s z
        ⟨R, (entire_rectangleFields d hH (s,realDepth d)).1⟩
      have h2 := fieldA_hasSeriesDerivAt_z d ξ s z
      have he := h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (hW w).symm)
      exact h2.seriesDeriv_eq.symm.trans he.seriesDeriv_eq
    have hPDE : Az + L * As = θ * euler A := by
      have hh := depthA_horizontal d ξ s z
      simpa only [s, sub_self, mul_zero, map_zero, zero_mul, add_zero, Az,L,As,θ,A] using hh
    change evaluateSeries z (Series.D d Y) = Ds at hDY
    change evaluateSeries z (Series.nabla d Y) =
      Dz + L*Ds - θ * euler (evaluateSeries z Y) at hNY
    simp only [kernelOp,map_add,map_mul,evaluateSeries_euler,hThetaA,hDY,hNY,hlX]
    dsimp only [Ds,Dz,J] at hlA ⊢
    linear_combination (Xz + (L*Az)*lX) * hlA - (1 + L * euler A)*lX*hAz +
      (1 + L * euler A)*lX*hPDE
  ext j z
  have hh := congrArg (coeff j) (hEval z)
  simpa only [coeff_evaluateSeries,map_zero,Pi.zero_apply] using hh

private theorem symplectic_transport_eval (B : HamiltonPath) (p s : ℝ) (z : ℂ) (F G : entireSeries)
    (hFG : poissonBracket G F = (kappa⁻¹ : ℂ) • G) :
    let Q := (transport B p s F).val
    let P := (transport B p s G).val
    euler (evaluateSeries z P) * evaluateSeries z (dz Q) -
      evaluateSeries z (dz P) * euler (evaluateSeries z Q) = evaluateSeries z P := by
  intro Q P
  have hh := (transport_poisson B p s G F).symm.trans
    (congrArg (transport B p s) hFG)
  have he : transport B p s (kappa⁻¹ • G) = kappa⁻¹ • transport B p s G := by
    simp only [← transportAlgEquiv_apply]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
  rw [he] at hh
  have h := congrArg Subtype.val hh
  rw [poissonBracket_apply, Subalgebra.coe_smul, Algebra.smul_def, PowerSeries.algebraMap_apply] at h
  have hh := congrArg (evaluateSeries z) h
  simp only [bracket,map_mul,map_sub,evaluateSeries_C,evaluateSeries_euler] at hh
  change C kappa⁻¹ * (_ - _) = C kappa⁻¹ * evaluateSeries z P at hh
  apply mul_left_cancel₀ _ hh
  intro he
  have he' := congrArg (constantCoeff (R := ℂ)) he
  exact (inv_ne_zero kappa_ne_zero) (by simpa only [constantCoeff_C, map_zero] using he')

private theorem coeff_zero_strictRead_transport (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (p : ℝ) (F : entireSeries) :
    coeff 0 (strictRead d (H (conj d.τ))
      (fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) p r F)) = coeff 0 F.val := by
  funext z
  rw [← coeff_evaluateSeries, evaluateSeries_strictRead, strictEval, coeff_zero_eq_constantCoeff_apply,
    TauCeti.FormalCoordinate.constantCoeff_substAlgEquiv, ← coeff_zero_eq_constantCoeff_apply,
    coeff_evaluateSeries, coeff_transport_eq_integral]
  have hb (G H : Series) : coeff 0 (bracket G H) = 0 := by
    simp [bracket, coeff_mul, coeff_euler]
  simp only [hb, Pi.zero_apply, intervalIntegral.integral_zero, add_zero]

private theorem strictRead_nablaEval (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (p : ℝ) (F : entireSeries) (z : ℂ) :
    let ξ := H (conj d.τ)
    let s := d.s z
    let S := fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) p r F
    let Y := strictRead d ξ S
    let I := depthSubst d ξ s z
    let L := C (d.τ - conj d.τ)⁻¹
    let Az := seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)
    evaluateSeries z (Series.nabla d Y) =
      I (evaluateSeries z (dz (S s).val)) + (L * Az) * I (euler (evaluateSeries z (S s).val)) +
        L * evaluateSeries z (Series.D d Y) -
          C (TauCeti.thetaConnectionForm d.n d.τ z) * euler (evaluateSeries z Y) := by
  intro ξ s S Y I L Az
  have hs := hasSeriesDerivAt_strict_s d ξ S s z (transport_hasSeriesDerivAt_s d hH p s z F)
  have hz := hasSeriesDerivAt_strict_z d ξ s z (S s)
  have ⟨hD,hN⟩ := restriction_strictRead d ξ S z
    (fun j ↦ smooth_strictFamily d hH S (smooth_horizontal_transport d hH p F) j) hs hz
  change evaluateSeries z (Series.nabla d Y) = _
  rw [hN]
  rw [show evaluateSeries z (Series.D d Y) = _ from hD]

private theorem strictRead_wedge_eval (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (p : ℝ) (F G : entireSeries) (hFG : poissonBracket G F = (kappa⁻¹ : ℂ) • G) (z : ℂ) :
    let ξ := H (conj d.τ)
    let B := (gaussianRectangle d hH).horizontalPath (realDepth d)
    let Z := strictRead d ξ (fun r ↦ transport B p r F)
    let T := strictRead d ξ (fun r ↦ transport B p r G)
    evaluateSeries z (euler T * Series.nabla d Z - Series.nabla d T * euler Z) =
      evaluateSeries z T := by
  intro ξ B Z T
  let s := d.s z
  let I := depthSubst d ξ s z
  let L := C (d.τ - conj d.τ)⁻¹
  let Az := seriesZ (fieldA d ξ s (conj d.τ)) (exponentialBase z)
  let A := euler (depthA d ξ s z)
  let J := 1 + L*A
  let P := evaluateSeries z (transport B p s G).val
  let Q := evaluateSeries z (transport B p s F).val
  let Pz := evaluateSeries z (dz (transport B p s G).val)
  let Qz := evaluateSeries z (dz (transport B p s F).val)
  let θ := C (TauCeti.thetaConnectionForm d.n d.τ z)
  let lP := I (euler P)
  let lQ := I (euler Q)
  let Zζ := evaluateSeries z (Series.nabla d Z)
  let Tζ := evaluateSeries z (Series.nabla d T)
  have hT : evaluateSeries z T = I P := evaluateSeries_strictRead ..
  have hZ : evaluateSeries z Z = I Q := evaluateSeries_strictRead ..
  have hA : euler (evaluateSeries z (thetaPotential ξ)) = A := by
    congr 1
    ext j
    rw [coeff_evaluateSeries]
    exact (potential_at_conj d ξ z j).symm
  have hkZ := congrArg (evaluateSeries z) (kernel_strictRead_transport d hH p F)
  have hkT := congrArg (evaluateSeries z) (kernel_strictRead_transport d hH p G)
  have hDZ : evaluateSeries z (Series.D d Z) = -A * Zζ := by
    change evaluateSeries z (kernelOp d (thetaPotential ξ) Z) = _ at hkZ
    simp only [kernelOp,map_add,map_mul,map_zero,evaluateSeries_euler,hA] at hkZ
    change _ + A * Zζ = 0 at hkZ
    linear_combination hkZ
  have hDT : evaluateSeries z (Series.D d T) = -A * Tζ := by
    change evaluateSeries z (kernelOp d (thetaPotential ξ) T) = _ at hkT
    simp only [kernelOp,map_add,map_mul,map_zero,evaluateSeries_euler,hA] at hkT
    change _ + A * Tζ = 0 at hkT
    linear_combination hkT
  have hEZ : euler (evaluateSeries z Z) = J*lQ := hZ ▸ depthSubst_euler d ξ s z Q
  have hET : euler (evaluateSeries z T) = J*lP := hT ▸ depthSubst_euler d ξ s z P
  have hNZ := strictRead_nablaEval d hH p F z
  have hNT := strictRead_nablaEval d hH p G z
  change Zζ = I Qz + (L*Az)*lQ + L*evaluateSeries z (Series.D d Z) - θ*euler (evaluateSeries z Z) at hNZ
  change Tζ = I Pz + (L*Az)*lP + L*evaluateSeries z (Series.D d T) - θ*euler (evaluateSeries z T) at hNT
  rw [hDZ,hEZ] at hNZ
  rw [hDT,hET] at hNT
  have hP := congrArg I (symplectic_transport_eval B p s z F G hFG)
  change I (euler P * Qz - Pz * euler Q) = I P at hP
  simp only [map_sub,map_mul] at hP
  change lP * I Qz - I Pz * lQ = I P at hP
  have hJ : IsUnit J := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp only [J,A,map_add,map_mul,map_one, ← coeff_zero_eq_constantCoeff_apply (euler _),
      coeff_euler, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact isUnit_one
  simp only [map_sub,map_mul,evaluateSeries_euler]
  rw [hEZ,hET,hT]
  change J*lP*Zζ - Tζ*(J*lQ) = I P
  apply hJ.mul_right_inj.mp
  dsimp only [J] at hNZ hNT ⊢
  linear_combination (1+L*A)*lP*hNZ - (1+L*A)*lQ*hNT + (1+L*A)*hP

/-- Strict substitution carries the preserved Poisson bracket on each fixed-center slice
to preservation of the logarithmic form on the real slice. -/
theorem preservesForm_strictRead_transport (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (p : ℝ) (F G : entireSeries)
    (hFG : poissonBracket G F = (kappa⁻¹ : ℂ) • G) (hG : coeff 0 G.val = 0) :
    let ξ := H (conj d.τ)
    let B := (gaussianRectangle d hH).horizontalPath (realDepth d)
    let Z := strictRead d ξ (fun r ↦ transport B p r F)
    let T := strictRead d ξ (fun r ↦ transport B p r G)
    PreservesFormOn d (thetaPotential ξ) Z (Series.tail T) 1 Set.univ := by
  intro ξ B Z T
  have h0 : coeff 0 T = 0 := (coeff_zero_strictRead_transport d hH p G).trans hG
  have ht : X * Series.tail T = T := by
    ext j z
    cases j with
    | zero => simp [h0]
    | succ k => simp [Series.coeff_tail]
  have hkZ : kernelOp d (thetaPotential ξ) Z = 0 := kernel_strictRead_transport d hH p F
  have hkT : kernelOp d (thetaPotential ξ) T = 0 := kernel_strictRead_transport d hH p G
  refine preservesForm_of_smoothJacobian (fun z hz ↦ h0 ▸ EventuallyEq.rfl) ?_ ?_
    (nabla_thetaPotential ξ) ?_
  · rw [hkZ]
    exact fun _ _ _ ↦ rfl
  · rw [hkT]
    exact fun _ _ _ ↦ rfl
  · intro z hz
    rw [one_mul]
    apply Series.evaluate_eq_iff.mp
    apply mul_left_cancel₀ (evaluate_X_ne_zero z)
    have hJac : X * smoothJacobian Z T = euler T * wirtinger Z - wirtinger T * euler Z := by
      unfold smoothJacobian euler
      ring
    rw [← map_mul, ← map_mul, ht, hJac]
    have h := strictRead_wedge_eval d hH p F G hFG z
    change evaluateSeries z (euler T * Series.nabla d Z - Series.nabla d T * euler Z) =
      evaluateSeries z T at h
    rw [nabla_eq_wirtinger, nabla_eq_wirtinger] at h
    rw [show euler T * (wirtinger Z - conn d * euler Z) -
        (wirtinger T - conn d * euler T) * euler Z =
          euler T * wirtinger Z - wirtinger T * euler Z by ring] at h
    exact h

end FormalNeighborhoods
