module

public import EllipticNeighborhoods.Formal.Evaluate
public import EllipticNeighborhoods.Hamilton.Curvature
public import EllipticNeighborhoods.Hamilton.Rectangle

/-! The smooth flat rectangle of Hamiltonians obtained from the completed Gaussian fields. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter
open scoped ContDiff

private abbrev ComplexParameters := ℂ × ℂ × ℂ

private def extendedSeriesA (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ extendedFieldA d H m w

private def extendedSeriesU (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) : ℂ⟦X⟧ :=
  PowerSeries.mk fun m ↦ extendedFieldU d H m w

private def extendedLog (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) : ℂ⟦X⟧ :=
  C (d.τ - w.2.1)⁻¹ * extendedSeriesA d H w

private theorem extendedLog_zero (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) :
    constantCoeff (extendedLog d H w) = 0 := by
  simp [extendedLog, extendedSeriesA]

private def extendedCoordinate (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) :
    TauCeti.FormalCoordinate ℂ :=
  exponentialCoordinate (extendedLog d H w) (extendedLog_zero d H w)

private def extendedPrimedA (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) : ℂ⟦X⟧ :=
  (extendedCoordinate d H w).substAlgEquiv.symm (extendedSeriesA d H w)

private def extendedPrimedU (d : Data) (H : ℂ → Walls d) (w : ComplexParameters) : ℂ⟦X⟧ :=
  (extendedCoordinate d H w).substAlgEquiv.symm (extendedSeriesU d H w)

private theorem extendedSeriesA_ofReal (d : Data) (H : ℂ → Walls d) (s : ℝ) (u x : ℂ) :
    extendedSeriesA d H (s,u,x) = fieldA d (H u) s u x := by
  ext m
  rw [extendedSeriesA, coeff_mk, extendedFieldA_ofReal]

private theorem extendedSeriesU_ofReal (d : Data) (H : ℂ → Walls d) (s : ℝ) (u x : ℂ) :
    extendedSeriesU d H (s,u,x) = fieldU d (H u) s u x := by
  ext m
  rw [extendedSeriesU, coeff_mk, extendedFieldU_ofReal]

private theorem extendedCoordinate_ofReal (d : Data) (H : ℂ → Walls d) (s : ℝ) (u x : ℂ) :
    extendedCoordinate d H (s,u,x) = fieldCoordinate d (H u) s u x := by
  apply TauCeti.FormalCoordinate.ext
  change X * seriesExp (extendedLog d H (s,u,x)) = X * seriesExp (transverseLog d (H u) s u x)
  rw [extendedLog, extendedSeriesA_ofReal]
  rfl

private theorem extendedPrimedA_ofReal (d : Data) (H : ℂ → Walls d) (s : ℝ) (u x : ℂ) :
    extendedPrimedA d H (s,u,x) = primedFieldA d (H u) s u x := by
  rw [extendedPrimedA, extendedCoordinate_ofReal, extendedSeriesA_ofReal]
  rfl

private theorem extendedPrimedU_ofReal (d : Data) (H : ℂ → Walls d) (s : ℝ) (u x : ℂ) :
    extendedPrimedU d H (s,u,x) = primedFieldU d (H u) s u x := by
  rw [extendedPrimedU, extendedCoordinate_ofReal, extendedSeriesU_ofReal]
  rfl

private def analyticCoefficients (w : ComplexParameters) : Subalgebra ℂ (ComplexParameters → ℂ) where
  carrier := {f | AnalyticAt ℂ f w}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  algebraMap_mem' := fun _ ↦ analyticAt_const

private theorem analyticAt_extendedPrimed (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (w : ComplexParameters) (hu : w.2.1.im < 0) (hx : w.2.2 ≠ 0)
    (m : ℕ) :
    AnalyticAt ℂ (fun q ↦ coeff m (extendedPrimedA d H q)) w ∧
      AnalyticAt ℂ (fun q ↦ coeff m (extendedPrimedU d H q)) w := by
  let S := analyticCoefficients w
  have ha (j : ℕ) : (fun q ↦ coeff j (extendedSeriesA d H q)) ∈ S := by
    change AnalyticAt ℂ _ w
    simpa only [extendedSeriesA, coeff_mk] using (analyticAt_extendedFields d hH j w hu hx).1
  have hv (j : ℕ) : (fun q ↦ coeff j (extendedSeriesU d H q)) ∈ S := by
    change AnalyticAt ℂ _ w
    simpa only [extendedSeriesU, coeff_mk] using (analyticAt_extendedFields d hH j w hu hx).2
  have hper : AnalyticAt ℂ (fun q : ComplexParameters ↦ (d.τ - q.2.1)⁻¹) w := by
    have hs : AnalyticAt ℂ (fun q : ComplexParameters ↦ q.2) w := analyticAt_snd
    have hf : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ q.1) w.2 := analyticAt_fst
    apply (analyticAt_const.sub (hf.comp hs)).inv
    intro he
    change d.τ - w.2.1 = 0 at he
    have hi := congrArg Complex.im (sub_eq_zero.mp he)
    linarith [d.hτ]
  have hlog (j : ℕ) : (fun q ↦ coeff j (extendedLog d H q)) ∈ S := by
    change AnalyticAt ℂ _ w
    simp only [extendedLog, coeff_C_mul]
    exact hper.mul (show AnalyticAt ℂ (fun q ↦ coeff j (extendedSeriesA d H q)) w from ha j)
  have hc := exponentialCoordinate_coeff_mem S (extendedLog d H) hlog (extendedLog_zero d H)
  have hstrict (q : ComplexParameters) : coeff 1 (extendedCoordinate d H q).toPowerSeries = 1 := by
    exact (coeff_succ_X_mul 0 _).trans ((coeff_zero_eq_constantCoeff_apply _).trans
      (constantCoeff_seriesExp (extendedLog_zero d H q)))
  exact ⟨inverseSubstitution_coeff_mem S (extendedCoordinate d H) hc hstrict _ ha m,
    inverseSubstitution_coeff_mem S (extendedCoordinate d H) hc hstrict _ hv m⟩

/-- The lower half-plane ray parametrized by the logarithm of its depth. -/
def logVerticalParameter (d : Data) (t : ℝ) : ℂ := verticalParameter d.τ (Real.exp t)

theorem logVerticalParameter_im_neg (d : Data) (t : ℝ) : (logVerticalParameter d t).im < 0 := by
  simpa only [logVerticalParameter, verticalParameter, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    zero_sub] using neg_neg_of_pos (Real.exp_pos t)

/-- Multiplicative coordinate on the base in the additive uniformization. -/
def exponentialBase (z : ℂ) : ℂ := Complex.exp (kappa * z)

theorem exponentialBase_ne_zero (z : ℂ) : exponentialBase z ≠ 0 := Complex.exp_ne_zero _

private def realParameters (d : Data) (q : RectangleParameter × ℂ) : ComplexParameters :=
  ((q.1.1 : ℂ), logVerticalParameter d q.1.2, exponentialBase q.2)

private theorem smooth_realParameters (d : Data) : ContDiff ℝ ∞ (realParameters d) := by
  have hs : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ (q.1.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)
  have hu : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ logVerticalParameter d q.1.2) := by
    unfold logVerticalParameter verticalParameter
    exact contDiff_const.sub
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
        (contDiff_snd.comp contDiff_fst))).mul contDiff_const)
  have hx : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ exponentialBase q.2) := by
    unfold exponentialBase
    have he : ContDiff ℂ ∞ (fun z : ℂ ↦ Complex.exp (kappa * z)) :=
      Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    exact (he.restrict_scalars ℝ).comp contDiff_snd
  exact hs.prodMk (hu.prodMk hx)

/-- The strict-coordinate series of the horizontal Gaussian field on the additive cover. -/
def rectangleA (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) : Series :=
  PowerSeries.mk fun m z ↦ coeff m (primedFieldA d (H (logVerticalParameter d p.2)) p.1
    (logVerticalParameter d p.2) (exponentialBase z))

/-- The strict-coordinate series of the flux on the additive cover. -/
def rectangleU (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) : Series :=
  PowerSeries.mk fun m z ↦ coeff m (primedFieldU d (H (logVerticalParameter d p.2)) p.1
    (logVerticalParameter d p.2) (exponentialBase z))

theorem coeff_rectangleA (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) (m : ℕ) (z : ℂ) :
    coeff m (rectangleA d H p) z = coeff m (primedFieldA d (H (logVerticalParameter d p.2))
      p.1 (logVerticalParameter d p.2) (exponentialBase z)) :=
  congrFun (coeff_mk _ _) z

theorem coeff_rectangleU (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) (m : ℕ) (z : ℂ) :
    coeff m (rectangleU d H p) z = coeff m (primedFieldU d (H (logVerticalParameter d p.2))
      p.1 (logVerticalParameter d p.2) (exponentialBase z)) :=
  congrFun (coeff_mk _ _) z

private theorem coeff_rectangleA_eq (d : Data) (H : ℂ → Walls d) (q : RectangleParameter × ℂ) (m : ℕ) :
    coeff m (rectangleA d H q.1) q.2 = coeff m (extendedPrimedA d H (realParameters d q)) := by
  rw [coeff_rectangleA, realParameters, extendedPrimedA_ofReal]

private theorem coeff_rectangleU_eq (d : Data) (H : ℂ → Walls d) (q : RectangleParameter × ℂ) (m : ℕ) :
    coeff m (rectangleU d H q.1) q.2 = coeff m (extendedPrimedU d H (realParameters d q)) := by
  rw [coeff_rectangleU, realParameters, extendedPrimedU_ofReal]

theorem smooth_rectangleFields (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H) :
    SmoothRectangleSeries (rectangleA d H) ∧ SmoothRectangleSeries (rectangleU d H) := by
  have ha (q : RectangleParameter × ℂ) (m : ℕ) := analyticAt_extendedPrimed d hH
    (realParameters d q) (logVerticalParameter_im_neg d q.1.2) (exponentialBase_ne_zero q.2) m
  constructor
  · intro m
    simp_rw [coeff_rectangleA_eq]
    exact contDiff_iff_contDiffAt.mpr fun q ↦
      ((ha q m).1.contDiffAt.restrict_scalars ℝ).fun_comp q (smooth_realParameters d).contDiffAt
  · intro m
    simp_rw [coeff_rectangleU_eq]
    exact contDiff_iff_contDiffAt.mpr fun q ↦
      ((ha q m).2.contDiffAt.restrict_scalars ℝ).fun_comp q (smooth_realParameters d).contDiffAt

theorem entire_rectangleFields (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (p : RectangleParameter) : Entire (rectangleA d H p) ∧ Entire (rectangleU d H p) := by
  have hp (z : ℂ) : AnalyticAt ℂ (fun w : ℂ ↦ realParameters d (p,w)) z := by
    have hx : AnalyticAt ℂ exponentialBase z := by
      exact (((analyticAt_const (v := kappa)) : AnalyticAt ℂ (fun _ : ℂ ↦ kappa) z).mul
        (analyticAt_id (z := z))).cexp
    have hs : AnalyticAt ℂ (fun _ : ℂ ↦ (p.1 : ℂ)) z := analyticAt_const
    have ht : AnalyticAt ℂ (fun _ : ℂ ↦ logVerticalParameter d p.2) z := analyticAt_const
    exact hs.prod (ht.prod hx)
  have ha (z : ℂ) (m : ℕ) := analyticAt_extendedPrimed d hH
    (realParameters d (p,z)) (logVerticalParameter_im_neg d p.2) (exponentialBase_ne_zero z) m
  constructor
  · intro m z
    have he : coeff m (rectangleA d H p) = fun w ↦ coeff m (extendedPrimedA d H (realParameters d (p,w))) :=
      funext fun w ↦ coeff_rectangleA_eq d H (p,w) m
    rw [he]
    exact (ha z m).1.fun_comp (x := z)
      (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedA d H w)) (hp z)
  · intro m z
    have he : coeff m (rectangleU d H p) = fun w ↦ coeff m (extendedPrimedU d H (realParameters d (p,w))) :=
      funext fun w ↦ coeff_rectangleU_eq d H (p,w) m
    rw [he]
    exact (ha z m).2.fun_comp (x := z)
      (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedU d H w)) (hp z)

private theorem hasSeriesDerivAt_primedA_u (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasSeriesDerivAt (fun v ↦ primedFieldA d (H v) s v x)
      (seriesDeriv (fun v ↦ primedFieldA d (H v) s v x) u) u := by
  intro m
  rw [coeff_seriesDeriv]
  have hp : AnalyticAt ℂ (fun v : ℂ ↦ ((s : ℂ), v, x)) u :=
    (analyticAt_const (v := (s : ℂ))).prod (analyticAt_id.prod (analyticAt_const (v := x)))
  have ha := (analyticAt_extendedPrimed d hH (s,u,x) hu hx m).1
  have hc := ha.fun_comp (x := u) (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedA d H w)) hp
  simp only [extendedPrimedA_ofReal] at hc
  exact hc.differentiableAt.hasDerivAt

private theorem hasSeriesDerivAt_primedU_s (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasSeriesDerivAt (fun r : ℝ ↦ primedFieldU d (H u) r u x)
      (seriesDeriv (fun r : ℝ ↦ primedFieldU d (H u) r u x) s) s := by
  intro m
  rw [coeff_seriesDeriv]
  have hp : ContDiff ℝ ∞ (fun r : ℝ ↦ ((r : ℂ), u, x)) :=
    Complex.ofRealCLM.contDiff.prodMk contDiff_const
  have ha := (analyticAt_extendedPrimed d hH (s,u,x) hu hx m).2
  have hc := (ha.contDiffAt (n := ∞) |>.restrict_scalars ℝ).fun_comp s
    (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedU d H w)) hp.contDiffAt
  simp only [extendedPrimedU_ofReal] at hc
  exact (hc.differentiableAt (by simp)).hasDerivAt

private theorem hasSeriesDerivAt_primed_x (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasSeriesDerivAt (fun y ↦ primedFieldA d (H u) s u y)
      (seriesDeriv (fun y ↦ primedFieldA d (H u) s u y) x) x ∧
    HasSeriesDerivAt (fun y ↦ primedFieldU d (H u) s u y)
      (seriesDeriv (fun y ↦ primedFieldU d (H u) s u y) x) x := by
  have hp : AnalyticAt ℂ (fun y : ℂ ↦ ((s : ℂ), u, y)) x :=
    (analyticAt_const (v := (s : ℂ))).prod ((analyticAt_const (v := u)).prod analyticAt_id)
  constructor
  · intro m
    rw [coeff_seriesDeriv]
    have ha := (analyticAt_extendedPrimed d hH (s,u,x) hu hx m).1
    have hc := ha.fun_comp (x := x) (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedA d H w)) hp
    simp only [extendedPrimedA_ofReal] at hc
    exact hc.differentiableAt.hasDerivAt
  · intro m
    rw [coeff_seriesDeriv]
    have ha := (analyticAt_extendedPrimed d hH (s,u,x) hu hx m).2
    have hc := ha.fun_comp (x := x) (g := fun w : ComplexParameters ↦ coeff m (extendedPrimedU d H w)) hp
    simp only [extendedPrimedU_ofReal] at hc
    exact hc.differentiableAt.hasDerivAt

private theorem hasDerivAt_logVerticalParameter (d : Data) (t : ℝ) :
    HasDerivAt (logVerticalParameter d) ((-(Real.exp t : ℂ)) * Complex.I) t := by
  have he := (Complex.ofRealCLM.hasDerivAt (x := Real.exp t)).scomp t (Real.hasDerivAt_exp t)
  have he' : HasDerivAt (fun r : ℝ ↦ (Real.exp r : ℂ)) (Real.exp t : ℂ) t := by
    convert he using 1
    · funext r
      simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_exp]
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.real_smul, mul_one]
  change HasDerivAt (fun r : ℝ ↦ (d.τ.re : ℂ) - (Real.exp r : ℂ) * Complex.I)
    (-(Real.exp t : ℂ) * Complex.I) t
  rw [neg_mul]
  exact (he'.mul_const Complex.I).const_sub (d.τ.re : ℂ)

private theorem hasDerivAt_exponentialBase (z : ℂ) :
    HasDerivAt exponentialBase (kappa * exponentialBase z) z := by
  have h := (Complex.hasDerivAt_exp (kappa * z)).comp z ((hasDerivAt_id z).const_mul kappa)
  change HasDerivAt (fun w : ℂ ↦ Complex.exp (kappa * w)) (kappa * Complex.exp (kappa * z)) z
  simpa only [Function.comp_def, id_eq, mul_one, mul_left_comm, mul_comm] using h

theorem evaluateSeries_euler (z : ℂ) (F : Series) :
    evaluateSeries z (euler F) = euler (evaluateSeries z F) := by
  ext m
  simp only [coeff_evaluateSeries, coeff_euler, Pi.mul_apply, Pi.natCast_apply]

theorem evaluateSeries_C (z : ℂ) (f : ℂ → ℂ) :
    evaluateSeries z (C f) = C (f z) := PowerSeries.map_C _ _

private theorem evaluateSeries_directionA (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t : ℝ) (z : ℂ) :
    let u := logVerticalParameter d t
    let x := exponentialBase z
    evaluateSeries z (rectangleDirection (0,1) (rectangleA d H) (s,t)) =
      C ((-(Real.exp t : ℂ)) * Complex.I) * seriesDeriv (fun v ↦ primedFieldA d (H v) s v x) u := by
  intro u x
  ext m
  rw [coeff_evaluateSeries, coeff_C_mul]
  have hp := hasDerivAt_rectangleRight (smooth_rectangleFields d hH).1 s t m z
  simp only [coeff_rectangleA] at hp
  have hd := hasSeriesDerivAt_primedA_u d hH s (logVerticalParameter_im_neg d t)
    (exponentialBase_ne_zero z) m
  exact hp.unique (by
    rw [mul_comm]
    exact hd.comp t (hasDerivAt_logVerticalParameter d t))

private theorem evaluateSeries_directionU (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t : ℝ) (z : ℂ) :
    let u := logVerticalParameter d t
    let x := exponentialBase z
    evaluateSeries z (rectangleDirection (1,0) (rectangleU d H) (s,t)) =
      seriesDeriv (fun r : ℝ ↦ primedFieldU d (H u) r u x) s := by
  intro u x
  ext m
  rw [coeff_evaluateSeries]
  have hp := hasDerivAt_rectangleLeft (smooth_rectangleFields d hH).2 s t m z
  simp only [coeff_rectangleU] at hp
  exact hp.unique (hasSeriesDerivAt_primedU_s d hH s (logVerticalParameter_im_neg d t)
    (exponentialBase_ne_zero z) m)

private theorem evaluateSeries_dz_rectangleFields (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t : ℝ) (z : ℂ) :
    let u := logVerticalParameter d t
    let x := exponentialBase z
    evaluateSeries z (dz (rectangleA d H (s,t))) = seriesZ (fun y ↦ primedFieldA d (H u) s u y) x ∧
    evaluateSeries z (dz (rectangleU d H (s,t))) = seriesZ (fun y ↦ primedFieldU d (H u) s u y) x := by
  intro u x
  have h := hasSeriesDerivAt_primed_x d hH s (logVerticalParameter_im_neg d t) (exponentialBase_ne_zero z)
  constructor
  · ext m
    rw [coeff_evaluateSeries, coeff_dz, seriesZ, coeff_C_mul]
    have hc := (h.1 m).comp z (hasDerivAt_exponentialBase z)
    simp only [Function.comp_def, mul_comm] at hc
    rw [show coeff m (rectangleA d H (s,t)) = fun w ↦ coeff m (primedFieldA d (H u) s u
      (exponentialBase w)) from funext (coeff_rectangleA d H (s,t) m)]
    exact hc.deriv
  · ext m
    rw [coeff_evaluateSeries, coeff_dz, seriesZ, coeff_C_mul]
    have hc := (h.2 m).comp z (hasDerivAt_exponentialBase z)
    simp only [Function.comp_def, mul_comm] at hc
    rw [show coeff m (rectangleU d H (s,t)) = fun w ↦ coeff m (primedFieldU d (H u) s u
      (exponentialBase w)) from funext (coeff_rectangleU d H (s,t) m)]
    exact hc.deriv

/-- The Hamiltonian for changing the Gaussian center. -/
def gaussianHorizontal (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) : Series :=
  C (fun _ ↦ -kappa) * rectangleA d H p

/-- The Hamiltonian for changing the logarithm of the Gaussian depth. -/
def gaussianVertical (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) : Series :=
  C (fun _ ↦ Complex.I * kappa * (Real.exp p.2 : ℂ)) * rectangleU d H p

theorem smooth_gaussianHamiltonians (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) :
    SmoothRectangleSeries (gaussianHorizontal d H) ∧ SmoothRectangleSeries (gaussianVertical d H) := by
  constructor
  · intro m
    simp only [gaussianHorizontal, coeff_C_mul, Pi.mul_apply]
    exact contDiff_const.mul ((smooth_rectangleFields d hH).1 m)
  · intro m
    simp only [gaussianVertical, coeff_C_mul, Pi.mul_apply]
    have he : ContDiff ℝ ∞ (fun q : RectangleParameter × ℂ ↦ (Real.exp q.1.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_snd.comp contDiff_fst))
    exact (contDiff_const.mul he).mul ((smooth_rectangleFields d hH).2 m)

theorem entire_gaussianHamiltonians (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (p : RectangleParameter) :
    Entire (gaussianHorizontal d H p) ∧ Entire (gaussianVertical d H p) := by
  constructor
  · intro m z
    simp only [gaussianHorizontal, coeff_C_mul]
    exact analyticAt_const.mul ((entire_rectangleFields d hH p).1 m z)
  · intro m z
    simp only [gaussianVertical, coeff_C_mul]
    exact analyticAt_const.mul ((entire_rectangleFields d hH p).2 m z)

private theorem constantCoeff_inverseSubstitution (φ : TauCeti.FormalCoordinate ℂ) (F : ℂ⟦X⟧) :
    constantCoeff (φ.substAlgEquiv.symm F) = constantCoeff F := by
  rw [TauCeti.FormalCoordinate.substAlgEquiv_symm, TauCeti.FormalCoordinate.substAlgEquiv_apply,
    constantCoeff_subst_of_constantCoeff_zero' (φ⁻¹).constantCoeff_toPowerSeries, Algebra.algebraMap_self,
    RingHom.id_apply]

theorem positive_gaussianHamiltonians (d : Data) (H : ℂ → Walls d) (p : RectangleParameter) :
    coeff 0 (gaussianHorizontal d H p) = 0 ∧ coeff 0 (gaussianVertical d H p) = 0 := by
  constructor
  · ext z
    rw [gaussianHorizontal, coeff_C_mul, Pi.mul_apply, coeff_rectangleA, primedFieldA,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inverseSubstitution,
      ← coeff_zero_eq_constantCoeff_apply, coeff_fieldA]
    simp
  · ext z
    rw [gaussianVertical, coeff_C_mul, Pi.mul_apply, coeff_rectangleU, primedFieldU,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_inverseSubstitution,
      ← coeff_zero_eq_constantCoeff_apply, coeff_fieldU]
    simp

private theorem direction_gaussianHorizontal (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t : ℝ) :
    rectangleDirection (0,1) (gaussianHorizontal d H) (s,t) =
      C (fun _ ↦ -kappa) * rectangleDirection (0,1) (rectangleA d H) (s,t) := by
  ext m z
  simp only [coeff_C_mul, Pi.mul_apply]
  have ha := hasDerivAt_rectangleRight (smooth_rectangleFields d hH).1 s t m z
  have hh := hasDerivAt_rectangleRight (smooth_gaussianHamiltonians d hH).1 s t m z
  apply hh.unique
  simpa only [gaussianHorizontal, coeff_C_mul, Pi.mul_apply] using ha.const_mul (-kappa)

private theorem direction_gaussianVertical (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s t : ℝ) :
    rectangleDirection (1,0) (gaussianVertical d H) (s,t) =
      C (fun _ ↦ Complex.I * kappa * (Real.exp t : ℂ)) * rectangleDirection (1,0) (rectangleU d H) (s,t) := by
  ext m z
  simp only [coeff_C_mul, Pi.mul_apply]
  have hv := hasDerivAt_rectangleLeft (smooth_rectangleFields d hH).2 s t m z
  have hh := hasDerivAt_rectangleLeft (smooth_gaussianHamiltonians d hH).2 s t m z
  apply hh.unique
  simpa only [gaussianVertical, coeff_C_mul, Pi.mul_apply] using
    hv.const_mul (Complex.I * kappa * (Real.exp t : ℂ))

theorem euler_const_C_mul (a : ℂ) (F : Series) :
    euler (C (fun _ ↦ a) * F) = C (fun _ ↦ a) * euler F := by
  ext m z
  simp only [coeff_euler, coeff_C_mul, Pi.mul_apply, Pi.natCast_apply]
  ring

theorem dz_const_C_mul (a : ℂ) (F : Series) :
    dz (C (fun _ ↦ a) * F) = C (fun _ ↦ a) * dz F := by
  ext m z
  simp only [coeff_dz, coeff_C_mul, Pi.mul_apply]
  exact deriv_const_mul_field a

/-- The completed Gaussian fields have zero curvature on every real rectangle. -/
theorem gaussian_curvature (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (p : RectangleParameter) :
    rectangleDirection (0,1) (gaussianHorizontal d H) p -
      rectangleDirection (1,0) (gaussianVertical d H) p +
        bracket (gaussianHorizontal d H p) (gaussianVertical d H p) = 0 := by
  obtain ⟨s,t⟩ := p
  let u := logVerticalParameter d t
  ext m z
  let x := exponentialBase z
  obtain ⟨hAz, hUz⟩ := evaluateSeries_dz_rectangleFields d hH s t z
  have hA : evaluateSeries z (rectangleA d H (s,t)) = primedFieldA d (H u) s u x := by
    ext j
    rw [coeff_evaluateSeries, coeff_rectangleA]
  have hU : evaluateSeries z (rectangleU d H (s,t)) = primedFieldU d (H u) s u x := by
    ext j
    rw [coeff_evaluateSeries, coeff_rectangleU]
  have he :
      evaluateSeries z (rectangleDirection (0,1) (gaussianHorizontal d H) (s,t) -
        rectangleDirection (1,0) (gaussianVertical d H) (s,t) +
          bracket (gaussianHorizontal d H (s,t)) (gaussianVertical d H (s,t))) = 0 := by
    rw [direction_gaussianHorizontal d hH, direction_gaussianVertical d hH]
    unfold bracket gaussianHorizontal gaussianVertical
    simp only [euler_const_C_mul, dz_const_C_mul, map_add, map_sub, map_mul, evaluateSeries_C,
      evaluateSeries_directionA d hH, evaluateSeries_directionU d hH, evaluateSeries_euler, hA, hU]
    rw [hAz, hUz]
    let c := Complex.I * kappa * (Real.exp t : ℂ)
    have h₁ : C (-kappa) * C (-(Real.exp t : ℂ) * Complex.I) = C c := by
      rw [← map_mul]
      congr 1
      dsimp [c]
      ring
    have h₂ : C kappa⁻¹ * (C (-kappa) * C c) = -C c := by
      rw [← map_mul, ← map_mul, ← map_neg]
      congr 1
      field_simp [kappa_ne_zero]
    simp only [← map_mul (C : ℂ →+* ℂ⟦X⟧)]
    rw [← mul_assoc (C (-kappa)), h₁]
    have hf := flat d hH s (logVerticalParameter_im_neg d t) (exponentialBase_ne_zero z)
    dsimp only at hf
    calc
      _ = C c * (seriesDeriv (fun v ↦ primedFieldA d (H v) s v x) u -
          seriesDeriv (fun r : ℝ ↦ primedFieldU d (H u) r u x) s) +
        (C kappa⁻¹ * (C (-kappa) * C c)) *
          (euler (primedFieldA d (H u) s u x) * seriesZ (fun y ↦ primedFieldU d (H u) s u y) x -
            seriesZ (fun y ↦ primedFieldA d (H u) s u y) x * euler (primedFieldU d (H u) s u x)) := by ring
      _ = 0 := by
        rw [h₂]
        have hc := congrArg (fun P : ℂ⟦X⟧ ↦ C c * P) hf
        rw [mul_zero] at hc
        linear_combination hc
  have hm := congrArg (coeff m) he
  simpa only [coeff_evaluateSeries, map_zero, Pi.zero_apply] using hm

/-- The Hamiltonian rectangle for a completion on the vertical ray. -/
def gaussianRectangle (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H) :
    HamiltonRectangle where
  horizontal := gaussianHorizontal d H
  vertical := gaussianVertical d H
  horizontal_smooth := (smooth_gaussianHamiltonians d hH).1
  vertical_smooth := (smooth_gaussianHamiltonians d hH).2
  horizontal_entire p := (entire_gaussianHamiltonians d hH p).1
  vertical_entire p := (entire_gaussianHamiltonians d hH p).2
  horizontal_positive p := (positive_gaussianHamiltonians d H p).1
  vertical_positive p := (positive_gaussianHamiltonians d H p).2
  curvature := gaussian_curvature d hH

end EllipticNeighborhoods
