module

public import EllipticNeighborhoods.Geometry.Sections
public import Mathlib.Analysis.Complex.Liouville
public import TauCeti.Analysis.Complex.Wirtinger.FlatTorus.Inverse

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex PowerSeries TauCeti
open scoped ComplexConjugate ContDiff Topology

/-- The transformation law of a coefficient multiplying v^m. -/
def CoefficientLaw (d : Data) (m : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ l z, d.factor l z ^ m * f (d.shift l z) = f z

theorem CoefficientLaw.readGlobal {d : Data} (A : Global d) (m : ℕ) :
    CoefficientLaw d m (coeff m (EllipticNeighborhoods.readGlobal A)) := by
  intro l z
  simpa only [deckPull, coeff_mk] using
    congrFun (congrArg (coeff m) (deckPull_readGlobal A l)) z

theorem factor_pow (d : Data) (m : ℕ) (l : ℤ × ℤ) (z : ℂ) :
    d.factor l z ^ m = thetaFactor ((d.n : ℤ) * m) d.τ 0 0 l.1 l.2 z := by
  simp only [Data.factor, thetaFactor_def, ofReal_zero, mul_zero, add_zero, zero_sub,
    ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem CoefficientLaw.apply_shift {d : Data} {m : ℕ} {f : ℂ → ℂ}
    (h : CoefficientLaw d m f) (l : ℤ × ℤ) (z : ℂ) :
    f (d.shift l z) = thetaFactor (-((d.n : ℤ) * m)) d.τ 0 0 l.1 l.2 z * f z := by
  rw [← h l z, ← mul_assoc, factor_pow, thetaFactor_mul_thetaFactor]
  simp [thetaFactor_def]

/-- The coefficient of the Chern derivative in the holomorphic normal frame. -/
def normalNabla (d : Data) (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerDeriv f z 1 + thetaConnectionForm (-((d.n : ℤ) * m)) d.τ z * f z

theorem coeff_nabla (d : Data) (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (Series.nabla d F) z = normalNabla d m (coeff m F) z := by
  simp only [Series.nabla, coeff_mk, normalNabla, thetaConnectionForm_def]
  push_cast
  ring

private theorem fderiv_shift (d : Data) (l : ℤ × ℤ) (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (d.shift l w)) z = fderiv ℝ f (d.shift l z) := by
  simpa only [Data.shift, add_assoc] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := f) ((l.1 : ℂ) + l.2 * d.τ))

private theorem deriv_shift (d : Data) (l : ℤ × ℤ) (f : ℂ → ℂ) (z : ℂ) :
    wirtingerDeriv (fun w ↦ f (d.shift l w)) z 1 = wirtingerDeriv f (d.shift l z) 1 := by
  simp only [wirtingerDeriv_apply, fderiv_shift]

private theorem conjDeriv_shift (d : Data) (l : ℤ × ℤ) (f : ℂ → ℂ) (z : ℂ) :
    conjWirtingerDeriv (fun w ↦ f (d.shift l w)) z 1 =
      conjWirtingerDeriv f (d.shift l z) 1 := by
  simp only [conjWirtingerDeriv_apply, fderiv_shift]

/-- On an open subset of the cover stable under the given shift, D respects the transition rules. -/
theorem normalD_shift {d : Data} (m : ℕ) (l : ℤ × ℤ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hl : ∀ᶠ w in 𝓝 z, d.factor l w ^ m * f (d.shift l w) = f w) :
    d.factor l z ^ m * normalD d.τ f (d.shift l z) = normalD d.τ f z := by
  let e := thetaFactor (-((d.n : ℤ) * m)) d.τ 0 0 l.1 l.2
  have he (w : ℂ) : e w * d.factor l w ^ m = 1 := by
    rw [show e w = thetaFactor (-((d.n : ℤ) * m)) d.τ 0 0 l.1 l.2 w from rfl, factor_pow,
      thetaFactor_mul_thetaFactor]
    simp [thetaFactor_def]
  have h : (fun w ↦ f (d.shift l w)) =ᶠ[𝓝 z] (fun w ↦ e w * f w) := by
    filter_upwards [hl] with w hw
    rw [← hw, ← mul_assoc, he, one_mul]
  have hdiff : DifferentiableAt ℂ e z := (hasDerivAt_thetaFactor _ _ _).differentiableAt
  have hD : normalD d.τ (fun w ↦ f (d.shift l w)) z =
      normalD d.τ (fun w ↦ e w * f w) z := by
    simp only [normalD, conjWirtingerDeriv_apply, h.fderiv_eq]
  rw [normalD_mul d.τ (hdiff.restrictScalars ℝ) hf,
    (normalD_eq_zero_iff d.hτ (hdiff.restrictScalars ℝ)).mpr hdiff, mul_zero, add_zero] at hD
  simp only [normalD, conjDeriv_shift] at hD
  simp only [normalD]
  rw [hD, ← mul_assoc, mul_comm (d.factor l z ^ m) (e z), he, one_mul]

theorem D_descends {d : Data} {F : Series} (l : ℤ × ℤ)
    (hs : ∀ m, Differentiable ℝ (coeff m F)) (hl : deckPull d l F = F) :
    deckPull d l (Series.D d F) = Series.D d F := by
  ext m z
  simp only [deckPull, Series.D, coeff_mk]
  exact normalD_shift m l (hs m z) (Filter.Eventually.of_forall fun w ↦ by
    simpa only [deckPull, coeff_mk] using congrFun (congrArg (coeff m) hl) w)

/-- The connection term compensates for the logarithmic derivative of the deck factor. -/
theorem normalNabla_shift {d : Data} (m : ℕ) (l : ℤ × ℤ) {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z)
    (hl : ∀ᶠ w in 𝓝 z, d.factor l w ^ m * f (d.shift l w) = f w) :
    d.factor l z ^ m * normalNabla d m f (d.shift l z) = normalNabla d m f z := by
  let k := -((d.n : ℤ) * m)
  let e := thetaFactor k d.τ 0 0 l.1 l.2
  have he (w : ℂ) : e w * d.factor l w ^ m = 1 := by
    rw [show e w = thetaFactor k d.τ 0 0 l.1 l.2 w from rfl, factor_pow,
      thetaFactor_mul_thetaFactor]
    simp [k, thetaFactor_def]
  have h : (fun w ↦ f (d.shift l w)) =ᶠ[𝓝 z] (fun w ↦ e w * f w) := by
    filter_upwards [hl] with w hw
    rw [← hw, ← mul_assoc, he, one_mul]
  have hderiv : HasDerivAt e (-(2 * Real.pi * I * k * l.2) * e z) z :=
    hasDerivAt_thetaFactor _ _ _
  have hn : wirtingerDeriv f (d.shift l z) 1 = wirtingerDeriv (fun w ↦ e w * f w) z 1 := by
    rw [← deriv_shift d l f z]
    simp only [wirtingerDeriv_apply, h.fderiv_eq]
  have ht := thetaConnectionForm_add_add_logDeriv_thetaFactor (k := k) (α := 0) (β := 0)
    (ne_of_gt d.hτ) l.1 l.2 z
  rw [logDeriv_thetaFactor] at ht
  change thetaConnectionForm k d.τ (d.shift l z) + _ = thetaConnectionForm k d.τ z at ht
  change _ = wirtingerDeriv (fun w ↦ e w • f w) z 1 at hn
  rw [wirtingerDeriv_smul_apply (hderiv.differentiableAt.restrictScalars ℝ) hf,
    hderiv.differentiableAt.wirtingerDeriv_eq_fderiv, hderiv.hasFDerivAt.fderiv] at hn
  simp only [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply, one_mul] at hn
  change d.factor l z ^ m * (_ + thetaConnectionForm k d.τ (d.shift l z) * _) =
    _ + thetaConnectionForm k d.τ z * _
  rw [hn, h.eq_of_nhds, ← ht]
  linear_combination (wirtingerDeriv f z 1 +
    (thetaConnectionForm k d.τ (d.shift l z) - 2 * Real.pi * I * k * l.2) * f z) * he z

theorem nabla_descends {d : Data} {F : Series} (l : ℤ × ℤ)
    (hs : ∀ m, Differentiable ℝ (coeff m F)) (hl : deckPull d l F = F) :
    deckPull d l (Series.nabla d F) = Series.nabla d F := by
  ext m z
  simp only [deckPull, coeff_mk, coeff_nabla]
  exact normalNabla_shift m l (hs m z) (Filter.Eventually.of_forall fun w ↦ by
    simpa only [deckPull, coeff_mk] using congrFun (congrArg (coeff m) hl) w)

/-- The value of D on an open is determined by the restriction of the input to that open. -/
theorem Series.sameOn_D {d : Data} {U : TopologicalSpace.Opens ℂ} {F G : Series}
    (h : Series.sameOn U F G) : Series.sameOn U (Series.D d F) (Series.D d G) := by
  intro z hz m
  simp only [Series.D, coeff_mk, normalD, conjWirtingerDeriv_apply,
    (Series.eventuallyEq_coeff h hz m).fderiv_eq]

/-- The same locality property for the Chern derivative. -/
theorem Series.sameOn_nabla {d : Data} {U : TopologicalSpace.Opens ℂ} {F G : Series}
    (h : Series.sameOn U F G) : Series.sameOn U (Series.nabla d F) (Series.nabla d G) := by
  intro z hz m
  simp only [coeff_nabla, normalNabla, wirtingerDeriv_apply,
    (Series.eventuallyEq_coeff h hz m).fderiv_eq, h z hz m]

private theorem mem_range_onLifts_iff {d : Data} {W : TopologicalSpace.Opens d.E} (F : Series) :
    F.onLifts d W ∈ Set.range (readSection (d := d) (W := W)) ↔
      (∀ m, ContDiffOn ℝ ∞ (coeff m F) (lifts d W)) ∧
      ∀ m (l : ℤ × ℤ) (z : lifts d W),
        d.factor l z ^ m * coeff m F (d.shift l z) = coeff m F z := by
  rw [mem_range_readSection_iff]
  simp only [Series.coeff_onLifts]
  refine and_congr_left' (forall_congr' fun m ↦ ?_)
  exact contDiffOn_congr fun z hz ↦ Series.readLocal_onLifts F z hz m

theorem D_readSection {d : Data} {W : TopologicalSpace.Opens d.E} (a : SmoothSeries d W) :
    (Series.D d (readLocal (readSection a))).onLifts d W ∈ Set.range readSection := by
  have ha := (mem_range_readSection_iff (readSection a)).mp ⟨a, rfl⟩
  refine (mem_range_onLifts_iff _).mpr ⟨fun m ↦ ?_, fun m l z ↦ ?_⟩
  · simp only [Series.D, coeff_mk]
    exact contDiffOn_const.mul
      ((ha.1 m).conjWirtingerDeriv_apply_of_isOpen (lifts d W).isOpen (by simp) 1)
  · simp only [Series.D, coeff_mk]
    apply normalD_shift m l
    · exact ((ha.1 m).contDiffAt ((lifts d W).isOpen.mem_nhds z.property)).differentiableAt
        (by simp)
    · filter_upwards [(lifts d W).isOpen.mem_nhds z.property] with w hw
      rw [coeff_readLocal_of_mem _ hw, coeff_readLocal_of_mem _ (shift_mem_lifts l ⟨w, hw⟩)]
      exact ha.2 m l ⟨w, hw⟩

theorem nabla_readSection {d : Data} {W : TopologicalSpace.Opens d.E} (a : SmoothSeries d W) :
    (Series.nabla d (readLocal (readSection a))).onLifts d W ∈ Set.range readSection := by
  have ha := (mem_range_readSection_iff (readSection a)).mp ⟨a, rfl⟩
  refine (mem_range_onLifts_iff _).mpr ⟨fun m ↦ ?_, fun m l z ↦ ?_⟩
  · simp only [Series.nabla, coeff_mk]
    have hc : ContDiff ℝ ∞ (thetaConnectionForm d.n d.τ) := by
      rw [funext fun z ↦ thetaConnectionForm_def (k := d.n) (τ := d.τ) z]
      change ContDiff ℝ ∞
        (fun z : ℂ ↦ 2 * Real.pi * I * d.n * ofRealCLM (imCLM z) / (d.τ.im : ℂ))
      fun_prop
    exact ((ha.1 m).wirtingerDeriv_apply_of_isOpen (lifts d W).isOpen (by simp) 1).sub
      ((hc.contDiffOn.mul contDiffOn_const).mul (ha.1 m))
  · simp only [coeff_nabla]
    apply normalNabla_shift m l
    · exact ((ha.1 m).contDiffAt ((lifts d W).isOpen.mem_nhds z.property)).differentiableAt
        (by simp)
    · filter_upwards [(lifts d W).isOpen.mem_nhds z.property] with w hw
      rw [coeff_readLocal_of_mem _ hw, coeff_readLocal_of_mem _ (shift_mem_lifts l ⟨w, hw⟩)]
      exact ha.2 m l ⟨w, hw⟩

/-- Holomorphic coefficients of order zero are constant. -/
theorem normalD_global_const {d : Data} {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hdeck : CoefficientLaw d 0 f) (hD : normalD d.τ f = 0) :
    ∀ z, f z = f 0 := by
  have hol : Differentiable ℂ f := fun z ↦
    (normalD_eq_zero_iff d.hτ (hf z)).mp (congrFun hD z)
  have h₁ (z : ℂ) : f (z + 1) = cexp (2 * Real.pi * I * (0 : ℝ)) * f z := by
    simpa [Data.shift] using hdeck (1, 0) z
  have h₂ (z : ℂ) : f (z + d.τ) =
      cexp (2 * Real.pi * I * (0 : ℝ) - Real.pi * I * (0 : ℤ) * d.τ -
        2 * Real.pi * I * (0 : ℤ) * z) * f z := by
    simpa [Data.shift] using hdeck (0, 1) z
  obtain ⟨C, hC⟩ := exists_thetaMetric_mul_norm_sq_le (ne_of_gt d.hτ) hf.continuous h₁ h₂
  have hbounded : Bornology.IsBounded (Set.range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C + 1, ?_⟩
    rintro a ⟨z, rfl⟩
    have h := hC z
    simp [thetaMetric_def] at h
    nlinarith [sq_nonneg (‖f z‖ - 1)]
  exact fun z ↦ hol.apply_eq_apply_of_bounded hbounded z 0

/-- Negative tensor powers of the normal bundle admit no holomorphic global coefficient. -/
theorem normalD_global_zero {d : Data} {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) (hdeck : CoefficientLaw d m f) (hD : normalD d.τ f = 0) :
    f = 0 := by
  let k := -((d.n : ℤ) * m)
  have hn : (0 : ℤ) < d.n := by exact_mod_cast d.hn
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hk : k < 0 := neg_neg_of_pos (mul_pos hn hm')
  have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
  have hol : Differentiable ℂ f := fun z ↦
    (normalD_eq_zero_iff d.hτ (hf z)).mp (congrFun hD z)
  have h₁ (z : ℂ) : f (z + 1) = cexp (2 * Real.pi * I * (0 : ℝ)) * f z := by
    simpa only [Data.shift, Int.cast_one, Int.cast_zero, zero_mul, add_zero,
      thetaFactor_one_zero] using hdeck.apply_shift (1, 0) z
  have h₂ (z : ℂ) : f (z + d.τ) =
      cexp (2 * Real.pi * I * (0 : ℝ) - Real.pi * I * k * d.τ - 2 * Real.pi * I * k * z) * f z := by
    simpa only [Data.shift, Int.cast_one, Int.cast_zero, one_mul, add_zero,
      thetaFactor_zero_one] using hdeck.apply_shift (0, 1) z
  obtain ⟨C, hC⟩ := exists_thetaMetric_mul_norm_sq_le (ne_of_gt d.hτ) hf.continuous h₁ h₂
  have hnorm (z : ℂ) : ‖f z‖ ^ 2 ≤ C := by
    have hmetric : 1 ≤ thetaMetric k d.τ z := by
      rw [thetaMetric_def, Real.one_le_exp_iff]
      exact div_nonneg
        (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.pi_pos]) hk'.le)
          (sq_nonneg _)) d.hτ.le
    exact (le_mul_of_one_le_left (sq_nonneg _) hmetric).trans (hC z)
  have hbounded : Bornology.IsBounded (Set.range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C + 1, ?_⟩
    rintro a ⟨z, rfl⟩
    nlinarith [hnorm z, sq_nonneg (‖f z‖ - 1)]
  have hc : ∀ z, f z = f 0 := fun z ↦ hol.apply_eq_apply_of_bounded hbounded z 0
  have hfac : thetaFactor k d.τ 0 0 0 1 0 ≠ 1 := by
    intro he
    have hn := congrArg norm he
    rw [norm_thetaFactor, norm_one] at hn
    simp only [Int.cast_one, one_mul, mul_one, zero_im, mul_zero, add_zero,
      Real.exp_eq_one_iff] at hn
    exact (ne_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hk') d.hτ)) hn
  have hτ' := hdeck.apply_shift (0, 1) 0
  rw [hc] at hτ'
  have hz : f 0 = 0 := by
    apply (mul_eq_zero.mp (show (thetaFactor k d.τ 0 0 0 1 0 - 1) * f 0 = 0 by
      linear_combination -hτ')).resolve_left (sub_ne_zero.mpr hfac)
  funext z
  exact (hc z).trans hz

theorem contDiff_thetaMetric_ofReal (k : ℤ) (τ : ℂ) :
    ContDiff ℝ ∞ (fun w : ℂ ↦ (thetaMetric k τ w : ℂ)) := by
  have h : ContDiff ℝ ∞ (thetaMetric k τ) := by
    rw [funext fun w ↦ thetaMetric_def (k := k) (τ := τ) w]
    change ContDiff ℝ ∞ (fun w : ℂ ↦ Real.exp (-2 * Real.pi * k * (imCLM w) ^ 2 / τ.im))
    fun_prop
  exact ofRealCLM.contDiff.comp h

theorem conjDeriv_thetaMetric (k : ℤ) (τ z : ℂ) :
    conjWirtingerDeriv (fun w ↦ (thetaMetric k τ w : ℂ)) z 1 =
      (thetaMetric k τ z : ℂ) * conj (thetaConnectionForm k τ z) := by
  let L : ℂ → ℂ := fun w ↦ Real.log (thetaMetric k τ w)
  have he : (fun w ↦ (thetaMetric k τ w : ℂ)) = Complex.exp ∘ L := by
    funext w
    simp only [Function.comp_apply, L, ← Complex.ofReal_exp, Real.exp_log (thetaMetric_pos w)]
  have hs : DifferentiableAt ℝ L z := by
    simp only [L, thetaMetric_def, Real.log_exp]
    fun_prop
  have hc : (fun w ↦ conj (L w)) = L := by
    funext w
    simp [L]
  have hL : conjWirtingerDeriv L z 1 = conj (thetaConnectionForm k τ z) := by
    have h := conjWirtingerDeriv_conj_comp_apply L z 1
    rw [hc] at h
    change _ = conj (wirtingerDeriv (fun w ↦ (Real.log (thetaMetric k τ w) : ℂ)) z 1) at h
    rw [wirtingerDeriv_apply_one_log_thetaMetric] at h
    exact h
  rw [he, conjWirtingerDeriv_comp differentiableAt_exp hs, ContinuousLinearMap.comp_apply, hL,
    (Complex.hasDerivAt_exp _).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]
  exact congrArg (fun w : ℂ ↦ w * conj (thetaConnectionForm k τ z)) (congrFun he z).symm

open MeasureTheory Set in
private theorem nonneg_eq_zero_of_periodic_conjDeriv {d : Data} {g : ℂ → ℂ} {ρ : ℂ → ℝ}
    (hg : ContDiff ℝ 1 g) (hρ : Continuous ρ) (hρ₀ : ∀ z, 0 ≤ ρ z)
    (h₁ : ∀ z, g (z + 1) = g z) (h₂ : ∀ z, g (z + d.τ) = g z)
    {c : ℂ} (hc : c ≠ 0)
    (hd : ∀ z, conjWirtingerDeriv g z 1 = c * ρ z) : ρ = 0 := by
  funext z
  let a := z - (1 / 2 + (1 / 2) * d.τ)
  let u := fun w : ℂ ↦ g (w + a)
  have hu : ContDiff ℝ 1 u := hg.comp (contDiff_id.add contDiff_const)
  have hu₁ (w : ℂ) : u (w + 1) = 1 * u w := by
    simpa [u, add_right_comm w (1 : ℂ) a] using h₁ (w + a)
  have hu₂ (w : ℂ) : u (w + d.τ) = 1 * u w := by
    simpa [u, add_right_comm w d.τ a] using h₂ (w + a)
  have hω : (conj (1 : ℂ) * d.τ).im ≠ 0 := by simpa using d.hτ.ne'
  have hi := setIntegral_conjWirtingerDeriv_mul_conj_eq_neg_setIntegral_mul_conj_wirtingerDeriv
    (φ := fun _ ↦ 1) hu contDiff_const hω (by simp) (by simp) hu₁ hu₂ (by simp) (by simp)
  have hdu (w : ℂ) : conjWirtingerDeriv u w 1 = c * ρ (w + a) := by
    change conjWirtingerDeriv (fun w : ℂ ↦ g (w + a)) w 1 = _
    rw [conjWirtingerDeriv_comp_add_right]
    exact hd _
  let Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let v : ℝ × ℝ → ℝ := fun w ↦ ρ (w.1 + (w.2 : ℂ) * d.τ + a)
  have hi' : (∫ w in Q, c * (v w : ℂ)) = 0 := by
    have hconst (w : ℂ) : wirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) w 1 = 0 := by
      simp
    simpa [Q, v, hconst, hdu] using hi
  rw [integral_const_mul, integral_complex_ofReal, mul_eq_zero, or_iff_right hc,
    ofReal_eq_zero] at hi'
  have hv : Continuous v := hρ.comp (by fun_prop)
  have hint : IntegrableOn v Q :=
    hv.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hzero := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict Q)
    (f := v) (fun w ↦ hρ₀ _) hint).mp hi'
  have hfor := (Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset
      (show Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ Q from Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      hzero)
    (isOpen_Ioo.prod isOpen_Ioo) hv.continuousOn continuousOn_const)
  have hp := hfor (x := (1/2, 1/2))
    (show (1/2, 1/2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 by
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
  have hz : ((1/2 : ℝ) : ℂ) + ((1/2 : ℝ) : ℂ) * d.τ + a = z := by
    push_cast
    dsimp [a]
    ring
  change ρ z = 0
  simpa only [v, hz, Pi.zero_apply] using hp

/-- A harmonic coefficient in the image of D has zero norm, and its primitive vanishes. -/
theorem harmonic_exact_zero {d : Data} {m : ℕ} (hm : 0 < m) {p B : ℂ → ℂ}
    (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B)
    (hpdeck : CoefficientLaw d m p) (hBdeck : CoefficientLaw d m B)
    (hD : ∀ z, normalD d.τ p z = -(m : ℂ) * B z)
    (hnabla : ∀ z, normalNabla d m B z = 0) : p = 0 ∧ B = 0 := by
  let k := -((d.n : ℤ) * m)
  let H := thetaMetric k d.τ
  let g : ℂ → ℂ := fun z ↦ H z * (p z * conj (B z))
  let ρ : ℂ → ℝ := fun z ↦ H z * ‖B z‖ ^ 2
  have hg : ContDiff ℝ 1 g := by
    have hh := (contDiff_thetaMetric_ofReal k d.τ).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact hh.mul (hp.mul (Complex.conjCLE.contDiff.comp hB))
  have hρ : Continuous ρ := continuous_thetaMetric.mul (hB.continuous.norm.pow 2)
  have hρ₀ (z : ℂ) : 0 ≤ ρ z := mul_nonneg (thetaMetric_pos z).le (sq_nonneg _)
  have hper (l : ℤ × ℤ) (z : ℂ) : g (d.shift l z) = g z :=
    thetaMetric_add_mul_mul_conj (ne_of_gt d.hτ) (hpdeck.apply_shift l z) (hBdeck.apply_shift l z)
  have hderiv (z : ℂ) :
      conjWirtingerDeriv g z 1 = ((m : ℂ) / (d.τ - conj d.τ)) * ρ z := by
    have hpz := hp.differentiable (by simp) z
    have hBz := hB.differentiable (by simp) z
    have hHz := (contDiff_thetaMetric_ofReal k d.τ).differentiable (by simp) z
    have hn := hnabla z
    change wirtingerDeriv B z 1 + thetaConnectionForm k d.τ z * B z = 0 at hn
    have hBn := congrArg conj (eq_neg_of_add_eq_zero_left hn)
    rw [map_neg, map_mul] at hBn
    have hP := hD z
    unfold normalD at hP
    have hP' : conjWirtingerDeriv p z 1 = ((m : ℂ) / (d.τ - conj d.τ)) * B z := by
      field_simp [sub_ne_zero.mpr (period_ne_conj d.hτ)]
      linear_combination -hP
    have hb' : DifferentiableAt ℝ (fun w ↦ conj (B w)) z :=
      Complex.conjCLE.differentiableAt.comp z hBz
    have hg' := conjWirtingerDeriv_fun_mul hHz (hpz.mul hb')
    change conjWirtingerDeriv g z = _ at hg'
    have hprod := conjWirtingerDeriv_fun_mul hpz hb'
    change conjWirtingerDeriv (p * fun w ↦ conj (B w)) z = _ at hprod
    rw [hg', hprod]
    simp only [add_apply, smul_apply, smul_eq_mul, conjDeriv_thetaMetric, Pi.mul_apply,
      conjWirtingerDeriv_conj_comp_apply, hBn, hP', ρ, H, ofReal_mul, ofReal_pow,
      ← Complex.mul_conj']
    ring
  have hz := nonneg_eq_zero_of_periodic_conjDeriv hg hρ hρ₀
    (fun z ↦ by simpa [Data.shift] using hper (1, 0) z)
    (fun z ↦ by simpa [Data.shift] using hper (0, 1) z)
    (div_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (sub_ne_zero.mpr (period_ne_conj d.hτ))) hderiv
  have hBzero : B = 0 := by
    funext z
    have he := congrFun hz z
    change H z * ‖B z‖ ^ 2 = 0 at he
    simpa using (mul_eq_zero.mp he).resolve_left (thetaMetric_pos z).ne'
  exact ⟨normalD_global_zero hm (hp.differentiable (by simp)) hpdeck
    (funext fun z ↦ by simpa [hBzero] using hD z), hBzero⟩

end EllipticNeighborhoods
