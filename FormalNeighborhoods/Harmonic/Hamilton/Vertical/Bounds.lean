module

public import FormalNeighborhoods.Harmonic.Analysis.Mode.Bounds
public import FormalNeighborhoods.Harmonic.Hamilton.Bounds
public import FormalNeighborhoods.Harmonic.Hamilton.Gaussian.Rectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform bounds for vertical Gaussian transport away from the centers. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology Interval

theorem logVerticalParameter_im (d : Data) (t : ℝ) :
    (logVerticalParameter d t).im = -Real.exp t := by
  simp only [logVerticalParameter, verticalParameter, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_sub]

theorem tendsto_completion_logVertical {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (m : ℕ) (j : Fin (d.n * m)) :
    Tendsto (fun t ↦ H (logVerticalParameter d t) m j) atTop (𝓝 (h m j)) := by
  apply (hH.initial m j).comp
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, logVerticalParameter_im] using
    (tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop)

theorem eventually_completion_bound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (m : ℕ) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ j : Fin (d.n * m), ‖H (logVerticalParameter d t) m j‖ ≤ C := by
  let C := ∑ j : Fin (d.n * m), (‖h m j‖ + 1)
  refine ⟨C, Finset.sum_nonneg (fun _ _ ↦ by positivity), eventually_all.mpr fun j ↦ ?_⟩
  have hj := (tendsto_completion_logVertical hH m j).norm.eventually
    (Iic_mem_nhds (lt_add_one ‖h m j‖))
  have hs : ‖h m j‖ + 1 ≤ C :=
    Finset.single_le_sum (fun j _ ↦ show 0 ≤ ‖h m j‖ + 1 by positivity) (Finset.mem_univ _)
  exact hj.mono fun _ hw ↦ (mem_Iic.mp hw).trans hs

theorem log_norm_exponentialBase_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    |Real.log ‖exponentialBase z‖| ≤ ‖kappa‖ * R := by
  rw [exponentialBase, Complex.norm_exp, Real.log_exp]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; gcongr)

private theorem norm_modeFlux_le {d : Data} {m : ℕ} (hm : 0 < m) (p : ℤ)
    (s : ℝ) (x : ℂ) {β : ℝ} (hβ : 1 ≤ β) :
    ‖modeFlux d m p s (verticalParameter d.τ β) x‖ ≤
      (|s| + ((d.n : ℝ) * m)⁻¹) * ((1 + |(p : ℝ)|) *
        ‖mode d m p s (verticalParameter d.τ β) x‖) := by
  have hp : ‖(p : ℂ)‖ = |(p : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hD : 0 < (d.n : ℝ) * m := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have hden : 1 ≤ ‖2 * (d.τ - verticalParameter d.τ β)‖ := by
    rw [sub_verticalParameter, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [d.hτ] : 0 ≤ d.τ.im + β)]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    linarith [d.hτ]
  unfold modeFlux
  rw [norm_div, norm_mul, norm_neg]
  refine (div_le_self (by positivity) hden).trans ?_
  rw [← mul_assoc]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, hp, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, div_eq_mul_inv]
  nlinarith [abs_nonneg s, abs_nonneg (p : ℝ), inv_nonneg.mpr hD.le,
    mul_nonneg (abs_nonneg s) (abs_nonneg (p : ℝ))]

private theorem norm_masked_tsum_le {M : ℤ → ℝ} (hM : Summable M) (h0 : ∀ p, 0 ≤ M p)
    {F : ℤ → ℂ} (P : ℤ → Prop) [DecidablePred P] (hF : ∀ p, P p → ‖F p‖ ≤ M p) :
    ‖∑' p, if P p then F p else 0‖ ≤ ∑' p, M p := by
  have hterm (p : ℤ) : ‖if P p then F p else 0‖ ≤ M p := by
    split_ifs with hp
    · exact hF p hp
    · simpa only [norm_zero] using h0 p
  have hs := hM.of_nonneg_of_le (fun p ↦ norm_nonneg (if P p then F p else 0)) hterm
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hM)

private theorem eventually_scaled_exp_le_one {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, (Real.exp t) ^ k * Real.exp (-c * (Real.exp t - 1)) ≤ 1 := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k c hc).comp Real.tendsto_exp_atTop
  have h := (hl.const_mul (Real.exp c)).eventually (Iic_mem_nhds (show Real.exp c * 0 < 1 by simp))
  filter_upwards [h] with t ht
  change Real.exp c * (Real.exp t ^ (k : ℝ) * Real.exp (-c * Real.exp t)) ≤ 1 at ht
  rw [Real.rpow_natCast] at ht
  simpa only [show -c * (Real.exp t - 1) = c + -c * Real.exp t by ring, Real.exp_add, mul_left_comm] using ht

/-- At a center parameter that avoids all centers of height m, the two unprimed fields
decay faster than any power of the depth, uniformly on closed base discs. -/
theorem eventually_unprimed_vertical_bound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s R : ℝ) (m k : ℕ)
    (hs : ∀ p : ℤ, s ≠ -(p : ℝ) / (d.n * m)) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      (Real.exp t) ^ k * ‖coeff m (fieldA d (H (logVerticalParameter d t)) s
        (logVerticalParameter d t) (exponentialBase z))‖ ≤ C ∧
      (Real.exp t) ^ k * ‖coeff m (fieldU d (H (logVerticalParameter d t)) s
        (logVerticalParameter d t) (exponentialBase z))‖ ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, le_rfl, Eventually.of_forall (fun t z hz ↦ by simp [coeff_fieldA, coeff_fieldU])⟩
  obtain ⟨δ,hδ,hgap⟩ := exists_center_gap (D := (d.n : ℝ) * m) (K := {s}) isCompact_singleton
    (P := univ) (fun r hr p _ ↦ (mem_singleton_iff.mp hr).symm ▸ hs p)
  obtain ⟨c,hc,M,hM,hM0,hbound⟩ := exists_offCenter_majorant (d := d) hm hδ |s| (‖kappa‖ * R) 1
  obtain ⟨C₀,hC₀,hWall⟩ := eventually_completion_bound hH m
  let L : ℝ := |s| + ((d.n : ℝ) * m)⁻¹
  let N := ∑' p : ℤ, M p
  let C := ‖kappa⁻¹‖ * ((d.n * m : ℕ) * C₀ * ((1 + L) * N))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := tsum_nonneg hM0
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hWall, eventually_ge_atTop (0 : ℝ), eventually_scaled_exp_le_one hc k] with t ht ht0 htG
  intro z hz
  let x := exponentialBase z
  let u := logVerticalParameter d t
  let g := Real.exp (-c * (Real.exp t - 1))
  have ht1 : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht0
  have hmode (p : ℤ) :
      (1 + |(p : ℝ)|) * ‖mode d m p s u x‖ ≤ g * M p := by
    simpa only [pow_one, u, x, g, logVerticalParameter] using hbound p le_rfl (exponentialBase_ne_zero z) (log_norm_exponentialBase_le hz)
      ht1 (hgap s (mem_singleton s) p (mem_univ p))
  have hms (j : Fin (d.n * m)) : ‖modeSum d m j s u x‖ ≤ g * N := by
    rw [← tsum_mul_left]
    exact norm_masked_tsum_le (hM.mul_left g) (fun p ↦ mul_nonneg (Real.exp_nonneg _) (hM0 p)) _
      (fun p _ ↦ (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (p : ℝ)] : 1 ≤ 1 + |(p : ℝ)|)).trans (hmode p))
  have hfs (j : Fin (d.n * m)) : ‖modeFluxSum d m j s u x‖ ≤ L * (g * N) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact norm_masked_tsum_le ((hM.mul_left g).mul_left L)
      (fun p ↦ mul_nonneg hL (mul_nonneg (Real.exp_nonneg _) (hM0 p))) _
      (fun p _ ↦ (norm_modeFlux_le hm p s x ht1).trans (mul_le_mul_of_nonneg_left (hmode p) hL))
  have assembleJets (F : Fin (d.n * m) → ℂ) (hF : ∀ j, ‖F j‖ ≤ (1+L) * (g*N)) :
      (Real.exp t)^k * ‖-kappa⁻¹ * ∑ j, H u m j * F j‖ ≤ C := by
    have hterm (j : Fin (d.n * m)) : ‖H u m j * F j‖ ≤ C₀ * ((1+L) * (g*N)) := by
      rw [norm_mul]
      exact mul_le_mul (ht j) (hF j) (norm_nonneg _) hC₀
    simp only [norm_mul, norm_neg]
    calc
      _ ≤ (Real.exp t)^k * (‖kappa⁻¹‖ * ∑ j, C₀ * ((1+L) * (g*N))) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ ↦ hterm j))
      _ = ((Real.exp t)^k * g) * C := by
        simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ C := by simpa only [one_mul] using mul_le_mul_of_nonneg_right htG (by dsimp [C]; positivity)
  rw [coeff_fieldA, coeff_fieldU]
  refine ⟨assembleJets _ (fun j ↦ (hms j).trans ?_), assembleJets _ (fun j ↦ (hfs j).trans ?_)⟩
  · apply le_mul_of_one_le_left (mul_nonneg (Real.exp_nonneg _) hN)
    linarith
  · gcongr
    linarith

/-- Coefficient families that are eventually uniformly bounded on the given set. -/
def eventuallyBoundedCoefficients {E : Type*} (K : Set E) : Subalgebra ℂ (ℝ × E → ℂ) where
  carrier := {f | ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z ∈ K, ‖f (t,z)‖ ≤ C}
  zero_mem' := ⟨0, le_rfl, Eventually.of_forall (fun _ _ _ ↦ by simp)⟩
  one_mem' := ⟨1, zero_le_one, Eventually.of_forall (fun _ _ _ ↦ by simp)⟩
  add_mem' := by
    rintro f g ⟨C,hC,hf⟩ ⟨D,hD,hg⟩
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    filter_upwards [hf,hg] with t hft hgt
    exact fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hft z hz) (hgt z hz))
  mul_mem' := by
    rintro f g ⟨C,hC,hf⟩ ⟨D,hD,hg⟩
    refine ⟨C * D, mul_nonneg hC hD, ?_⟩
    filter_upwards [hf,hg] with t hft hgt
    intro z hz
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hft z hz) (hgt z hz) (norm_nonneg _) hC
  algebraMap_mem' := fun c ↦ ⟨‖c‖, norm_nonneg _, Eventually.of_forall (fun _ _ _ ↦ by simp)⟩

private theorem eventually_inv_period_le_one (d : Data) :
    ∀ᶠ t in atTop, ‖(d.τ - logVerticalParameter d t)⁻¹‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have ht1 : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
  rw [logVerticalParameter, sub_verticalParameter, norm_inv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg d.hτ.le (Real.exp_nonneg t))]
  exact inv_le_one_of_one_le₀ (by linarith [d.hτ])

private theorem norm_exp_squared_cast (t : ℝ) :
    ‖((Real.exp t : ℂ) ^ 2)‖ = Real.exp t ^ 2 := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg t)]

/-- After strict substitution and passage to logarithmic depth, the vertical Hamiltonian
still has an integrable exponential bound. -/
theorem eventually_gaussianVertical_bound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {s : ℝ} (hs : Irrational s) (R : ℝ) (m : ℕ) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖coeff m (gaussianVertical d H (s,t)) z‖ ≤ C * Real.exp (-t) := by
  let S := eventuallyBoundedCoefficients {z : ℂ | ‖z‖ ≤ R}
  let u := logVerticalParameter d
  let x := exponentialBase
  let L := fun q : ℝ × ℂ ↦ transverseLog d (H (u q.1)) s (u q.1) (x q.2)
  let F := fun q : ℝ × ℂ ↦ C ((Real.exp q.1 : ℂ) ^ 2) * fieldU d (H (u q.1)) s (u q.1) (x q.2)
  have hno (j : ℕ) (p : ℤ) : s ≠ -(p : ℝ) / (d.n * j) := by
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_natCast] using hs.ne_rational (-p) ((d.n : ℤ) * j)
  have hL (j : ℕ) : (fun q ↦ coeff j (L q)) ∈ S := by
    obtain ⟨C,hC,h⟩ := eventually_unprimed_vertical_bound hH s R j 0 (hno j)
    change ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖coeff j (L (t,z))‖ ≤ C
    refine ⟨C,hC,?_⟩
    filter_upwards [h, eventually_inv_period_le_one d] with t ht hi
    intro z hz
    simp only [L, transverseLog, coeff_C_mul, norm_mul]
    exact (mul_le_mul hi (by simpa only [pow_zero, one_mul] using (ht z hz).1)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hF (j : ℕ) : (fun q ↦ coeff j (F q)) ∈ S := by
    obtain ⟨C,hC,h⟩ := eventually_unprimed_vertical_bound hH s R j 2 (hno j)
    change ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R → ‖coeff j (F (t,z))‖ ≤ C
    exact ⟨C,hC,h.mono fun t ht z hz ↦ by
      simpa only [F, coeff_C_mul, norm_mul, norm_exp_squared_cast] using (ht z hz).2⟩
  have h0 (q : ℝ × ℂ) : constantCoeff (L q) = 0 := constantCoeff_transverseLog ..
  let φ := fun q : ℝ × ℂ ↦ exponentialCoordinate (L q) (h0 q)
  have hφ (j : ℕ) : (fun q ↦ coeff j (φ q).toPowerSeries) ∈ S :=
    exponentialCoordinate_coeff_mem S L hL h0 j
  have hstrict (q : ℝ × ℂ) : coeff 1 (φ q).toPowerSeries = 1 :=
    (coeff_succ_X_mul 0 _).trans ((coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_seriesExp (h0 q)))
  have hb := inverseSubstitution_coeff_mem S φ hφ hstrict F hF m
  have hscale (t : ℝ) (z : ℂ) :
      coeff m ((φ (t,z)).substAlgEquiv.symm (F (t,z))) =
        (Real.exp t : ℂ)^2 * coeff m (primedFieldU d (H (u t)) s (u t) (x z)) := by
    unfold F primedFieldU fieldCoordinate φ
    have hmap (a : ℂ) : algebraMap ℂ ℂ⟦X⟧ a = C a := by
      rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [map_mul, ← hmap, AlgEquiv.commutes, hmap, coeff_C_mul]
  change ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ z : ℂ, ‖z‖ ≤ R →
    ‖coeff m ((φ (t,z)).substAlgEquiv.symm (F (t,z)))‖ ≤ C at hb
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨‖kappa‖ * C, by positivity, hb.mono (fun t ht z hz ↦ ?_)⟩
  have hm := ht z hz
  rw [hscale, norm_mul, norm_exp_squared_cast] at hm
  have hpos := Real.exp_pos t
  rw [gaussianVertical, coeff_C_mul, Pi.mul_apply, coeff_rectangleU, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le, Real.exp_neg]
  calc
    _ = ‖kappa‖ * ((Real.exp t)^2 *
        ‖coeff m (primedFieldU d (H (u t)) s (u t) (x z))‖) * (Real.exp t)⁻¹ := by
      field_simp [hpos.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) (inv_nonneg.mpr hpos.le)

/-- Every sufficiently deep vertical segment has arbitrarily small Hamiltonian mass at
each height, uniformly on closed base discs. -/
theorem vertical_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    {s : ℝ} (hs : Irrational s) (R : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t₂ t₁ : ℝ, T ≤ t₁ → t₁ ≤ t₂ →
      MassBound t₂ t₁ R ε (fun t ↦ coeff m (gaussianVertical d H (s,t))) := by
  obtain ⟨C,hC,hb⟩ := eventually_gaussianVertical_bound hH hs R m
  have he : ∀ᶠ t in atTop, C * Real.exp (-t) ≤ ε := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
    exact hh.eventually (Iic_mem_nhds (by simpa only [mul_zero] using hε))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hb.and he)
  refine ⟨T, fun t₂ t₁ h₁ h₂ ↦ ⟨fun t ↦ C * Real.exp (-t),
    continuous_const.mul (Real.continuous_exp.comp continuous_neg), ?_, ?_⟩⟩
  · intro t ht z hz
    rw [uIcc_of_ge h₂] at ht
    exact (hT t (h₁.trans ht.1)).1 z hz
  · rw [min_eq_right h₂, max_eq_left h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg Real.exp, integral_exp]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_nonneg _)) hC).trans (hT t₁ h₁).2

end FormalNeighborhoods
