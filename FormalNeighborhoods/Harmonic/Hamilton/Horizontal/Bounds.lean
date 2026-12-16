module

public import FormalNeighborhoods.Harmonic.Hamilton.Vertical.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The contribution of a single center to the horizontal Gaussian field. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Interval Topology

/-- The factor of an integer mode that is independent of the depth and center parameters. -/
def modeAmplitude (d : Data) (m : ℕ) (p : ℤ) (z : ℂ) : ℂ :=
  let D : ℝ := d.n * m
  Complex.exp (-kappa * d.τ * (p : ℂ) ^ 2 / (2 * D) - (p : ℂ) * (kappa * z))

theorem mode_logVertical_eq (d : Data) (m : ℕ) (p : ℤ) (t s : ℝ) (z : ℂ) :
    mode d m p s (logVerticalParameter d t) (exponentialBase z) =
      modeAmplitude d m p z *
        (gaussianDensity ((d.n * m : ℝ) * (d.τ.im + Real.exp t)) (s + (p : ℝ) / (d.n * m)) : ℂ) := by
  unfold mode modeAmplitude logVerticalParameter exponentialBase
  dsimp only
  rw [rho_vertical (by positivity) (by linarith [d.hτ, Real.exp_pos t]), ← Complex.exp_intCast_mul,
    ← Complex.exp_add, Int.cast_neg, sub_eq_add_neg]
  simp only [neg_mul]

/-- The chosen integer mode, with the limiting wall coefficient, or zero when no center is
chosen for this height. -/
def singleCenterProfile (d : Data) (h : Walls d) (m : ℕ) (o : Option ℤ) (t s : ℝ) (z : ℂ) : ℂ :=
  match o with
  | none => 0
  | some p => h.entry m p * mode d m p s (logVerticalParameter d t) (exponentialBase z)

theorem entire_modeAmplitude (d : Data) (m : ℕ) (p : ℤ) (z : ℂ) :
    AnalyticAt ℂ (modeAmplitude d m p) z := by
  unfold modeAmplitude
  fun_prop

theorem exists_modeAmplitude_bound (d : Data) (m : ℕ) (p : ℤ) (R : ℝ) :
    ∃ B ≥ 0, ∀ z : ℂ, ‖z‖ ≤ R → ‖modeAmplitude d m p z‖ ≤ B := by
  have hc : Continuous (fun z ↦ ‖modeAmplitude d m p z‖) :=
    (continuous_iff_continuousAt.mpr fun z ↦ (entire_modeAmplitude d m p z).continuousAt).norm
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun z hz ↦
    (hB ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩).trans (le_max_left _ _)⟩

private theorem residue_exists {D : ℕ} (hD : 0 < D) (p : ℤ) :
    ∃ j : Fin D, p % (D : ℤ) = j.val := by
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hlt : p % (D : ℤ) < D := Int.emod_lt_of_pos _ hD'
  have he := Int.toNat_of_nonneg (Int.emod_nonneg p hD'.ne')
  exact ⟨⟨(p % (D : ℤ)).toNat, by exact_mod_cast (show ((p % (D : ℤ)).toNat : ℤ) < D by rwa [he])⟩, he.symm⟩

private theorem entry_eq_of_mod {d : Data} (h : Walls d) {m : ℕ} {p : ℤ}
    (j : Fin (d.n * m)) (hj : p % (↑(d.n * m) : ℤ) = j.val) : h.entry m p = h m j := by
  unfold Walls.entry
  rw [hj, Int.toNat_natCast, dite_eq_left j.isLt]

theorem tendsto_completion_entry {d : Data} {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    {m : ℕ} (hm : 0 < m) (p : ℤ) :
    Tendsto (fun t ↦ (H (logVerticalParameter d t)).entry m p) atTop (𝓝 (h.entry m p)) := by
  obtain ⟨j,hj⟩ := residue_exists (Nat.mul_pos d.hn hm) p
  simp only [entry_eq_of_mod _ j hj]
  exact tendsto_completion_logVertical hH m j

theorem eventually_completion_entry_bound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (m : ℕ) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ p : ℤ, ‖(H (logVerticalParameter d t)).entry m p‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := eventually_completion_bound hH m
  refine ⟨C,hC,h.mono (fun t ht p ↦ ?_)⟩
  unfold Walls.entry
  split_ifs
  · exact ht _
  · simpa only [norm_zero] using hC

/-- The horizontal field before strict substitution, expressed as a sum over integer modes. -/
def unprimedHorizontalCoeff (d : Data) (ξ : Walls d) (m : ℕ) (t s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ, ξ.entry m p * mode d m p s (logVerticalParameter d t) (exponentialBase z)

private theorem norm_entry_le {d : Data} (ξ : Walls d) (m : ℕ) (p : ℤ) :
    ‖ξ.entry m p‖ ≤ ∑ j : Fin (d.n * m), ‖ξ m j‖ := by
  unfold Walls.entry
  split_ifs
  · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (ξ m j)) (Finset.mem_univ _)
  · simpa only [norm_zero] using Finset.sum_nonneg (fun j _ ↦ norm_nonneg (ξ m j))

private theorem summable_norm_horizontal_modes (d : Data) (ξ : Walls d) {m : ℕ} (hm : 0 < m)
    (t s : ℝ) (z : ℂ) :
    Summable (fun p ↦ ‖ξ.entry m p * mode d m p s (logVerticalParameter d t) (exponentialBase z)‖) := by
  have h := (summable_modes (d := d) hm s (logVerticalParameter_im_neg d t) (exponentialBase_ne_zero z) 0)
  simp only [pow_zero, one_mul] at h
  refine (h.mul_left (∑ j : Fin (d.n * m), ‖ξ m j‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_entry_le ξ m p) (norm_nonneg _)

theorem unprimedHorizontalCoeff_eq (d : Data) (ξ : Walls d) {m : ℕ} (hm : 0 < m)
    (t s : ℝ) (z : ℂ) :
    unprimedHorizontalCoeff d ξ m t s z =
      -kappa * coeff m (fieldA d ξ s (logVerticalParameter d t) (exponentialBase z)) := by
  rw [coeff_fieldA, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ kappa_ne_zero, one_mul]
  let F := fun p : ℤ ↦ mode d m p s (logVerticalParameter d t) (exponentialBase z)
  have hS : Summable (fun p ↦ ‖F p‖) := by
    simpa only [F, pow_zero, one_mul] using
      summable_modes (d := d) hm s (logVerticalParameter_im_neg d t) (exponentialBase_ne_zero z) 0
  simp only [modeSum, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f := fun (j : Fin (d.n * m)) (p : ℤ) ↦
      ξ m j * (if p % (↑(d.n * m) : ℤ) = j.val then F p else 0)) (fun j _ ↦ ?_)]
  · unfold unprimedHorizontalCoeff
    apply tsum_congr
    intro p
    obtain ⟨j,hj⟩ := residue_exists (Nat.mul_pos d.hn hm) p
    rw [entry_eq_of_mod ξ j hj, Finset.sum_eq_single j]
    · rw [ite_eq_left hj]
    · intro i _ hi
      have hne : ¬ p % (↑(d.n * m) : ℤ) = i.val := by
        intro he
        have hn : i.val = j.val := by exact_mod_cast he.symm.trans hj
        exact hi (Fin.ext hn)
      rw [ite_eq_right hne, mul_zero]
    · simp
  · apply Summable.mul_left
    apply Summable.of_norm
    apply hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    split_ifs
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (F p)

theorem gaussianDensity_massBound (a b R : ℝ) {W : ℝ} (hW : 0 < W) (c : ℝ) :
    MassBound a b R 1 (fun s _ ↦ (gaussianDensity W (s-c) : ℂ)) := by
  refine ⟨fun s ↦ gaussianDensity W (s-c), ?_, fun s _ z _ ↦ ?_, ?_⟩
  · unfold gaussianDensity
    fun_prop
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianDensity_nonneg _ _)]
  · rw [intervalIntegral.integral_of_le (min_le_max (a := a) (b := b)), ← rho_mass hW c]
    exact setIntegral_le_integral (integrable_gaussianDensity hW c)
      (Eventually.of_forall fun s ↦ gaussianDensity_nonneg W (s-c))

/-- The single-center profile has mass bounded independently of depth. -/
theorem singleCenterProfile_massBound (d : Data) (ξ : Walls d) {m : ℕ} (hm : 0 < m)
    (a b R : ℝ) (p : ℤ) :
    ∃ C ≥ 0, ∀ t : ℝ, MassBound a b R C (fun s z ↦ singleCenterProfile d ξ m (some p) t s z) := by
  obtain ⟨B,hB,hamp⟩ := exists_modeAmplitude_bound d m p R
  let C := ‖ξ.entry m p‖ * B
  refine ⟨C, by dsimp [C]; positivity, fun t ↦ ?_⟩
  let W := (d.n * m : ℝ) * (d.τ.im + Real.exp t)
  have hW : 0 < W := mul_pos
    (mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)) (add_pos d.hτ (Real.exp_pos _))
  obtain ⟨g,hg,hmajor,hint⟩ := gaussianDensity_massBound a b R hW (-(p : ℝ) / (d.n * m))
  refine ⟨fun s ↦ C * g s, continuous_const.mul hg, ?_, ?_⟩
  · intro s hs z hz
    simp only [singleCenterProfile, mode_logVertical_eq, norm_mul, ← mul_assoc]
    have hga := hmajor s hs z hz
    simp only [neg_div, sub_neg_eq_add] at hga
    refine mul_le_mul ?_ hga (norm_nonneg _) (by dsimp [C]; positivity)
    exact mul_le_mul_of_nonneg_left (hamp z hz) (norm_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hint (show 0 ≤ C by dsimp [C]; positivity)

/-- The contribution of the integer modes other than the chosen center. -/
def outsideHorizontalCoeff (d : Data) (ξ : Walls d) (m : ℕ) (o : Option ℤ) (t s : ℝ) (z : ℂ) : ℂ :=
  ∑' p : ℤ, if o = some p then 0 else
    ξ.entry m p * mode d m p s (logVerticalParameter d t) (exponentialBase z)

theorem unprimedHorizontalCoeff_split (d : Data) (ξ : Walls d) {m : ℕ} (hm : 0 < m)
    (o : Option ℤ) (t s : ℝ) (z : ℂ) :
    unprimedHorizontalCoeff d ξ m t s z =
      outsideHorizontalCoeff d ξ m o t s z + singleCenterProfile d ξ m o t s z := by
  let F := fun p : ℤ ↦ ξ.entry m p * mode d m p s (logVerticalParameter d t) (exponentialBase z)
  have hF := summable_norm_horizontal_modes d ξ hm t s z
  let G := fun p : ℤ ↦ if o = some p then 0 else F p
  let J := fun p : ℤ ↦ if o = some p then F p else 0
  have hG : Summable G := by
    apply Summable.of_norm
    apply hF.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    simp only [G, F]
    split_ifs
    · exact (norm_zero (E := ℂ)).le.trans (norm_nonneg _)
    · exact le_rfl
  have hJ : Summable J := by
    apply Summable.of_norm
    apply hF.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro p
    simp only [J,F]
    split_ifs
    · exact le_rfl
    · exact (norm_zero (E := ℂ)).le.trans (norm_nonneg _)
  have hj : ∑' p, J p = singleCenterProfile d ξ m o t s z := by
    cases o with
    | none => simp [J, singleCenterProfile]
    | some p =>
      simp only [J, Option.some.injEq, singleCenterProfile]
      rw [show (fun q : ℤ ↦ if p = q then F q else 0) = (fun q ↦ if q = p then F q else 0) by
        funext q
        exact if_congr eq_comm rfl rfl]
      exact tsum_ite_eq _ _
  rw [← hj]
  change (∑' p, F p) = (∑' p, G p) + (∑' p, J p)
  rw [← hG.tsum_add hJ]
  apply tsum_congr
  intro p
  unfold G J
  split_ifs <;> simp

/-- The modes outside an interval of centers have exponentially small mass over the interval. -/
theorem eventually_outsideHorizontal_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (o : Option ℤ) (a b R : ℝ)
    (hcenter : ∀ p : ℤ, -(p : ℝ) / (d.n * m) ∈ uIcc a b → o = some p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MassBound a b R ε
      (fun s z ↦ outsideHorizontalCoeff d (H (logVerticalParameter d t)) m o t s z) := by
  obtain ⟨S,hS⟩ := (isCompact_uIcc (a := a) (b := b)).isBounded.exists_norm_le
  obtain ⟨δ,hδ,hgap⟩ := exists_center_gap (D := (d.n : ℝ) * m) (K := uIcc a b) isCompact_uIcc
    (P := {p | o ≠ some p}) (fun s hs p hp he ↦ hp (hcenter p (he ▸ hs)))
  obtain ⟨c,hc,M,hM,hM0,hG⟩ := exists_offCenter_majorant (d := d) hm hδ S (‖kappa‖ * R) 0
  obtain ⟨C,hC,hξ⟩ := eventually_completion_entry_bound hH m
  let N := C * ∑' p : ℤ, M p
  let length := max a b - min a b
  let g := fun t : ℝ ↦ Real.exp (-c * (Real.exp t - 1))
  have hg : Tendsto g atTop (𝓝 0) := by
    have he : Tendsto (fun t ↦ Real.exp t - 1) atTop atTop := by
      refine tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [tendsto_atTop.mp Real.tendsto_exp_atTop (b+1)] with t ht
      linarith
    have hh := he.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa only [g, Function.comp_def] using Real.tendsto_exp_atBot.comp hh
  have htend : ∀ᶠ t in atTop, length * (N * g t) ≤ ε :=
    ((hg.const_mul N).const_mul length).eventually (Iic_mem_nhds (by simpa only [mul_zero] using hε))
  filter_upwards [hξ,htend,eventually_ge_atTop (0 : ℝ)] with t ht htε ht0
  have ht1 : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht0
  refine ⟨fun _ ↦ N * g t,continuous_const,?_ ,?_⟩
  · intro s hs z hz
    unfold outsideHorizontalCoeff
    have he (p : ℤ) (hp : o ≠ some p) :
        ‖mode d m p s (logVerticalParameter d t) (exponentialBase z)‖ ≤ g t * M p := by
      simpa only [pow_zero, one_mul, g, logVerticalParameter] using hG p
        (by simpa only [Real.norm_eq_abs] using hS s hs) (exponentialBase_ne_zero z)
        (log_norm_exponentialBase_le hz) ht1 (hgap s hs p hp)
    rw [show N * g t = ∑' p, C * (g t * M p) by
      rw [tsum_mul_left, tsum_mul_left]
      unfold N
      ring]
    have hn (p : ℤ) : 0 ≤ C * (g t * M p) :=
      mul_nonneg hC (mul_nonneg (Real.exp_nonneg _) (hM0 p))
    have hterm (p : ℤ) : ‖if o = some p then 0 else
        (H (logVerticalParameter d t)).entry m p * mode d m p s (logVerticalParameter d t)
          (exponentialBase z)‖ ≤ C * (g t * M p) := by
      split_ifs with hp
      · simpa only [norm_zero] using hn p
      · rw [norm_mul]
        exact mul_le_mul (ht p) (he p hp) (norm_nonneg _) hC
    have hsum := (hM.mul_left (g t)).mul_left C
    have hsum' := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hterm hsum)
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    exact htε

/-- Replacing the completion coefficient by its limiting wall coefficient contributes
arbitrarily small mass to a single center. -/
theorem eventually_singleCenter_sub_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (o : Option ℤ) (a b R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MassBound a b R ε
      (fun s z ↦ singleCenterProfile d (H (logVerticalParameter d t)) m o t s z -
        singleCenterProfile d h m o t s z) := by
  cases o with
  | none =>
    exact Eventually.of_forall fun t ↦ ⟨fun _ ↦ 0,continuous_const,
      by simp [singleCenterProfile], by simpa using hε.le⟩
  | some p =>
    obtain ⟨B,hB,hamp⟩ := exists_modeAmplitude_bound d m p R
    let D := fun t ↦ ‖(H (logVerticalParameter d t)).entry m p - h.entry m p‖ * B
    have hD : Tendsto D atTop (𝓝 0) := by
      have hh := (tendsto_completion_entry hH hm p).sub_const (h.entry m p)
      simpa only [D, sub_self, norm_zero, zero_mul] using hh.norm.mul_const B
    filter_upwards [hD.eventually (Iic_mem_nhds hε)] with t htε
    let W := (d.n * m : ℝ) * (d.τ.im + Real.exp t)
    have hW : 0 < W := mul_pos
      (mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)) (add_pos d.hτ (Real.exp_pos _))
    apply MassBound.mono
      ((gaussianDensity_massBound a b R hW (-(p : ℝ) / (d.n * m))).scale (D := D t) (by dsimp [D]; positivity) ?_)
      (by simpa only [mul_one] using htε)
    intro s hs z hz
    simp only [singleCenterProfile, ← sub_mul, mode_logVertical_eq, norm_mul, ← mul_assoc, neg_div, sub_neg_eq_add, D]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hamp z hz) (norm_nonneg _)) (norm_nonneg _)

/-- The horizontal field before strict substitution approaches the selected profile
in mass at each height. -/
theorem eventually_unprimedHorizontal_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (o : Option ℤ) (a b R : ℝ)
    (hcenter : ∀ p : ℤ, -(p : ℝ) / (d.n * m) ∈ uIcc a b → o = some p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MassBound a b R ε
      (fun s z ↦ unprimedHorizontalCoeff d (H (logVerticalParameter d t)) m t s z -
        singleCenterProfile d h m o t s z) := by
  filter_upwards [eventually_outsideHorizontal_massBound hH hm o a b R hcenter (show 0 < ε/2 by positivity),
    eventually_singleCenter_sub_massBound hH hm o a b R (show 0 < ε/2 by positivity)] with t ht₁ ht₂
  rw [← add_halves ε]
  convert ht₁.add ht₂ using 1
  funext s z
  rw [unprimedHorizontalCoeff_split d _ hm, add_sub_assoc]

private theorem split_gaussianDensity {W₀ W : ℝ} (h₀ : 0 < W₀) (hW : 2 * W₀ ≤ W) (s : ℝ) :
    gaussianDensity W s ≤ (Real.sqrt (2 / W₀)) *
      (gaussianDensity W₀ s * gaussianDensity (W / 2) s) := by
  have hw : 0 < W := by linarith
  have hroot : Real.sqrt (2 / W₀) * (Real.sqrt W₀ * Real.sqrt (W/2)) = Real.sqrt W := by
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  unfold gaussianDensity
  calc
    _ ≤ Real.sqrt W * Real.exp ((-Real.pi * W₀ * s^2) + (-Real.pi * (W/2) * s^2)) := by
      gcongr
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg s))
        (show 0 ≤ W/2-W₀ by linarith)]
    _ = _ := by rw [Real.exp_add, ← hroot]; ring

/-- A horizontal coefficient admits a continuous majorant with bounded mass, whose
pointwise size is at most a constant times the square root of the depth. -/
theorem eventually_horizontal_envelope {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (a b R : ℝ) :
    ∃ C ≥ 0, ∃ E ≥ 0, ∀ᶠ t in atTop, ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ s ∈ uIcc a b, ∀ z : ℂ, ‖z‖ ≤ R →
        ‖unprimedHorizontalCoeff d (H (logVerticalParameter d t)) m t s z‖ ≤ g s) ∧
      (∫ s in min a b..max a b, g s) ≤ C ∧
      (∀ s, g s ≤ E * Real.sqrt (Real.exp t)) := by
  let D := (d.n * m : ℝ)
  let W₀ := D * (d.τ.im + 1)
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have h₀ : 0 < W₀ := mul_pos hD (by linarith [d.hτ])
  obtain ⟨S,hS⟩ := (isCompact_uIcc (a := a) (b := b)).isBounded.exists_norm_le
  obtain ⟨M,hM,hM0,hG⟩ := exists_mode_majorant (d := d) hm S (‖kappa‖ * R) 0
  obtain ⟨C₀,hC₀,hξ⟩ := eventually_completion_entry_bound hH m
  let K := fun p : ℤ ↦ C₀ * Real.sqrt (2/W₀) * M p
  have hK := hM.mul_left (C₀ * Real.sqrt (2/W₀))
  have hK0 (p : ℤ) : 0 ≤ K p := mul_nonneg (mul_nonneg hC₀ (Real.sqrt_nonneg _)) (hM0 p)
  let N := ∑' p, K p
  have hN : 0 ≤ N := tsum_nonneg hK0
  let E := N * Real.sqrt (W₀/2)
  refine ⟨N,hN,E,by dsimp [E]; positivity,?_⟩
  have hb : ∀ᶠ t in atTop, d.τ.im + 2 ≤ Real.exp t :=
    tendsto_atTop.mp Real.tendsto_exp_atTop _
  filter_upwards [hξ,hb] with t ht htβ
  let W := D * (d.τ.im + Real.exp t)
  have hwidth : 2 * W₀ ≤ W := by
    rw [show 2 * W₀ = D * (2 * (d.τ.im + 1)) by dsimp [W₀]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hD.le
  have hW : 0 < W/2 := by linarith
  have ht1 : 1 ≤ Real.exp t := by linarith [d.hτ]
  let F := fun (p : ℤ) (s : ℝ) ↦ K p * gaussianDensity (W/2) (s + (p : ℝ)/D)
  have hF0 (p : ℤ) (s : ℝ) : 0 ≤ F p s := mul_nonneg (hK0 p) (gaussianDensity_nonneg _ _)
  have hFsup (p : ℤ) (s : ℝ) : F p s ≤ Real.sqrt (W/2) * K p := by
    unfold F gaussianDensity
    rw [mul_left_comm, mul_comm (K p) (Real.exp _), ← mul_assoc]
    have hn : Real.exp (-Real.pi * (W/2) * (s + (p : ℝ)/D)^2) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hh := mul_nonneg (mul_nonneg Real.pi_pos.le hW.le) (sq_nonneg (s + (p : ℝ)/D))
      linarith only [hh]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (W/2))) (hK0 p)
  let g := fun s : ℝ ↦ ∑' p, F p s
  refine ⟨g, continuous_tsum (fun p ↦ ?_) (hK.mul_left (Real.sqrt (W/2)))
    (fun p s ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 p s)] using hFsup p s), ?_, ?_, ?_⟩
  · unfold F gaussianDensity
    fun_prop
  · intro s hs z hz
    unfold unprimedHorizontalCoeff
    have hmode (p : ℤ) :
        ‖mode d m p s (logVerticalParameter d t) (exponentialBase z)‖ ≤
          Real.sqrt (2/W₀) * (M p * gaussianDensity (W/2) (s + (p : ℝ)/D)) := by
      have hb₀ := hG p (by simpa only [Real.norm_eq_abs] using hS s hs)
        (exponentialBase_ne_zero z) (log_norm_exponentialBase_le hz)
      simp only [pow_zero, one_mul] at hb₀
      have hbase : logVerticalParameter d 0 = verticalParameter d.τ 1 := by rw [logVerticalParameter, Real.exp_zero]
      rw [← hbase] at hb₀
      rw [mode_logVertical_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gaussianDensity_nonneg _ _), Real.exp_zero] at hb₀
      rw [mode_logVertical_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (gaussianDensity_nonneg _ _)]
      calc
        _ ≤ ‖modeAmplitude d m p z‖ * (Real.sqrt (2/W₀) *
            (gaussianDensity W₀ (s + (p : ℝ)/D) * gaussianDensity (W/2) (s + (p : ℝ)/D))) :=
          mul_le_mul_of_nonneg_left (split_gaussianDensity h₀ hwidth _) (norm_nonneg _)
        _ = Real.sqrt (2/W₀) * ((‖modeAmplitude d m p z‖ * gaussianDensity W₀ (s + (p : ℝ)/D)) *
            gaussianDensity (W/2) (s + (p : ℝ)/D)) := by ring
        _ ≤ _ := by
          gcongr
          exact gaussianDensity_nonneg _ _
    have hterm (p : ℤ) :
        ‖(H (logVerticalParameter d t)).entry m p * mode d m p s
          (logVerticalParameter d t) (exponentialBase z)‖ ≤ F p s := by
      rw [norm_mul]
      calc
        _ ≤ C₀ * (Real.sqrt (2/W₀) * (M p * gaussianDensity (W/2) (s + (p : ℝ)/D))) :=
          mul_le_mul (ht p) (hmode p) (norm_nonneg _) hC₀
        _ = F p s := by dsimp [F,K]; ring
    have hsum := (hK.mul_left (Real.sqrt (W/2))).of_nonneg_of_le (fun p ↦ hF0 p s) (fun p ↦ hFsup p s)
    have hsum' := hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hterm hsum)
  · let μ := volume.restrict (Ioc (min a b) (max a b))
    have hInt (p : ℤ) : Integrable (F p) := by
      simpa only [F, neg_div, sub_neg_eq_add] using
        (integrable_gaussianDensity hW (-(p : ℝ)/D)).const_mul (K p)
    have hmass (p : ℤ) : ∫ s, F p s = K p := by
      rw [show F p = fun s ↦ K p * gaussianDensity (W/2) (s - (-(p : ℝ)/D)) by
        funext s; simp only [F, neg_div, sub_neg_eq_add], integral_const_mul, rho_mass hW, mul_one]
    have hmμ (p : ℤ) : ∫ s, F p s ∂μ ≤ K p :=
      (setIntegral_le_integral (hInt p) (Eventually.of_forall (hF0 p))).trans_eq (hmass p)
    have htμ : Summable (fun p ↦ ∫ s, F p s ∂μ) :=
      hK.of_nonneg_of_le (fun p ↦ integral_nonneg (hF0 p)) hmμ
    have htNorm : Summable (fun p ↦ ∫ s, ‖F p s‖ ∂μ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 _ _)] using htμ
    rw [intervalIntegral.integral_of_le min_le_max]
    change ∫ s, (∑' p, F p s) ∂μ ≤ N
    rw [← integral_tsum_of_summable_integral_norm (fun p ↦ (hInt p).integrableOn) htNorm]
    exact htμ.tsum_le_tsum hmμ hK
  · intro s
    have hs := (hK.mul_left (Real.sqrt (W/2))).of_nonneg_of_le (fun p ↦ hF0 p s) (fun p ↦ hFsup p s)
    calc
      _ ≤ Real.sqrt (W/2) * N := by
        rw [← tsum_mul_left]
        exact hs.tsum_le_tsum (fun p ↦ hFsup p s) (hK.mul_left _)
      _ ≤ (Real.sqrt (W₀/2) * Real.sqrt (Real.exp t)) * N := by
        rw [← Real.sqrt_mul (by positivity)]
        gcongr
        dsimp only [W, W₀]
        have hτ := mul_nonneg d.hτ.le (sub_nonneg.mpr ht1)
        nlinarith [mul_nonneg hD.le hτ]
      _ = _ := by dsimp [E]; ring

end FormalNeighborhoods
