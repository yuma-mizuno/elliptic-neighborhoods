module

public import FormalNeighborhoods.Basic
public import TauCeti.Analysis.Complex.Laurent.Expansion
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Fourier–Laurent difference equations for negative-degree deck multipliers. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.LaurentDifference

open TauCeti

private theorem summable_laurent_all_radii {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (r : ℝ) (hr : 0 < r) : Summable (fun j : ℤ ↦ ‖circleLaurentCoeff f 0 1 j‖ * r ^ j) :=
  (hf.hasLaurentSeriesOnAnnulus_compl_singleton zero_lt_one).summable_norm_mul_zpow
    hr ENNReal.ofReal_lt_top

open Filter Function
open scoped Topology

/-- Sum along a residue class, from the left, in the coordinates in which the deck step
acts by translation. -/
def leftTail (r : ℤ → ℂ) (p : ℤ) : ℂ :=
  ∑' l : ℕ, r (p - (l : ℤ))

/-- The alternate sum, from the right, with the sign for `1 - G₀`. -/
def rightTail (r : ℤ → ℂ) (p : ℤ) : ℂ :=
  -(∑' l : ℕ, r (p + (l : ℤ) + 1))

theorem leftTail_sub_previous {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) :
    leftTail r p - leftTail r (p - 1) = r p := by
  let f : ℕ → ℂ := fun l ↦ r (p - (l : ℤ))
  have hf : Summable f := hr.comp_injective (i := fun l : ℕ ↦ p - (l : ℤ))
    (by intro a b hab; change p - (a : ℤ) = p - (b : ℤ) at hab; omega)
  have h := hf.sum_add_tsum_nat_add 1
  have hh (l : ℕ) : f (l + 1) = r (p - 1 - (l : ℤ)) := by
    change r (p - ((l + 1 : ℕ) : ℤ)) = _
    congr 1
    omega
  simp only [hh, Finset.range_one, Finset.sum_singleton] at h
  have hf₀ : f 0 = r p := by simp [f]
  rw [hf₀] at h
  change r p + leftTail r (p - 1) = leftTail r p at h
  rw [← h, add_sub_cancel_right]

theorem leftTail_sub_rightTail {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) :
    leftTail r p - rightTail r p = ∑' q : ℤ, r q := by
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addLeft p)
  let f := r ∘ e
  have hf : Summable f := hr.comp_injective e.injective
  have hleft : Summable (fun n : ℕ ↦ f n) := hf.comp_injective Nat.cast_injective
  have hright : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) := hf.comp_injective (by
    intro i j h
    change -((i : ℤ) + 1) = -((j : ℤ) + 1) at h
    omega)
  have h (n : ℕ) : f (-((n : ℤ) + 1)) = r (p + (n : ℤ) + 1) := by
    change r (p + -(-((n : ℤ) + 1))) = _
    rw [neg_neg, add_assoc]
  calc
    leftTail r p - rightTail r p =
        (∑' n : ℕ, f n) + (∑' n : ℕ, f (-((n : ℤ) + 1))) := by
      simp only [leftTail, rightTail, sub_neg_eq_add, h]
      rfl
    _ = ∑' j : ℤ, f j := (hleft.tsum_add hright).symm.trans (tsum_nat_add_neg_add_one hf)
    _ = _ := e.tsum_eq r

private theorem tsum_nat_tail_tendsto_zero {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun n ↦ ∑' l : ℕ, f (l + n)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∑' l, f l)).sub hf.hasSum.tendsto_sum_nat
  simp only [sub_self] at h
  exact h.congr fun n ↦ (eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add n)).symm

theorem leftTail_tendsto_negative {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) :
    Tendsto (fun n : ℕ ↦ leftTail r (p - (n : ℤ))) atTop (𝓝 0) := by
  let f : ℕ → ℂ := fun l ↦ r (p - (l : ℤ))
  have hf : Summable f := hr.comp_injective (i := fun l : ℕ ↦ p - (l : ℤ))
    (by intro a b hab; change p - (a : ℤ) = p - (b : ℤ) at hab; omega)
  apply (tsum_nat_tail_tendsto_zero hf).congr
  intro n
  unfold leftTail
  refine tsum_congr fun l ↦ ?_
  change r (p - ((l + n : ℕ) : ℤ)) = _
  congr 1
  omega

theorem rightTail_tendsto_positive {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) :
    Tendsto (fun n : ℕ ↦ rightTail r (p + (n : ℤ))) atTop (𝓝 0) := by
  let f : ℕ → ℂ := fun l ↦ r (p + (l : ℤ) + 1)
  have hf : Summable f := hr.comp_injective (i := fun l : ℕ ↦ p + (l : ℤ) + 1)
    (by intro a b hab; change p + (a : ℤ) + 1 = p + (b : ℤ) + 1 at hab; omega)
  have ht := (tsum_nat_tail_tendsto_zero hf).neg
  simp only [neg_zero] at ht
  apply ht.congr
  intro n
  unfold rightTail
  congr 1
  refine tsum_congr fun l ↦ ?_
  change r (p + ((l + n : ℕ) : ℤ) + 1) = _
  congr 1
  omega

theorem leftTail_eq_of_difference {r k : ℤ → ℂ} (hr : Summable r)
    (hk : ∀ p : ℤ, k p - k (p - 1) = r p)
    (hminus : ∀ p : ℤ, Tendsto (fun n : ℕ ↦ k (p - (n : ℤ))) atTop (𝓝 0)) :
    ∀ p, leftTail r p = k p := by
  intro p
  have hs : Summable (fun l : ℕ ↦ r (p - (l : ℤ))) :=
    hr.comp_injective (i := fun l : ℕ ↦ p - (l : ℤ))
      (by intro a b hab; change p - (a : ℤ) = p - (b : ℤ) at hab; omega)
  have hsum (n : ℕ) : ∑ l ∈ Finset.range n, r (p - (l : ℤ)) = k p - k (p - (n : ℤ)) := by
    rw [show (fun l : ℕ ↦ r (p - (l : ℤ))) =
        (fun l : ℕ ↦ k (p - (l : ℤ)) - k (p - ((l + 1 : ℕ) : ℤ))) by
      funext l
      rw [← hk]
      congr 2
      omega]
    simpa using Finset.sum_range_sub' (fun l : ℕ ↦ k (p - (l : ℤ))) n
  have h := (tendsto_const_nhds (x := k p)).sub (hminus p)
  simp only [sub_zero] at h
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (h.congr (fun n ↦ (hsum n).symm))

theorem rightTail_eq_of_difference {r k : ℤ → ℂ} (hr : Summable r)
    (hk : ∀ p : ℤ, k p - k (p - 1) = r p)
    (hplus : ∀ p : ℤ, Tendsto (fun n : ℕ ↦ k (p + (n : ℤ))) atTop (𝓝 0)) :
    ∀ p, rightTail r p = k p := by
  intro p
  have hs : Summable (fun l : ℕ ↦ r (p + (l : ℤ) + 1)) :=
    hr.comp_injective (i := fun l : ℕ ↦ p + (l : ℤ) + 1)
      (by intro a b hab; change p + (a : ℤ) + 1 = p + (b : ℤ) + 1 at hab; omega)
  have hsum (n : ℕ) : ∑ l ∈ Finset.range n, r (p + (l : ℤ) + 1) = k (p + (n : ℤ)) - k p := by
    rw [show (fun l : ℕ ↦ r (p + (l : ℤ) + 1)) =
        (fun l : ℕ ↦ k (p + ((l + 1 : ℕ) : ℤ)) - k (p + (l : ℤ))) by
      funext l
      rw [← hk]
      congr 2 <;> omega]
    simpa using Finset.sum_range_sub (fun l : ℕ ↦ k (p + (l : ℤ))) n
  have h := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (((hplus p).sub (tendsto_const_nhds (x := k p))).congr (fun n ↦ (hsum n).symm))
  unfold rightTail
  rw [h, zero_sub, neg_neg]

private def corrected (r : ℤ → ℂ) (p : ℤ) (a : ℂ) (q : ℤ) : ℂ :=
  (if q = p then a else 0) - r q

private theorem summable_corrected {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) (a : ℂ) :
    Summable (corrected r p a) := by
  exact (hasSum_ite_eq p a).summable.sub hr

private theorem tsum_corrected {r : ℤ → ℂ} (hr : Summable r) (p : ℤ) (a : ℂ) :
    ∑' q, corrected r p a q = a - ∑' q, r q := by
  have hs := summable_corrected hr p a
  have hs' : Summable (fun q : ℤ ↦ if q = p then a else 0) := by
    have := hs.add hr
    simpa only [corrected, sub_add_cancel] using this
  simp only [corrected, hs'.tsum_sub hr, tsum_ite_eq p (fun _ ↦ a)]

/-- On one normalized residue class, there is a unique wall coefficient and a unique
potential tending to zero at both ends. The difference is wall minus input. -/
theorem split_degree_class (r : ℤ → ℂ) (hr : Summable r) (p : ℤ) :
    ∃! aK : ℂ × (ℤ → ℂ),
      (∀ q : ℤ, aK.2 q - aK.2 (q - 1) = (if q = p then aK.1 else 0) - r q) ∧
      (∀ q : ℤ, Tendsto (fun n : ℕ ↦ aK.2 (q - (n : ℤ))) atTop (𝓝 0)) ∧
      (∀ q : ℤ, Tendsto (fun n : ℕ ↦ aK.2 (q + (n : ℤ))) atTop (𝓝 0)) := by
  let a := ∑' q, r q
  let g := corrected r p a
  have hg := summable_corrected hr p a
  have hgsum : (∑' q, g q) = 0 := by
    rw [tsum_corrected hr p a, sub_self]
  have ht (q : ℤ) : leftTail g q = rightTail g q :=
    sub_eq_zero.mp ((leftTail_sub_rightTail hg q).trans hgsum)
  refine ⟨⟨a, leftTail g⟩, ⟨leftTail_sub_previous hg, leftTail_tendsto_negative hg, ?_⟩, ?_⟩
  · intro q
    simp only [ht]
    exact rightTail_tendsto_positive hg q
  · rintro ⟨b, K⟩ ⟨hK, hminus, hplus⟩
    let g' := corrected r p b
    have hg' := summable_corrected hr p b
    have hl := leftTail_eq_of_difference hg' hK hminus
    have hr' := rightTail_eq_of_difference hg' hK hplus
    have hzero : (∑' q, g' q) = 0 := by
      rw [← leftTail_sub_rightTail hg' 0, hl, hr', sub_self]
    have hb : b = a := sub_eq_zero.mp ((tsum_corrected hr p b).symm.trans hzero)
    subst b
    exact Prod.ext rfl (funext fun q ↦ (hl q).symm)

/-- The Laurent series is absolutely summable on all positive-radius circles. -/
def LaurentSummable (r : ℤ → ℂ) : Prop :=
  ∀ B : ℝ, 1 < B → Summable fun j : ℤ ↦ ‖r j‖ * B ^ j.natAbs

theorem laurentSummable_coefficients {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) :
    LaurentSummable (fun j ↦ TauCeti.circleLaurentCoeff f 0 1 (-j)) := by
  intro B hB
  have hB₀ : 0 < B := zero_lt_one.trans hB
  have h₁ := summable_laurent_all_radii hf B hB₀
  have h₂ := summable_laurent_all_radii hf B⁻¹ (inv_pos.mpr hB₀)
  have h := (h₁.add h₂).comp_injective (i := fun j : ℤ ↦ -j) neg_injective
  refine h.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (by positivity)) fun j ↦ ?_
  change ‖TauCeti.circleLaurentCoeff f 0 1 (-j)‖ * B ^ j.natAbs ≤
    ‖TauCeti.circleLaurentCoeff f 0 1 (-j)‖ * B ^ (-j) +
    ‖TauCeti.circleLaurentCoeff f 0 1 (-j)‖ * B⁻¹ ^ (-j)
  by_cases hj : 0 ≤ j
  · rw [inv_zpow, ← zpow_neg, neg_neg, ← Int.natAbs_of_nonneg hj, zpow_natCast]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (by positivity))
  · rw [← Int.ofNat_natAbs_of_nonpos (le_of_not_ge hj), zpow_natCast]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (by positivity))

/-- Multiply by the Gaussian that removes the twist of the deck shift in degree `m`. -/
def normalizingGaussian (d : Data) (m : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (kappa * d.τ * (j : ℂ) ^ 2 / (2 * d.n * m))

theorem normalizingGaussian_ne_zero (d : Data) (m : ℕ) (j : ℤ) :
    normalizingGaussian d m j ≠ 0 :=
  Complex.exp_ne_zero _

theorem norm_normalizingGaussian (d : Data) (m : ℕ) (j : ℤ) :
    ‖normalizingGaussian d m j‖ =
      Real.exp (-(Real.pi * d.τ.im / (d.n * m)) * (j : ℝ) ^ 2) := by
  rw [normalizingGaussian, Complex.norm_exp]
  have h : (2 * (d.n : ℂ) * m) = ((2 * (d.n : ℝ) * m : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.div_ofReal_re]
  unfold kappa
  simp [Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem norm_normalizingGaussian_le_one (d : Data) (m : ℕ) (j : ℤ) :
    ‖normalizingGaussian d m j‖ ≤ 1 := by
  rw [norm_normalizingGaussian, ← Real.exp_zero, Real.exp_le_exp]
  have him := d.hτ.le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)

theorem norm_normalizingGaussian_anti (d : Data) (m : ℕ) {j k : ℤ}
    (h : j.natAbs ≤ k.natAbs) : ‖normalizingGaussian d m k‖ ≤ ‖normalizingGaussian d m j‖ := by
  rw [norm_normalizingGaussian, norm_normalizingGaussian, Real.exp_le_exp]
  have h' : (j : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
    have h'' : (j.natAbs : ℝ) ≤ k.natAbs := by exact_mod_cast h
    have h''' : |(j : ℝ)| ≤ |(k : ℝ)| := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using h''
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h''' 2
  have him := d.hτ.le
  exact mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr (by positivity))

/-- If the weight decreases and a positive comparison weight increases along a tail,
undoing the normalization at its first index costs only the weighted `ℓ¹` norm. -/
theorem norm_tsum_weighted_tail_le {r w : ℤ → ℂ} {u : ℤ → ℝ} {a : ℤ}
    {i : ℕ → ℤ} (hi : Injective i) (hw₀ : w a ≠ 0) (hu₀ : ∀ j, 0 ≤ u j)
    (hw : ∀ l, ‖w (i l)‖ ≤ ‖w a‖) (hu : ∀ l, u a ≤ u (i l))
    (hr : Summable fun j ↦ ‖r j‖ * u j) :
    ‖(∑' l : ℕ, w (i l) * r (i l)) / w a‖ * u a ≤ ∑' j, ‖r j‖ * u j := by
  let g : ℕ → ℂ := fun l ↦ (w (i l) * r (i l) / w a) * (u a : ℂ)
  have h₁ (l : ℕ) : ‖g l‖ ≤ ‖r (i l)‖ * u (i l) := by
    simp only [g, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu₀ a)]
    rw [show (‖w (i l)‖ * ‖r (i l)‖ / ‖w a‖) = ‖w (i l)‖ / ‖w a‖ * ‖r (i l)‖ by ring]
    have hratio : ‖w (i l)‖ / ‖w a‖ ≤ 1 :=
      (div_le_one (norm_pos_iff.mpr hw₀)).mpr (hw l)
    calc
      _ ≤ 1 * ‖r (i l)‖ * u a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)) (hu₀ a)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hu l) (norm_nonneg _)
  have hr' := hr.comp_injective hi
  have hg := hr'.of_nonneg_of_le (fun l ↦ norm_nonneg (g l)) h₁
  calc
    _ = ‖∑' l, g l‖ := by
      simp only [g, tsum_mul_right, tsum_div_const, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hu₀ a)]
    _ ≤ ∑' l, ‖g l‖ := norm_tsum_le_tsum_norm hg
    _ ≤ ∑' l, ‖r (i l)‖ * u (i l) := hg.tsum_le_tsum h₁ hr'
    _ ≤ _ := tsum_comp_le_tsum_of_inj hr (fun j ↦ mul_nonneg (norm_nonneg _) (hu₀ j)) hi

theorem LaurentSummable.summable {r : ℤ → ℂ} (hr : LaurentSummable r) : Summable r := by
  apply Summable.of_norm
  exact (hr 2 (by norm_num)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by norm_num))

theorem LaurentSummable.sub {r s : ℤ → ℂ} (hr : LaurentSummable r) (hs : LaurentSummable s) :
    LaurentSummable (r - s) := by
  intro B hB
  refine ((hr B hB).add (hs B hB)).of_nonneg_of_le
    (fun j ↦ mul_nonneg (norm_nonneg _) (by positivity)) fun j ↦ ?_
  rw [Pi.sub_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)

theorem LaurentSummable.of_finiteSupport {r : ℤ → ℂ} (hr : Function.HasFiniteSupport r) :
    LaurentSummable r := by
  intro B hB
  apply summable_of_hasFiniteSupport
  refine hr.subset fun j hj hj' ↦ ?_
  exact hj (by simp [hj'])

private theorem summable_geometric_natAbs : Summable (fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)

/-- Uniform bounds at every larger radius imply absolute convergence at the given radius. -/
theorem laurentSummable_of_weighted_bounds {r : ℤ → ℂ}
    (hr : ∀ B : ℝ, 1 < B → ∃ C : ℝ, ∀ j : ℤ, ‖r j‖ * B ^ j.natAbs ≤ C) :
    LaurentSummable r := by
  intro B hB
  obtain ⟨C, hC⟩ := hr (2 * B) (by linarith)
  refine (summable_geometric_natAbs.mul_left C).of_nonneg_of_le
    (fun j ↦ mul_nonneg (norm_nonneg _) (by positivity)) fun j ↦ ?_
  have h := hC j
  rw [mul_pow, mul_left_comm, mul_comm ((2 : ℝ) ^ j.natAbs),
    ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j.natAbs), div_eq_mul_inv, ← inv_pow] at h
  simpa only [one_div] using h

/-- The integer obtained from a residue representative by the specified number of full modulus
steps. -/
def residueIndex (n : ℕ) [NeZero n] (i : Fin n) (k : ℤ) : ℤ :=
  (Int.divModEquiv n).symm (k, i)

theorem residueIndex_injective (n : ℕ) [NeZero n] (i : Fin n) :
    Injective (residueIndex n i) :=
  fun _ _ h ↦ congrArg Prod.fst ((Int.divModEquiv n).symm.injective h)

theorem residueIndex_left (n : ℕ) [NeZero n] (i : Fin n) (k : ℤ) (l : ℕ) :
    residueIndex n i (k - (l : ℤ)) = residueIndex n i k - (l : ℤ) * n := by
  simp only [residueIndex, Int.divModEquiv_symm_apply]
  ring

theorem residueIndex_right (n : ℕ) [NeZero n] (i : Fin n) (k : ℤ) (l : ℕ) :
    residueIndex n i (k + (l : ℤ) + 1) = residueIndex n i k + ((l : ℤ) + 1) * n := by
  simp only [residueIndex, Int.divModEquiv_symm_apply]
  ring

theorem left_natAbs_le {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ a) : a.natAbs ≤ b.natAbs := by
  have h : (a.natAbs : ℤ) ≤ b.natAbs := by
    rw [Int.ofNat_natAbs_of_nonpos ha, Int.ofNat_natAbs_of_nonpos (hb.trans ha)]
    exact neg_le_neg hb
  exact_mod_cast h

theorem right_natAbs_le {a b : ℤ} (ha : 0 ≤ a) (hb : a ≤ b) : a.natAbs ≤ b.natAbs := by
  have h : (a.natAbs : ℤ) ≤ b.natAbs := by
    rwa [Int.natAbs_of_nonneg ha, Int.natAbs_of_nonneg (ha.trans hb)]
  exact_mod_cast h

theorem summable_normalized {r w : ℤ → ℂ} (hr : LaurentSummable r)
    (hw : ∀ j, ‖w j‖ ≤ 1) : Summable (w * r) := by
  apply Summable.of_norm
  refine hr.summable.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw j)

/-- Equation in each normalized residue class. The potential is measured in the original
Laurent coefficients, before multiplication by the normalizing weight. -/
def DegreeSplit (n : ℕ) [NeZero n] (r w : ℤ → ℂ) (cut : Fin n → ℤ)
    (aK : (Fin n → ℂ) × (ℤ → ℂ)) : Prop :=
  LaurentSummable aK.2 ∧
    ∀ (i : Fin n) (j : ℤ),
      w (residueIndex n i j) * aK.2 (residueIndex n i j) -
        w (residueIndex n i (j - 1)) * aK.2 (residueIndex n i (j - 1)) =
        (if j = cut i then aK.1 i else 0) - w (residueIndex n i j) * r (residueIndex n i j)

/-- In one degree, split a Laurent coefficient sequence into its wall entries and a
decaying potential for the difference equation. Each cut picks one index in each residue
class. The normalization is allowed to be any nonzero weight bounded by one and
decreasing with the absolute value of the Laurent index. -/
theorem split_degree (n : ℕ) [NeZero n] (r w : ℤ → ℂ) (cut : Fin n → ℤ)
    (hr : LaurentSummable r) (hw₀ : ∀ j, w j ≠ 0) (hw₁ : ∀ j, ‖w j‖ ≤ 1)
    (hw : ∀ j k : ℤ, j.natAbs ≤ k.natAbs → ‖w k‖ ≤ ‖w j‖) :
    ∃! aK, DegreeSplit n r w cut aK := by
  let e := Int.divModEquiv n
  let rr (i : Fin n) : ℤ → ℂ := fun j ↦ w (residueIndex n i j) * r (residueIndex n i j)
  let a (i : Fin n) := ∑' j, rr i j
  have hrr (i : Fin n) : Summable (rr i) :=
    (summable_normalized hr hw₁).comp_injective (residueIndex_injective n i)
  let R (j : ℤ) : ℂ := if (e j).1 = cut (e j).2 then a (e j).2 / w j else 0
  have hR (i : Fin n) (j : ℤ) :
      R (residueIndex n i j) = if j = cut i then a i / w (residueIndex n i j) else 0 := by
    simp only [R, residueIndex, e, Equiv.apply_symm_apply]
  have hRfin : Function.HasFiniteSupport R := by
    refine (Set.finite_range fun i : Fin n ↦ residueIndex n i (cut i)).subset ?_
    intro p hp
    refine ⟨(e p).2, ?_⟩
    by_contra he
    have hn : (e p).1 ≠ cut (e p).2 := by
      intro hc
      apply he
      change e.symm (cut (e p).2, (e p).2) = p
      rw [← hc, Prod.mk.eta, e.symm_apply_apply]
    exact hp (ite_eq_right hn)
  let g := R - r
  have hg : LaurentSummable g := (LaurentSummable.of_finiteSupport hRfin).sub hr
  let gg (i : Fin n) : ℤ → ℂ := fun j ↦ w (residueIndex n i j) * g (residueIndex n i j)
  have hg_eq (i : Fin n) : gg i = corrected (rr i) (cut i) (a i) := by
    funext j
    simp only [gg, g, Pi.sub_apply, hR, mul_sub, corrected, rr]
    split_ifs
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hw₀ _)]
    · rw [mul_zero]
  have hgg (i : Fin n) : Summable (gg i) :=
    (summable_normalized hg hw₁).comp_injective (residueIndex_injective n i)
  have hgg_zero (i : Fin n) : (∑' j, gg i j) = 0 := by
    rw [hg_eq, tsum_corrected (hrr i), sub_self]
  have htails (i : Fin n) (j : ℤ) : leftTail (gg i) j = rightTail (gg i) j :=
    sub_eq_zero.mp ((leftTail_sub_rightTail (hgg i) j).trans (hgg_zero i))
  let K (j : ℤ) : ℂ := leftTail (gg (e j).2) (e j).1 / w j
  have hK (i : Fin n) (j : ℤ) :
      K (residueIndex n i j) = leftTail (gg i) j / w (residueIndex n i j) := by
    simp only [K, residueIndex, e, Equiv.apply_symm_apply]
  have hKn (i : Fin n) (j : ℤ) :
      w (residueIndex n i j) * K (residueIndex n i j) = leftTail (gg i) j := by
    rw [hK, ← mul_div_assoc, mul_div_cancel_left₀ _ (hw₀ _)]
  have hKrapid : LaurentSummable K := by
    apply laurentSummable_of_weighted_bounds
    intro B hB
    refine ⟨∑' p, ‖g p‖ * B ^ p.natAbs, ?_⟩
    intro p
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    change ‖K (residueIndex n i j)‖ * B ^ (residueIndex n i j).natAbs ≤ _
    rw [hK]
    let b := residueIndex n i j
    have hu₀ (q : ℤ) : 0 ≤ B ^ q.natAbs := by positivity
    have hu {q : ℤ} (hq : b.natAbs ≤ q.natAbs) : B ^ b.natAbs ≤ B ^ q.natAbs :=
      pow_le_pow_right₀ hB.le hq
    by_cases hj : b ≤ 0
    · have hleft (l : ℕ) : b.natAbs ≤ (residueIndex n i (j - (l : ℤ))).natAbs := by
        apply left_natAbs_le hj
        rw [residueIndex_left]
        exact sub_le_self _ (by positivity)
      exact norm_tsum_weighted_tail_le
        ((residueIndex_injective n i).comp (by intro x y he; change j - (x : ℤ) = j - (y : ℤ) at he; omega))
        (hw₀ b) hu₀ (fun l ↦ hw _ _ (hleft l)) (fun l ↦ hu (hleft l)) (hg B hB)
    · rw [htails]
      simp only [rightTail, neg_div, norm_neg]
      have hright (l : ℕ) : b.natAbs ≤ (residueIndex n i (j + (l : ℤ) + 1)).natAbs := by
        apply right_natAbs_le (le_of_not_ge hj)
        rw [residueIndex_right]
        exact le_add_of_nonneg_right (by positivity)
      exact norm_tsum_weighted_tail_le
        ((residueIndex_injective n i).comp (by
          intro x y he
          change j + (x : ℤ) + 1 = j + (y : ℤ) + 1 at he
          omega))
        (hw₀ b) hu₀ (fun l ↦ hw _ _ (hright l)) (fun l ↦ hu (hright l)) (hg B hB)
  have hspec : DegreeSplit n r w cut ⟨a, K⟩ := by
    refine ⟨hKrapid, fun i j ↦ ?_⟩
    rw [hKn, hKn, leftTail_sub_previous (hgg i), hg_eq]
    rfl
  refine ⟨⟨a, K⟩, hspec, ?_⟩
  rintro ⟨a', K'⟩ hspec'
  have hu (A : (Fin n → ℂ) × (ℤ → ℂ)) (hA : DegreeSplit n r w cut A) (i : Fin n) :
      (A.1 i, fun j ↦ w (residueIndex n i j) * A.2 (residueIndex n i j)) =
        (split_degree_class (rr i) (hrr i) (cut i)).choose := by
    apply (split_degree_class (rr i) (hrr i) (cut i)).choose_spec.2
    refine ⟨hA.2 i, ?_, ?_⟩
    · intro p
      have hs := (summable_normalized hA.1 hw₁).comp_injective
        (i := fun l : ℕ ↦ residueIndex n i (p - (l : ℤ)))
        ((residueIndex_injective n i).comp (by
          intro x y he
          change p - (x : ℤ) = p - (y : ℤ) at he
          omega))
      rw [← Nat.cofinite_eq_atTop]
      exact hs.tendsto_cofinite_zero
    · intro p
      have hs := (summable_normalized hA.1 hw₁).comp_injective
        (i := fun l : ℕ ↦ residueIndex n i (p + (l : ℤ)))
        ((residueIndex_injective n i).comp (by
          intro x y he
          change p + (x : ℤ) = p + (y : ℤ) at he
          omega))
      rw [← Nat.cofinite_eq_atTop]
      exact hs.tendsto_cofinite_zero
  have heq (i : Fin n) := (hu ⟨a', K'⟩ hspec' i).trans (hu ⟨a, K⟩ hspec i).symm
  apply Prod.ext
  · exact funext fun i ↦ congrArg Prod.fst (heq i)
  · funext p
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    exact mul_left_cancel₀ (hw₀ _) (congrFun (congrArg Prod.snd (heq i)) j)

/-- The degree splitting for the Gaussian normalizing the deck shift. -/
theorem split_degree_gaussian (d : Data) (m : ℕ) (hm : 0 < m) (r : ℤ → ℂ)
    (cut : Fin (d.n * m) → ℤ) (hr : LaurentSummable r) :
    letI : NeZero (d.n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos d.hn hm)⟩
    ∃! aK, DegreeSplit (d.n * m) r (normalizingGaussian d m) cut aK := by
  let _ : NeZero (d.n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos d.hn hm)⟩
  exact split_degree (d.n * m) r (normalizingGaussian d m) cut hr
    (normalizingGaussian_ne_zero d m) (norm_normalizingGaussian_le_one d m)
    (fun _ _ ↦ norm_normalizingGaussian_anti d m)

/-- Reconstruct a function on the punctured plane using the `x^{-j}` convention. -/
def laurentSum (r : ℤ → ℂ) (x : ℂ) : ℂ :=
  ∑' j : ℤ, r j * x ^ (-j)

theorem LaurentSummable.summable_at {r : ℤ → ℂ} (hr : LaurentSummable r) {x : ℂ}
    (hx : x ≠ 0) : Summable (fun j : ℤ ↦ r j * x ^ (-j)) := by
  let B : ℝ := 1 + max ‖x‖ ‖x‖⁻¹
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hB : 1 < B := by
    change 1 < 1 + max ‖x‖ ‖x‖⁻¹
    linarith [le_max_left ‖x‖ ‖x‖⁻¹]
  have hnorm : ‖x‖ ≤ B := by
    change ‖x‖ ≤ 1 + max ‖x‖ ‖x‖⁻¹
    linarith [le_max_left ‖x‖ ‖x‖⁻¹]
  have hinv : ‖x‖⁻¹ ≤ B := by
    change ‖x‖⁻¹ ≤ 1 + max ‖x‖ ‖x‖⁻¹
    linarith [le_max_right ‖x‖ ‖x‖⁻¹]
  apply Summable.of_norm
  refine (hr B hB).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
  rw [norm_mul, norm_zpow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  by_cases hj : 0 ≤ j
  · rw [zpow_neg, ← inv_zpow, ← Int.natAbs_of_nonneg hj, zpow_natCast]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hx₀.le) hinv _
  · rw [← Int.ofNat_natAbs_of_nonpos (le_of_not_ge hj), zpow_natCast]
    exact pow_le_pow_left₀ hx₀.le hnorm _

theorem LaurentSummable.hasLaurentSeries {r : ℤ → ℂ} (hr : LaurentSummable r) :
    TauCeti.HasLaurentSeriesOnAnnulus (laurentSum r) (fun j ↦ r (-j)) 0 0 ⊤ := by
  apply TauCeti.hasLaurentSeriesOnAnnulus_of_hasSum
  intro x hx
  have hs := (hr.summable_at hx).hasSum
  rw [← (Equiv.neg ℤ).hasSum_iff] at hs
  change HasSum (fun j : ℤ ↦ r (-j) * x ^ (-(-j))) (laurentSum r x) at hs
  simpa only [neg_neg, sub_zero, smul_eq_mul, mul_comm] using hs

theorem LaurentSummable.differentiableOn_sum {r : ℤ → ℂ} (hr : LaurentSummable r) :
    DifferentiableOn ℂ (laurentSum r) {0}ᶜ := by
  simpa [Set.compl_eq_univ_sdiff] using hr.hasLaurentSeries.differentiableOn

theorem laurentSum_coefficients {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    {x : ℂ} (hx : x ≠ 0) :
    laurentSum (fun j ↦ TauCeti.circleLaurentCoeff f 0 1 (-j)) x = f x := by
  have h := (hf.hasLaurentSeriesOnAnnulus_compl_singleton zero_lt_one).hasSum (w := x) (by simpa)
  have h' := (Equiv.neg ℤ).hasSum_iff.mpr h
  simpa only [laurentSum, Function.comp_apply, Equiv.neg_apply, sub_zero, smul_eq_mul, mul_comm]
    using h'.tsum_eq

/-- In degree `m`, the bare deck step sends the Gaussian-normalized Laurent monomial
with index `j` to the one with index `j + n*m`. -/
theorem normalizingGaussian_shift (d : Data) {m : ℕ} (hm : 0 < m) (j : ℤ) :
    normalizingGaussian d m (j + (d.n * m : ℕ)) *
      Complex.exp (-(kappa * d.τ) * ((j : ℂ) + (d.n * m : ℂ) / 2)) =
    normalizingGaussian d m j := by
  unfold normalizingGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  have hdn : (d.n : ℂ) ≠ 0 := by exact_mod_cast d.hn.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- The wall Laurent coefficients in the original basis. -/
def wallPart (n : ℕ) [NeZero n] (w : ℤ → ℂ) (cut : Fin n → ℤ)
    (a : Fin n → ℂ) (j : ℤ) : ℂ :=
  let e := Int.divModEquiv n j
  if e.1 = cut e.2 then a e.2 / w j else 0

theorem wallPart_residueIndex (n : ℕ) [NeZero n] (w : ℤ → ℂ) (cut : Fin n → ℤ)
    (a : Fin n → ℂ) (i : Fin n) (j : ℤ) :
    wallPart n w cut a (residueIndex n i j) =
      if j = cut i then a i / w (residueIndex n i j) else 0 := by
  simp only [wallPart, residueIndex, Equiv.apply_symm_apply]

theorem wallPart_finiteSupport (n : ℕ) [NeZero n] (w : ℤ → ℂ) (cut : Fin n → ℤ)
    (a : Fin n → ℂ) : Function.HasFiniteSupport (wallPart n w cut a) := by
  let e := Int.divModEquiv n
  refine (Set.finite_range fun i : Fin n ↦ residueIndex n i (cut i)).subset ?_
  intro p hp
  refine ⟨(e p).2, ?_⟩
  by_contra he
  have hn : (e p).1 ≠ cut (e p).2 := by
    intro hc
    apply he
    change e.symm (cut (e p).2, (e p).2) = p
    rw [← hc, Prod.mk.eta, e.symm_apply_apply]
  exact hp (ite_eq_right hn)

/-- In the original Laurent basis, the bare deck step shifts the index by `n*m`
and multiplies by the unnormalized scalar. -/
def degreeDeckCoeff (d : Data) (m : ℕ) (r : ℤ → ℂ) (j : ℤ) : ℂ :=
  Complex.exp (-(kappa * d.τ) * ((j : ℂ) - (d.n * m : ℂ) / 2)) *
    r (j - (d.n * m : ℕ))

private theorem degreeDeck_term (d : Data) (m : ℕ) (r : ℤ → ℂ) (z : ℂ) (j : ℤ) :
    degreeDeckCoeff d m r (j + (d.n * m : ℕ)) *
          (Complex.exp (kappa * z)) ^ (-(j + (d.n * m : ℕ))) =
        d.factor (0, 1) z ^ m * (r j * Complex.exp (kappa * (z + d.τ)) ^ (-j)) := by
  rw [degreeDeckCoeff, add_sub_cancel_right, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
    Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_natCast_mul]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Complex.ofReal_zero, mul_zero,
    zero_sub]
  push_cast
  conv_lhs => rw [mul_assoc, mul_comm (r j), ← mul_assoc, ← Complex.exp_add]
  conv_rhs => rw [mul_comm (r j), ← mul_assoc, ← Complex.exp_add]
  congr 2
  unfold kappa
  ring

theorem hasSum_degreeDeck (d : Data) (m : ℕ) {r : ℤ → ℂ} (hr : LaurentSummable r) (z : ℂ) :
    HasSum (fun j : ℤ ↦ degreeDeckCoeff d m r j * Complex.exp (kappa * z) ^ (-j))
      (d.factor (0, 1) z ^ m * laurentSum r (Complex.exp (kappa * (z + d.τ)))) := by
  have h := (hr.summable_at (Complex.exp_ne_zero (kappa * (z + d.τ)))).hasSum.mul_left
    (d.factor (0, 1) z ^ m)
  apply (Equiv.addRight (d.n * m : ℕ) : ℤ ≃ ℤ).hasSum_iff.mp
  exact h.congr_fun fun j ↦ degreeDeck_term d m r z j

theorem DegreeSplit.coefficient_equation {d : Data} {m : ℕ} [NeZero (d.n * m)]
    (hm : 0 < m) {r : ℤ → ℂ} {cut : Fin (d.n * m) → ℤ} {aK : (Fin (d.n * m) → ℂ) × (ℤ → ℂ)}
    (h : DegreeSplit (d.n * m) r (normalizingGaussian d m) cut aK) (p : ℤ) :
    aK.2 p - degreeDeckCoeff d m aK.2 p =
      wallPart (d.n * m) (normalizingGaussian d m) cut aK.1 p - r p := by
  let e := Int.divModEquiv (d.n * m)
  obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
  let q := residueIndex (d.n * m) i j
  have hq : residueIndex (d.n * m) i (j - 1) = q - (d.n * m : ℕ) := by
    simpa only [Int.natCast_one, one_mul] using residueIndex_left (d.n * m) i j 1
  have hσ := normalizingGaussian_shift d hm (q - (d.n * m : ℕ))
  rw [sub_add_cancel] at hσ
  have hσ' : normalizingGaussian d m q *
      Complex.exp (-(kappa * d.τ) * ((q : ℂ) - (d.n * m : ℂ) / 2)) =
        normalizingGaussian d m (q - (d.n * m : ℕ)) := by
    convert hσ using 3
    push_cast
    ring
  have hR : normalizingGaussian d m q *
      wallPart (d.n * m) (normalizingGaussian d m) cut aK.1 q =
      (if j = cut i then aK.1 i else 0) := by
    rw [show q = residueIndex (d.n * m) i j by rfl, wallPart_residueIndex]
    split_ifs
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (normalizingGaussian_ne_zero _ _ _)]
    · rw [mul_zero]
  apply mul_left_cancel₀ (normalizingGaussian_ne_zero d m q)
  change normalizingGaussian d m q * (aK.2 q - degreeDeckCoeff d m aK.2 q) =
    normalizingGaussian d m q * (wallPart (d.n * m) (normalizingGaussian d m) cut aK.1 q - r q)
  rw [mul_sub, mul_sub, hR, degreeDeckCoeff, ← mul_assoc, hσ']
  simpa only [hq] using h.2 i j

/-- The convergent Laurent sums of the split coefficients satisfy the difference equation
under the deck transformation on the covering plane. -/
theorem DegreeSplit.function_equation {d : Data} {m : ℕ} [NeZero (d.n * m)]
    (hm : 0 < m) {r : ℤ → ℂ} {cut : Fin (d.n * m) → ℤ} {aK : (Fin (d.n * m) → ℂ) × (ℤ → ℂ)}
    (hr : LaurentSummable r)
    (h : DegreeSplit (d.n * m) r (normalizingGaussian d m) cut aK) (z : ℂ) :
    laurentSum aK.2 (Complex.exp (kappa * z)) -
      d.factor (0, 1) z ^ m * laurentSum aK.2 (Complex.exp (kappa * (z + d.τ))) =
        laurentSum (wallPart (d.n * m) (normalizingGaussian d m) cut aK.1)
          (Complex.exp (kappa * z)) - laurentSum r (Complex.exp (kappa * z)) := by
  have hx := Complex.exp_ne_zero (kappa * z)
  have hleft := (h.1.summable_at hx).hasSum.sub (hasSum_degreeDeck d m h.1 z)
  have hr' := LaurentSummable.of_finiteSupport
    (wallPart_finiteSupport (d.n * m) (normalizingGaussian d m) cut aK.1)
  have hright := (hr'.summable_at hx).hasSum.sub (hr.summable_at hx).hasSum
  apply (hleft.congr_fun _).unique hright
  intro j
  rw [← sub_mul, ← h.coefficient_equation hm j, sub_mul]

end FormalNeighborhoods.LaurentDifference
