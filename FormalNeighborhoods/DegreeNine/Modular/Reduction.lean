module

public import FormalNeighborhoods.DegreeNine.Wall.Symmetry
public import FormalNeighborhoods.Analysis.LowerHalfPlane
public import Mathlib.Analysis.Fourier.ZMod

/-! # Reduction from a Fourier inversion law and a holomorphic limit -/

public section
noncomputable section

namespace DegreeNine

open Filter Function
open scoped Topology

private theorem dft_period_of_support {m : ℕ} [NeZero (9*m)] {x : ZMod (9*m) → ℂ}
    (h : ∀ j : ℤ, ¬(3 : ℤ) ∣ j → x (j : ZMod (9*m)) = 0) :
    Periodic (ZMod.dft x) (3 * (m : ZMod (9*m))) := by
  intro k
  rw [ZMod.dft_apply, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (3 : ℤ) ∣ (j.val : ℤ)
  · obtain ⟨a, ha⟩ := hj
    have hJ : j = (3 : ZMod (9*m)) * (a : ZMod (9*m)) := by
      have he := congrArg (fun p : ℤ ↦ (p : ZMod (9*m))) ha
      simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, ZMod.natCast_zmod_val] using he
    have hzero : j * (3 * (m : ZMod (9*m))) = 0 := by
      rw [hJ, show 3 * (a : ZMod (9*m)) * (3 * (m : ZMod (9*m))) =
        ((9*m : ℕ) : ZMod (9*m)) * a by push_cast; ring, ZMod.natCast_self, zero_mul]
    rw [mul_add, hzero, add_zero]
  · have hJ := h (j.val : ℤ) hj
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hJ
    rw [hJ, smul_zero, smul_zero]

private theorem inv_im_pos {t : ℂ} (ht : 0 < t.im) : 0 < (-t⁻¹).im := by
  simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos ht (Complex.normSq_pos.mpr (fun hz ↦ ht.ne' (by simp [hz])))

private theorem inv_im_neg {u : ℂ} (hu : u.im < 0) : (-u⁻¹).im < 0 := by
  simp only [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_neg_of_neg_of_pos hu (Complex.normSq_pos.mpr (fun hz ↦ hu.ne (by simp [hz])))

/-- Descend full-index support, Fourier inversion, and the holomorphic limit
to the reduced wall sequence. The scalar in the S law is kept explicit. -/
theorem reduction_of_full_transform {m : ℕ} [NeZero (9*m)]
    (C : ℂ → ℂ → ZMod (9*m) → ℂ) (scale : ℂ → ℂ)
    (support : ∀ t u, 0 < t.im → u.im < 0 → ∀ j : ℤ, ¬(3 : ℤ) ∣ j →
      C t u j = 0)
    (invert : ∀ t u, 0 < t.im → u.im < 0 →
      C (-t⁻¹) (-u⁻¹) = scale t • ZMod.dft (C t u))
    (normalized : ∀ t, 0 < t.im → scale (-t⁻¹) * scale t * (9*m : ℂ) = 1)
    (initial : ∀ t, 0 < t.im → ∀ j : ℤ,
      Tendsto (fun u ↦ C t u (j : ZMod (9*m))) (comap Complex.im atBot)
        (𝓝 (atIndex (walls t m) j)))
    (τ : ℂ) (hτ : 0 < τ.im) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
      atIndex (g τ m) (-p) = atIndex (g τ m) p := by
  let : NeBot (comap Complex.im atBot) := FormalNeighborhoods.im_atBot_neBot
  have hLower : ∀ᶠ u in comap Complex.im atBot, u.im < 0 :=
    tendsto_comap.eventually (eventually_lt_atBot 0)
  have hEven (u : ℂ) (hu : u.im < 0) : Function.Even (C τ u) := by
    have h := invert (-τ⁻¹) (-u⁻¹) (inv_im_pos hτ) (inv_im_neg hu)
    simp only [inv_neg, inv_inv, neg_neg] at h
    rw [invert τ u hτ hu, map_smul, smul_smul, ZMod.dft_dft] at h
    intro j
    have hh := congrFun h j
    norm_num only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hh
    rw [← mul_assoc, normalized τ hτ, one_mul] at hh
    exact hh.symm
  have hPeriod (u : ℂ) (hu : u.im < 0) :
      Periodic (C τ u) (3 * (m : ZMod (9*m))) := by
    have h := invert (-τ⁻¹) (-u⁻¹) (inv_im_pos hτ) (inv_im_neg hu)
    simp only [inv_neg, inv_inv, neg_neg] at h
    rw [h]
    intro j
    simp only [Pi.smul_apply, dft_period_of_support
      (support (-τ⁻¹) (-u⁻¹) (inv_im_pos hτ) (inv_im_neg hu)) j]
  apply reduction_of_full_symmetries τ m
  · intro j hj
    have hlim := initial τ hτ j
    have heq : (fun u ↦ C τ u (j : ZMod (9*m))) =ᶠ[comap Complex.im atBot] fun _ ↦ 0 :=
      hLower.mono fun u hu ↦ support τ u hτ hu j hj
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  · intro j
    have hEq : (fun u ↦ C τ u ((j+3*(m : ℤ) : ℤ) : ZMod (9*m))) =ᶠ[comap Complex.im atBot]
        fun u ↦ C τ u (j : ZMod (9*m)) := by
      filter_upwards [hLower] with u hu
      push_cast
      exact hPeriod u hu (j : ZMod (9*m))
    exact tendsto_nhds_unique (initial τ hτ _) ((initial τ hτ j).congr' hEq.symm)
  · intro j
    have hEq : (fun u ↦ C τ u ((-j : ℤ) : ZMod (9*m))) =ᶠ[comap Complex.im atBot]
        fun u ↦ C τ u (j : ZMod (9*m)) := by
      filter_upwards [hLower] with u hu
      push_cast
      exact hEven u hu (j : ZMod (9*m))
    exact tendsto_nhds_unique (initial τ hτ _) ((initial τ hτ j).congr' hEq.symm)

end DegreeNine
