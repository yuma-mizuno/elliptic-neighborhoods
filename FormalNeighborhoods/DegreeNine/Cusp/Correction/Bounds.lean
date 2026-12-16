module

public import FormalNeighborhoods.DegreeNine.Cusp.Correction.Basic

/-!
# Cusp bounds for deck corrections

The positive-weight deck correction is a finite sum along a residue class.
The weight-zero correction has a geometric denominator on each nonconstant
mode. Their estimates control the Gaussian envelopes of polar numerators.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods.LaurentDifference

theorem residueIndex_geometric_bounds {N : ℕ} [NeZero N] (i : Fin N) (j : ℤ) :
    j.natAbs ≤ (residueIndex N i j).natAbs ∧
      ∀ k : ℤ, (0 ≤ k ∧ k ≤ j ∨ j ≤ k ∧ k < 0) →
        (residueIndex N i k).natAbs ≤ (residueIndex N i j).natAbs := by
  have hN : (1 : ℤ) ≤ N := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hi : (i.val : ℤ) < N := by exact_mod_cast i.isLt
  have hi0 : (0 : ℤ) ≤ i.val := by positivity
  have he (k : ℤ) : residueIndex N i k = k*N+i.val := by rfl
  have hp (k : ℤ) (hk : 0 ≤ k) : 0 ≤ residueIndex N i k := by
    rw [he]
    positivity
  have hn (k : ℤ) (hk : k < 0) : residueIndex N i k ≤ 0 := by
    rw [he]
    nlinarith [mul_nonneg (show 0 ≤ -k-1 by omega) (show (0 : ℤ) ≤ N by positivity)]
  have hmono : Monotone (residueIndex N i) := by
    intro p q hpq
    rw [he, he]
    gcongr
  constructor
  · by_cases hj : 0 ≤ j
    · have hJ : j ≤ residueIndex N i j := by
        rw [he]
        nlinarith [mul_nonneg hj (show 0 ≤ (N : ℤ)-1 by omega)]
      exact_mod_cast (by rwa [Int.ofNat_natAbs_of_nonneg hj, Int.ofNat_natAbs_of_nonneg (hp j hj)] :
        (j.natAbs : ℤ) ≤ ((residueIndex N i j).natAbs : ℤ))
    · have hJ : residueIndex N i j ≤ j := by
        rw [he]
        nlinarith [mul_nonneg (show 0 ≤ -j-1 by omega) (show 0 ≤ (N : ℤ)-1 by omega)]
      exact_mod_cast (by
        rwa [Int.ofNat_natAbs_of_nonpos (by omega : j ≤ 0), Int.ofNat_natAbs_of_nonpos (hn j (by omega)),
          neg_le_neg_iff] : (j.natAbs : ℤ) ≤ ((residueIndex N i j).natAbs : ℤ))
  · intro k hk
    rcases hk with ⟨hk0,hkj⟩ | ⟨hjk,hk0⟩
    · exact_mod_cast (by
        rw [Int.ofNat_natAbs_of_nonneg (hp k hk0), Int.ofNat_natAbs_of_nonneg (hp j (hk0.trans hkj))]
        exact hmono hkj :
        ((residueIndex N i k).natAbs : ℤ) ≤ ((residueIndex N i j).natAbs : ℤ))
    · exact_mod_cast (by
        rw [Int.ofNat_natAbs_of_nonpos (hn k hk0), Int.ofNat_natAbs_of_nonpos (hn j (hjk.trans_lt hk0)),
          neg_le_neg_iff]
        exact hmono hjk :
        ((residueIndex N i k).natAbs : ℤ) ≤ ((residueIndex N i j).natAbs : ℤ))

/-- In the positive-degree difference solve, the Gaussian shift preserves any
mode-order bound whose increase is no faster than the shifted Gaussian.
The only growth factor is the number of terms in the residue-class interval. -/
theorem norm_positiveCorrection_le {N : ℕ} [NeZero N] (L : ℕ) {z : ℂ}
    (hz : z ≠ 0) (hZ : ‖z‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (r : ℤ → ℂ) (order : ℤ → ℤ)
    (p : ℤ) (hr : ∀ q, q.natAbs ≤ p.natAbs → ‖r q‖ ≤ C * ‖z‖^(order q))
    (hOrder : ∀ p q : ℤ, q.natAbs ≤ p.natAbs →
      order p ≤ order q + (L : ℤ)*(p^2-q^2)) :
    let e := Int.divModEquiv N
    let w (j : ℤ) := z ^ ((L : ℤ)*j^2)
    let ρ (i : Fin N) (j : ℤ) := r (residueIndex N i j) / w (residueIndex N i j)
    ‖w p * backwardsSum (ρ (e p).2) (e p).1‖ ≤ (p.natAbs : ℝ) * (C * ‖z‖^(order p)) := by
  intro e w ρ
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hTerm (q : ℤ) (hq : q.natAbs ≤ p.natAbs) :
      ‖w p * (r q/w q)‖ ≤ C*‖z‖^(order p) := by
    have he : w p * (r q/w q) = r q * z^((L : ℤ)*(p^2-q^2)) := by
      unfold w
      rw [← mul_div_assoc, mul_comm (z^((L : ℤ)*p^2)), mul_div_assoc, ← zpow_sub₀ hz]
      congr 2
      ring
    rw [he, norm_mul, norm_zpow]
    calc
      _ ≤ C*‖z‖^(order q) * ‖z‖^((L : ℤ)*(p^2-q^2)) :=
        mul_le_mul_of_nonneg_right (hr q hq) (by positivity)
      _ = C * ‖z‖^(order q+(L : ℤ)*(p^2-q^2)) := by rw [zpow_add₀ hnz.ne', mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hnz hZ (hOrder p q hq)) hC
  have hSum (i : Fin N) (Q : ℕ → ℤ) (n : ℕ)
      (hn : n ≤ p.natAbs) (hQ : ∀ j ∈ Finset.range n, (residueIndex N i (Q j)).natAbs ≤ p.natAbs) :
      ‖w p * ∑ j ∈ Finset.range n, ρ i (Q j)‖ ≤ (p.natAbs : ℝ)*(C*‖z‖^(order p)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖w p * ρ i (Q j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, C*‖z‖^(order p) :=
        Finset.sum_le_sum fun j hj ↦ hTerm (residueIndex N i (Q j)) (hQ j hj)
      _ = (n : ℝ)*(C*‖z‖^(order p)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
  let j := (e p).1
  let i := (e p).2
  have hp : residueIndex N i j = p := by
    change (Int.divModEquiv N).symm (e p) = p
    exact (Int.divModEquiv N).symm_apply_apply p
  have hIndex := residueIndex_geometric_bounds i j
  rw [hp] at hIndex
  change ‖w p * backwardsSum (ρ i) j‖ ≤ _
  generalize j = k at hIndex ⊢
  cases k with
  | ofNat n =>
    simp only [backwardsSum, mul_neg, norm_neg]
    exact hSum i (fun j : ℕ ↦ (j : ℤ)) n hIndex.1 fun j hj ↦
      hIndex.2 _ (Or.inl ⟨by positivity, by
        change (j : ℤ) ≤ (n : ℤ)
        exact_mod_cast (Finset.mem_range.mp hj).le⟩)
  | negSucc n =>
    simp only [backwardsSum]
    exact hSum i (fun j : ℕ ↦ -(j : ℤ)-1) (n+1) hIndex.1 fun j hj ↦
      hIndex.2 _ (Or.inr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)

/-- Integer order bounds are preserved by the positive-degree difference
shift, with the exponent measured in the ramified coordinate. -/
theorem floor_modeOrderBound_positiveDeck (a j b L : ℕ) (hb : 0 < b) (hba : b ≤ a)
    {p q : ℤ} (hq : q.natAbs ≤ p.natAbs) :
    ⌊(18*(b : ℚ)*L)*modeOrderBound a j p⌋ ≤
      ⌊(18*(b : ℚ)*L)*modeOrderBound a j q⌋ + (L : ℤ)*(p^2-q^2) := by
  have habs : |q| ≤ |p| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hq
  have h := modeOrderBound_positive_deck (a := a) (j := j) (k := 9*b) (by omega) (by omega) habs
  have hMul := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ 18*b*L by positivity)
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast at hMul
  rw [mul_add, show (18*(b : ℚ)*L)*(((p : ℚ)^2-(q : ℚ)^2)/(2*(9*(b : ℚ)))) =
    (((L : ℤ)*(p^2-q^2) : ℤ) : ℚ) by push_cast; field_simp; ring] at hMul
  simpa only [Int.floor_add_intCast] using Int.floor_mono hMul

/-- In the mode bound, the loss from a wall monomial is bounded by the
normal degree that it contributes. -/
theorem floor_modeOrderBound_wall (a j h L : ℕ) (hh : 0 < h) {p q : ℤ}
    (hq : (|q| : ℚ) ≤ 9*h/2) :
    ⌊(18*(h : ℚ)*L)*modeOrderBound a (j+h) (p-q)⌋ ≤
      ⌊(18*(h : ℚ)*L)*modeOrderBound a j p⌋ - (L : ℤ)*q^2 := by
  have hm := modeOrderBound_wall (a := a) (j := j) (h := h) (p := p) (l := q) hq
  have hG := wall_gaussian_loss_le hh (show |(q : ℚ)| ≤ 9*(h : ℚ)/2 by exact_mod_cast hq)
  have hCut : modeOrderBound a (j+h) (p-q) ≤ modeOrderBound a j p - (q : ℚ)^2/(18*h) := by
    linarith
  have hMul := mul_le_mul_of_nonneg_left hCut (show (0 : ℚ) ≤ 18*h*L by positivity)
  have hh' : (h : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [mul_sub, show (18*(h : ℚ)*L)*((q : ℚ)^2/(18*h)) =
    (((L : ℤ)*q^2 : ℤ) : ℚ) by push_cast; field_simp] at hMul
  simpa only [sub_eq_add_neg, ← Int.cast_neg, Int.floor_add_intCast] using Int.floor_mono hMul

theorem norm_positiveLaurentCoeff_invQParam_le {n b : ℕ} [NeZero (n*b)] (hb : 0 < n*b)
    (L : ℕ) (hL : 0 < L) {z : ℂ} (hz : z ≠ 0) (hZ : ‖z‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (r : ℤ → ℂ) (order : ℤ → ℤ) (p : ℤ)
    (hr : ∀ q, q.natAbs ≤ p.natAbs → ‖r q‖ ≤ C * ‖z‖^(order q))
    (hOrder : ∀ p q : ℤ, q.natAbs ≤ p.natAbs →
      order p ≤ order q + (L : ℤ)*(p^2-q^2)) :
    ‖positiveLaurentCoeff n b (Function.Periodic.invQParam (2*n*b*L : ℕ) z) r p‖ ≤
      (p.natAbs : ℝ) * (C * ‖z‖^(order p)) := by
  unfold positiveLaurentCoeff
  simp only [gaussianWeight_invQParam n b hb L hL hz]
  exact norm_positiveCorrection_le L hz hZ hC r order p hr hOrder

private theorem norm_one_sub_zpow_ge {z : ℂ} {ρ : ℝ} (hz : z ≠ 0) (hZ : ‖z‖ ≤ ρ)
    (hρ : ρ < 1) {n : ℤ} (hn : n ≠ 0) : 1-ρ ≤ ‖1-z^n‖ := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hρ' : 0 < ρ := hz'.trans_le hZ
  rcases lt_or_gt_of_ne hn with hn | hn
  · have hOne : 1-ρ ≤ ρ⁻¹-1 := by
      rw [le_sub_iff_add_le, ← one_div]
      apply (le_div_iff₀ hρ').mpr
      nlinarith [sq_nonneg (ρ-1)]
    have hZpow : ρ⁻¹ ≤ ‖z^n‖ := by
      rw [norm_zpow]
      calc
        _ ≤ ‖z‖⁻¹ := inv_anti₀ hz' hZ
        _ = ‖z‖^(-1 : ℤ) := (zpow_neg_one _).symm
        _ ≤ _ := zpow_le_zpow_right_of_le_one₀ hz' (hZ.trans hρ.le) (by omega)
    exact hOne.trans ((sub_le_sub_right hZpow 1).trans (by
      simpa only [norm_one, norm_sub_rev] using norm_sub_norm_le (z^n) (1 : ℂ)))
  · have hZpow : ‖z^n‖ ≤ ρ := by
      rw [norm_zpow]
      calc
        _ ≤ ‖z‖^(1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hz' (hZ.trans hρ.le) (by omega)
        _ ≤ ρ := by simpa using hZ
    exact (sub_le_sub_left hZpow 1).trans (by
      simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (z^n))

theorem norm_zeroLaurentCoeff_invQParam_le (W : ℕ) (hW : 0 < W) {z : ℂ} {ρ : ℝ}
    (hz : z ≠ 0) (hZ : ‖z‖ ≤ ρ) (hρ : ρ < 1) (r : ℤ → ℂ) (p : ℤ) :
    ‖zeroLaurentCoeff (Function.Periodic.invQParam W z) r p‖ ≤ (1-ρ)⁻¹ * ‖r p‖ := by
  by_cases hp : p = 0
  · simp [hp, zeroLaurentCoeff]
    positivity
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have he : Complex.exp (-(FormalNeighborhoods.kappa * Function.Periodic.invQParam W z) * (p : ℂ)) =
      z^(-(W : ℤ)*p) := by
    rw [← invQParam_exp_rat W hW hz]
    congr 1
    push_cast
    field_simp
  rw [zeroLaurentCoeff, he, norm_div, div_eq_mul_inv, mul_comm ‖r p‖]
  have hWi : (W : ℤ) ≠ 0 := by exact_mod_cast hW.ne'
  have hn : -(W : ℤ)*p ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hWi) hp
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (sub_pos.mpr hρ) (norm_one_sub_zpow_ge hz hZ hρ hn)) (norm_nonneg _)

end DegreeNine
