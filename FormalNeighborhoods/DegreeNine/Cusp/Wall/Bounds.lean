module

public import FormalNeighborhoods.DegreeNine.Cusp.Correction.Bounds
public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Arithmetic

/-!
# Gaussian order bounds under the cusp wall action

Multiplication by a wall mode can lower the Laurent exponent of a polar
mode. The quadratic order envelope bounds that loss and is preserved by the
finite exponential defining the wall flow.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods PowerSeries Finset Function

private theorem mode_weight_shift_le (p l : ℤ) {B : ℕ} (hB : l.natAbs ≤ B) :
    (1+((p+l).natAbs : ℝ)) ≤ (1+(B : ℝ))*(1+(p.natAbs : ℝ)) := by
  have h : ((p+l).natAbs : ℝ) ≤ p.natAbs + l.natAbs := by exact_mod_cast Int.natAbs_add_le p l
  have hb : (l.natAbs : ℝ) ≤ B := by exact_mod_cast hB
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ B by positivity) (show (0 : ℝ) ≤ p.natAbs by positivity)]

private theorem wallMode_multiplier_bound (p l : ℤ) (a : ℕ) {j : ℕ × ℕ} {m M B : ℕ}
    (hm : m ≤ M) (hj : j.1+j.2 = m) (hl : l.natAbs ≤ B) :
    ‖(j.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((j.2 : ℂ)-a)‖ ≤
      ((M : ℝ)*(1+B)+(B : ℝ)*(M+a))*(1+(p.natAbs : ℝ)) := by
  have h1 : (j.1 : ℝ) ≤ M := by exact_mod_cast (by omega : j.1 ≤ M)
  have h2 : (j.2 : ℝ) ≤ M := by exact_mod_cast (by omega : j.2 ≤ M)
  have hB : (l.natAbs : ℝ) ≤ B := by exact_mod_cast hl
  have hp := mode_weight_shift_le p l hl
  have hp' : ((p+l).natAbs : ℝ) ≤ (1+(B : ℝ))*(1+(p.natAbs : ℝ)) := by linarith
  have hNorm (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  calc
    _ ≤ ‖(j.1 : ℂ)*((p+l : ℤ) : ℂ)‖+‖(l : ℂ)*((j.2 : ℂ)-a)‖ := norm_add_le _ _
    _ ≤ (M : ℝ)*((1+B)*(1+(p.natAbs : ℝ)))+(B : ℝ)*(M+a) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, hNorm, hNorm]
      apply add_le_add
      · exact mul_le_mul h1 hp' (by positivity) (by positivity)
      · apply mul_le_mul hB _ (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (by simpa only [Complex.norm_natCast] using add_le_add_left h2 _)
    _ ≤ _ := by
      have h := mul_nonneg (show 0 ≤ (B : ℝ)*(M+a) by positivity) (show (0 : ℝ) ≤ p.natAbs by positivity)
      nlinarith

/-- Quantitative stability of the finite wall convolution. The hypothesis on
each wall term records the loss in (q)-order and the conclusion costs just
one extra power of the elliptic mode. -/
theorem norm_wallModeAction_le (τ : ℂ) (w : Walls) (s : ℚ) (a M : ℕ)
    (c : ℕ → ℤ → ℂ) (weight : ℕ → ℤ → ℝ) (hWeight : ∀ j p, 0 ≤ weight j p)
    {C Cw : ℝ} (hC : 0 ≤ C) (D B : ℕ)
    (hCusp : ∀ j ≤ M, ∀ p : ℤ, ‖c j p‖ ≤ C * (1+(p.natAbs : ℝ))^D * weight j p)
    (hRay : ∀ j ≤ M, (⌊s*j⌋ : ℤ).natAbs ≤ B)
    (hW : ∀ m ≤ M, ∀ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∀ p : ℤ,
        ‖coeff j.1 (wall τ w s) 0‖ * weight j.2 (p+⌊s*j.1⌋) ≤ Cw * weight m p)
    {m : ℕ} (hm : m ≤ M) (p : ℤ) :
    ‖wallModeAction τ w s a c m p‖ ≤
      ((m+1 : ℕ) : ℝ)*(C*Cw*(1+(B : ℝ))^D*((M : ℝ)*(1+B)+B*(M+a))) *
        (1+(p.natAbs : ℝ))^(D+1)*weight m p := by
  let S := Finset.HasAntidiagonal.antidiagonal m
  let K := ((M : ℝ)*(1+B)+B*(M+a))
  let F (i : ℕ × ℕ) : ℂ :=
    let l : ℤ := ⌊s*i.1⌋
    coeff i.1 (wall τ w s) 0 * (((i.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((i.2 : ℂ)-a)) *
      c i.2 (p+l))
  let Z := (C*Cw*(1+(B : ℝ))^D*K)*(1+(p.natAbs : ℝ))^(D+1)*weight m p
  have hK : 0 ≤ K := by positivity
  have hterm (i : ℕ × ℕ) (hi : i ∈ S) : ‖F i‖ ≤ Z := by
    have hI := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    let l : ℤ := ⌊s*i.1⌋
    have hl := hRay i.1 (by omega)
    have hW' := hW m hm i hi p
    have hC' := hCusp i.2 (by omega) (p+l)
    have hMult := wallMode_multiplier_bound p l a hm hI hl
    have hPow := pow_le_pow_left₀ (show 0 ≤ (1+((p+l).natAbs : ℝ)) by positivity)
      (mode_weight_shift_le p l hl) D
    have hAux : ‖c i.2 (p+l)‖ ≤
        C * (((1+(B : ℝ))*(1+(p.natAbs : ℝ)))^D) * weight i.2 (p+l) :=
      hC'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC) (hWeight _ _))
    have hTerm :
        ‖(i.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((i.2 : ℂ)-a)‖ * ‖c i.2 (p+l)‖ ≤
          K*(1+(p.natAbs : ℝ)) *
            (C * (((1+(B : ℝ))*(1+(p.natAbs : ℝ)))^D) * weight i.2 (p+l)) :=
      mul_le_mul hMult hAux (norm_nonneg _) (by positivity)
    change ‖coeff i.1 (wall τ w s) 0 * (((i.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((i.2 : ℂ)-a)) *
      c i.2 (p+l))‖ ≤ _
    simp only [norm_mul]
    refine (mul_le_mul_of_nonneg_left hTerm (norm_nonneg _)).trans ?_
    rw [mul_pow]
    have he : ‖coeff i.1 (wall τ w s) 0‖ *
        (K*(1+(p.natAbs : ℝ)) *
          (C * ((1+(B : ℝ))^D*(1+(p.natAbs : ℝ))^D) * weight i.2 (p+l))) =
        ‖coeff i.1 (wall τ w s) 0‖ * weight i.2 (p+l) *
          (C*(1+(B : ℝ))^D*K*(1+(p.natAbs : ℝ))^(D+1)) := by rw [pow_succ]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_right hW' (by positivity)).trans_eq (by dsimp [Z]; ring)
  change ‖∑ i ∈ S, F i‖ ≤ _
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hcard : S.card = m+1 := Finset.Nat.card_antidiagonal m
  rw [hcard]
  dsimp [Z,K]
  ring_nf
  rfl

/-- The integer mode-order lower bound at a fixed width. The last term
allows a pole bound for the lower wall coordinates proportional to height. -/
def cuspModeOrder (W K a j : ℕ) (p : ℤ) : ℤ :=
  ⌊(W : ℚ)*modeOrderBound a j p⌋-(K : ℤ)*j

private theorem floor_slope_natAbs_le {s : ℚ} (hs₁ : -9/2 ≤ s) (hs₂ : s ≤ 9/2)
    {j M : ℕ} (hj : j ≤ M) : (⌊s*j⌋ : ℤ).natAbs ≤ 9*M+1 := by
  have hJ : (j : ℚ) ≤ M := by exact_mod_cast hj
  have hu := mul_le_mul_of_nonneg_right hs₂ (show (0 : ℚ) ≤ j by positivity)
  have hl := mul_le_mul_of_nonneg_right hs₁ (show (0 : ℚ) ≤ j by positivity)
  have hlt := Int.lt_floor_add_one (s*(j : ℚ))
  have hle := Int.floor_le (s*(j : ℚ))
  have hu' : ⌊s*(j : ℚ)⌋ ≤ ((9*M+1 : ℕ) : ℤ) := by
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    linarith
  have hl' : -(((9*M+1 : ℕ) : ℤ)) ≤ ⌊s*(j : ℚ)⌋ := by
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    linarith
  exact_mod_cast (by rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hl',hu'⟩ :
    ((⌊s*(j : ℚ)⌋ : ℤ).natAbs : ℤ) ≤ (9*M+1 : ℕ))

/-- In the ramified variable the Gaussian exponent of a wall monomial pays
exactly the amount allowed by the mode-order estimate. -/
theorem cuspModeOrder_wall_bound {W : ℕ} (hW : 0 < W) (K a : ℕ)
    {q : ℂ} (hq : q ≠ 0) (hQ : ‖q‖ ≤ 1) (w : Walls) (s : ℚ)
    {Cw : ℝ} (hCw : 0 ≤ Cw) (i j : ℕ) (p : ℤ)
    (hDiv : 0 < i → 18*i ∣ W)
    (hWall : ‖atIndex (w i) ⌊s*i⌋‖ ≤ Cw * ‖q‖^(-(K : ℤ)*i))
    (hs₁ : -9/2 ≤ s) (hs₂ : s ≤ 9/2) :
    ‖coeff i (wall (Periodic.invQParam W q) w s) 0‖ * ‖q‖^(cuspModeOrder W K a j (p+⌊s*i⌋)) ≤
      Cw * ‖q‖^(cuspModeOrder W K a (j+i) p) := by
  have hQpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  let l := ⌊s*i⌋
  by_cases h : 0 < i ∧ ((↑⌊s*i⌋ : ℚ) = s*i)
  · obtain ⟨L,hL⟩ := hDiv h.1
    have hAbs : (|l| : ℚ) ≤ 9*i/2 := by
      rw [show (l : ℚ) = s*i from h.2, abs_le]
      have hI : (0 : ℚ) ≤ i := by positivity
      exact ⟨by linarith [mul_le_mul_of_nonneg_right hs₁ hI],
        by linarith [mul_le_mul_of_nonneg_right hs₂ hI]⟩
    have hShift := floor_modeOrderBound_wall a j i L h.1 (p := p+l) (q := l) hAbs
    rw [add_sub_cancel_right] at hShift
    have hCast : (W : ℚ) = 18*(i : ℚ)*(L : ℚ) := by exact_mod_cast hL
    have hE : cuspModeOrder W K a (j+i) p ≤
        -(K : ℤ)*i - (L : ℤ)*l^2 + cuspModeOrder W K a j (p+l) := by
      unfold cuspModeOrder
      push_cast
      rw [hCast]
      linear_combination hShift
    rw [wall_amplitude_eq_zpow hW hL hq w s h, norm_mul, norm_zpow]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWall (by positivity)) (by positivity)).trans ?_
    calc
      _ = Cw * ‖q‖^ (-(K : ℤ)*i - (L : ℤ)*l^2 + cuspModeOrder W K a j (p+l)) := by
        rw [zpow_add₀ hQpos.ne', zpow_sub₀ hQpos.ne', div_eq_mul_inv, ← zpow_neg]
        dsimp [l]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hQpos hQ hE) hCw
  · simp only [wall, coeff_mk, ite_eq_right h, norm_zero, zero_mul]
    positivity

theorem norm_wallModeAction_cusp_le {W : ℕ} (hW : 0 < W) (K a M : ℕ)
    {q : ℂ} (hq : q ≠ 0) (hQ : ‖q‖ ≤ 1) (w : Walls) {s : ℚ}
    (hs₁ : -9/2 ≤ s) (hs₂ : s ≤ 9/2) (c : ℕ → ℤ → ℂ)
    {C Cw : ℝ} (hC : 0 ≤ C) (hCw : 0 ≤ Cw) (D : ℕ)
    (hCusp : ∀ j ≤ M, ∀ p : ℤ,
      ‖c j p‖ ≤ C*(1+(p.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j p))
    (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hWall : ∀ j ≤ M, ∀ p : ℤ, ‖atIndex (w j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j))
    {m : ℕ} (hm : m ≤ M) (p : ℤ) :
    let B : ℕ := 9*M+1
    ‖wallModeAction (Periodic.invQParam W q) w s a c m p‖ ≤
      ((m+1 : ℕ) : ℝ)*(C*Cw*(1+(B : ℝ))^D*((M : ℝ)*(1+B)+B*(M+a))) *
        (1+(p.natAbs : ℝ))^(D+1)*‖q‖^(cuspModeOrder W K a m p) := by
  intro B
  apply norm_wallModeAction_le _ w s a M c (fun j p ↦ ‖q‖^(cuspModeOrder W K a j p))
    (fun _ _ ↦ by positivity) hC D B hCusp (fun j hj ↦ floor_slope_natAbs_le hs₁ hs₂ hj) _ hm p
  intro m hm j hj p
  have hj' := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have h := cuspModeOrder_wall_bound hW K a hq hQ w s hCw j.1 j.2 p
    (hDiv _ (by omega)) (hWall _ (by omega) _) hs₁ hs₂
  rw [add_comm j.2, hj'] at h
  exact h

/-- The coefficient norm bound for an iterated wall bracket, with initial envelope constant `C` and
wall bound `Cw`. -/
def cuspWallIterateCost (a M D : ℕ) (C Cw : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 =>
    let B : ℝ := ((9*M+1 : ℕ) : ℝ)
    ((M+1 : ℕ) : ℝ)*(cuspWallIterateCost a M D C Cw i * Cw * (1+B)^(D+i) *
      ((M : ℝ)*(1+B)+B*(M+a)))

private theorem cuspWallIterateCost_nonneg (a M D : ℕ) {C Cw : ℝ} (hC : 0 ≤ C) (hCw : 0 ≤ Cw)
    (i : ℕ) : 0 ≤ cuspWallIterateCost a M D C Cw i := by
  induction i with
  | zero => exact hC
  | succ i ih =>
    rw [cuspWallIterateCost]
    positivity

/-- The factorial-weighted bound for the finite exponential of the wall bracket through height `M`.
-/
def cuspWallFlowCost (a M D : ℕ) (C Cw : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (M+1), (i.factorial : ℝ)⁻¹ * cuspWallIterateCost a M D C Cw i

theorem cuspWallFlowCost_nonneg (a M D : ℕ) {C Cw : ℝ} (hC : 0 ≤ C) (hCw : 0 ≤ Cw) :
    0 ≤ cuspWallFlowCost a M D C Cw := by
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity)
    (cuspWallIterateCost_nonneg a M D hC hCw i)

/-- In fixed normal degree only finitely many wall-Hamiltonian iterates
participate. The bound is uniform throughout the punctured cusp disk. -/
theorem norm_flow_cusp_le {W : ℕ} (hW : 0 < W) (K a M : ℕ)
    {q : ℂ} (hq : q ≠ 0) (hQ : ‖q‖ ≤ 1) (w : Walls) {s : ℚ}
    (hs₁ : -9/2 ≤ s) (hs₂ : s ≤ 9/2)
    (hτ : 0 < (Periodic.invQParam W q).im) {U : Series} (eU : Entire U) (pU : PeriodicSeries U)
    {C Cw : ℝ} (hC : 0 ≤ C) (hCw : 0 ≤ Cw) (D : ℕ)
    (hCusp : ∀ j ≤ M, ∀ p : ℤ,
      ‖TauCeti.twistedFourierCoeff 0 (coeff j U) p‖ ≤
        C*(1+(p.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j p))
    (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hWall : ∀ j ≤ M, ∀ p : ℤ, ‖atIndex (w j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j))
    {m : ℕ} (hm : m ≤ M) (p : ℤ) :
    ‖TauCeti.twistedFourierCoeff 0
      (coeff m (flow a (wall (Periodic.invQParam W q) w s) U)) p‖ ≤
      cuspWallFlowCost a M D C Cw * (1+(p.natAbs : ℝ))^(D+M)*‖q‖^(cuspModeOrder W K a m p) := by
  let τ := Periodic.invQParam W q
  let A := wallModeAction τ w s a
  let r (j : ℕ) (p : ℤ) := TauCeti.twistedFourierCoeff 0 (coeff j U) p
  let C' := cuspWallIterateCost a M D C Cw
  have hC' (i : ℕ) : 0 ≤ C' i := cuspWallIterateCost_nonneg a M D hC hCw i
  have hIter (i : ℕ) : ∀ j ≤ M, ∀ p : ℤ,
      ‖(A^[i] r) j p‖ ≤ C' i*(1+(p.natAbs : ℝ))^(D+i)*‖q‖^(cuspModeOrder W K a j p) := by
    induction i with
    | zero => simpa only [C', cuspWallIterateCost, add_zero, Function.iterate_zero, id_eq, r] using hCusp
    | succ i ih =>
      intro j hj p
      rw [Function.iterate_succ_apply']
      have h := norm_wallModeAction_cusp_le hW K a M hq hQ w hs₁ hs₂ (A^[i] r)
        (hC' i) hCw (D+i) ih hDiv hWall hj p
      refine h.trans ?_
      have hJ : ((j+1 : ℕ) : ℝ) ≤ ((M+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj
      have hCi := hC' i
      dsimp [C'] at hCi
      unfold C'
      rw [cuspWallIterateCost]
      simp only [← add_assoc]
      gcongr
  rw [FourierCoeff_flow_wall τ hτ w s a m p eU pU]
  let t (i : ℕ) := (i.factorial : ℂ)⁻¹ * (A^[i] r) m p
  let b (i : ℕ) := (i.factorial : ℝ)⁻¹ *
    (C' i*(1+(p.natAbs : ℝ))^(D+M)*‖q‖^(cuspModeOrder W K a m p))
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (m+1)) : ‖t i‖ ≤ b i := by
    change ‖(i.factorial : ℂ)⁻¹ * (A^[i] r) m p‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (hIter i m hm p).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (hC' i)
    exact pow_le_pow_right₀ (by simp)
      (Nat.add_le_add_left ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hm) D)
  have hsum : ∑ i ∈ Finset.range (m+1), b i ≤ ∑ i ∈ Finset.range (M+1), b i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm))
      (fun i _ _ ↦ by have hCi := hC' i; dsimp [b]; positivity)
  change ‖∑ i ∈ Finset.range (m+1), t i‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hTerm).trans (hsum.trans_eq ?_))
  rw [cuspWallFlowCost, Finset.sum_mul, Finset.sum_mul]
  simp only [b, C', ← mul_assoc]

end DegreeNine
