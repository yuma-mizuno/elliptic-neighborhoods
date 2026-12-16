module

public import FormalNeighborhoods.DegreeNine.Cusp.Wall.Bounds
public import FormalNeighborhoods.DegreeNine.Cusp.Polar.Modes

/-!
# Mode envelopes for deck-corrected polar jets

These envelopes bound Fourier modes by a prescribed power of the cusp
coordinate. They record the losses from wall shifts and the gains from the
Gaussian deck action.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Function PowerSeries

/-- The punctured disk of radius `ρ` in the cusp coordinate. -/
abbrev cuspDisk (ρ : ℝ) : Set ℂ := Metric.ball 0 ρ \ {0}

theorem invQParam_im_pos_on_disk {W : ℕ} (hW : 0 < W) {ρ : ℝ} (hρ : ρ ≤ 1) {q : ℂ}
    (hq : q ∈ cuspDisk ρ) : 0 < (Periodic.invQParam W q).im :=
  Periodic.im_invQParam_pos_of_norm_lt_one (by exact_mod_cast hW)
    ((by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).trans_le hρ) hq.2

/-- Polynomial growth in the elliptic mode after factoring out the
quadratic \(q\)-order bound in a fixed normal coefficient. -/
def CuspModeEnvelope (W K a j : ℕ) (ρ : ℝ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ q ∈ cuspDisk ρ, ∀ p : ℤ,
    ‖TauCeti.twistedFourierCoeff 0 (F q) p‖ ≤ C*(1+(p.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j p)

/-- The envelope with one common pair of constants for all coefficients of
the specified range of normal degrees. -/
def CuspPoleEnvelope (W K a M : ℕ) (ρ : ℝ) (U : ℂ → Series) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ q ∈ cuspDisk ρ, ∀ j ≤ M, ∀ p : ℤ,
    ‖TauCeti.twistedFourierCoeff 0 (coeff j (U q)) p‖ ≤
      C*(1+(p.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j p)

theorem CuspPoleEnvelope.mode {W K a M : ℕ} {ρ : ℝ} {U : ℂ → Series}
    (h : CuspPoleEnvelope W K a M ρ U) {j : ℕ} (hj : j ≤ M) :
    CuspModeEnvelope W K a j ρ (fun q ↦ coeff j (U q)) := by
  obtain ⟨C,D,hC,hU⟩ := h
  exact ⟨C,D,hC,fun q hq p ↦ hU q hq j hj p⟩

theorem cuspModeOrder_zero {W K a L : ℕ} (ha : 0 < a) (hL : W = 18*a*L) (p : ℤ) :
    cuspModeOrder W K a 0 p = (L : ℤ)*p^2 := by
  have hW : (W : ℚ) = 18*(a : ℚ)*L := by exact_mod_cast hL
  unfold cuspModeOrder modeOrderBound translatedSquare
  simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, max_eq_left (abs_nonneg (p : ℚ))]
  rw [hW, sq_abs]
  have hcast : 18*(a : ℚ)*L*((p : ℚ)^2/(18*a)) = (((L : ℤ)*p^2 : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [hcast, Int.floor_intCast]

theorem CuspPoleEnvelope.sigma {W K a M : ℕ} {ρ : ℝ}
    (hW : 0 < W) (hρ : ρ ≤ 1) (hdiv : 18*a ∣ W) (i : Fin (9*a)) :
    CuspPoleEnvelope W K a M ρ (fun q ↦ C (cuspSigma W a i q)) := by
  have ha : 0 < a := by have := i.isLt; omega
  obtain ⟨L,hL⟩ := hdiv
  refine ⟨1,0,zero_le_one,fun q hq j _ p ↦ ?_⟩
  cases j with
  | zero =>
    rw [coeff_zero_C, cuspSigma_fourier_mode hW hL i p hq.2 (invQParam_im_pos_on_disk hW hρ hq),
      cuspModeOrder_zero ha hL]
    split_ifs
    · simp [norm_zpow]
    · simp only [norm_zero]
      positivity
  | succ j =>
    rw [coeff_C_of_ne_zero (Nat.succ_ne_zero j)]
    rw [TauCeti.twistedFourierCoeff_eq_integral]
    simp only [Pi.zero_apply, mul_zero, intervalIntegral.integral_zero, norm_zero]
    positivity

private theorem cuspModeOrder_neg (W K a j : ℕ) (p : ℤ) :
    cuspModeOrder W K a j (-p) = cuspModeOrder W K a j p := by
  simp only [cuspModeOrder, modeOrderBound, translatedSquare, Int.cast_neg, abs_neg]

private theorem cuspModeOrder_positiveDeck {W a j b L : ℕ} (hb : 0 < b) (hba : b ≤ a)
    (hLW : W = 18*b*L) (K : ℕ) {p q : ℤ} (hq : q.natAbs ≤ p.natAbs) :
    cuspModeOrder W K a j p ≤ cuspModeOrder W K a j q+(L : ℤ)*(p^2-q^2) := by
  have h := floor_modeOrderBound_positiveDeck a j b L hb hba hq
  unfold cuspModeOrder
  have hWc : (W : ℚ) = 18*(b : ℚ)*L := by exact_mod_cast hLW
  rw [hWc]
  linarith

theorem CuspModeEnvelope.poleCorrection {W K a j : ℕ} {ρ : ℝ} {R : ℂ → ℂ → ℂ}
    (hW : 0 < W) (hρ : ρ < 1) (hj : j ≤ a)
    (hDiv : 0 < a-j → 18*(a-j) ∣ W)
    (hR : CuspModeEnvelope W K a j ρ R)
    (hE : ∀ q ∈ cuspDisk ρ, Differentiable ℂ (R q) ∧ Periodic (R q) 1) :
    CuspModeEnvelope W K a j ρ (fun q ↦ cuspPoleCorrection W (a-j) R q) := by
  obtain ⟨C,D,hC,hB⟩ := hR
  let b := a-j
  have hp (q : ℂ) (hq : q ∈ cuspDisk ρ) (r : ℤ) :
      ‖periodicLaurentCoeff (R q) r‖ ≤ C*(1+(r.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j r) := by
    rw [← neg_neg r, positive_mode_eq_twistedFourierCoeff (hE q hq).2]
    simpa only [Int.natAbs_neg, cuspModeOrder_neg] using hB q hq (-r)
  by_cases hb : 0 < b
  · have : NeZero (9*b) := ⟨by omega⟩
    obtain ⟨L,hL⟩ := hDiv hb
    have hL' : 0 < L := by
      by_contra! h
      have hN : L = 0 := by omega
      rw [hN,mul_zero] at hL
      exact hW.ne' hL
    refine ⟨C,D+1,hC,fun q hq p ↦ ?_⟩
    have hτ := invQParam_im_pos_on_disk hW hρ.le hq
    have hE' := hE q hq
    have hzc : ‖q‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).le.trans hρ.le
    change ‖TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p‖ ≤ _
    rw [cuspPoleCorrection_pos W b hb R q, FourierCoeff_laurentSum
      (positive_correction_summable hτ hb (periodicLaurentCoeff_summable hE'.1 hE'.2))]
    have hWc : W = 2*9*b*L := hL
    rw [hWc]
    let order := cuspModeOrder W K a j
    have hs : ∀ r : ℤ, r.natAbs ≤ (-p).natAbs →
        ‖periodicLaurentCoeff (R q) r‖ ≤ C*(1+((-p).natAbs : ℝ))^D * ‖q‖^(order r) := by
      intro r hr
      refine (hp q hq r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_left hr 1) D) hC
    have hEorder : ∀ p r : ℤ, r.natAbs ≤ p.natAbs → order p ≤ order r + (L : ℤ)*(p^2-r^2) :=
      fun _ _ h ↦ cuspModeOrder_positiveDeck hb (by omega) hL K h
    have hn := norm_positiveLaurentCoeff_invQParam_le (n := 9) (b := b) (by omega) L hL' hq.2 hzc
      (show 0 ≤ C*(1+((-p).natAbs : ℝ))^D by positivity)
      (periodicLaurentCoeff (R q)) order (-p) hs hEorder
    apply hn.trans
    dsimp [order]
    rw [← hWc, cuspModeOrder_neg, Int.natAbs_neg, pow_succ]
    have ht : (p.natAbs : ℝ) ≤ 1+(p.natAbs : ℝ) := by linarith
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left ht (show 0 ≤ C*(1+(p.natAbs : ℝ))^D*‖q‖^(cuspModeOrder W K a j p) by positivity)
  · refine ⟨(1-ρ)⁻¹*C,D,by positivity,fun q hq p ↦ ?_⟩
    have hτ := invQParam_im_pos_on_disk hW hρ.le hq
    have hE' := hE q hq
    have hzc : ‖q‖ ≤ ρ := (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).le
    change ‖TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p‖ ≤ _
    rw [cuspPoleCorrection_nonpos W b hb R q, FourierCoeff_laurentSum
      (zero_correction_summable hτ (periodicLaurentCoeff_summable hE'.1 hE'.2))]
    have hZ := norm_zeroLaurentCoeff_invQParam_le W hW hq.2 hzc hρ (periodicLaurentCoeff (R q)) (-p)
    refine hZ.trans ((mul_le_mul_of_nonneg_left (hp q hq (-p)) (by positivity)).trans_eq ?_)
    rw [cuspModeOrder_neg, Int.natAbs_neg]
    ring

theorem CuspModeEnvelope.sub {W K a j : ℕ} {ρ : ℝ} {F G : ℂ → ℂ → ℂ}
    (hF : CuspModeEnvelope W K a j ρ F) (hG : CuspModeEnvelope W K a j ρ G)
    (hE : ∀ q ∈ cuspDisk ρ, Continuous (F q) ∧ Continuous (G q)) :
    CuspModeEnvelope W K a j ρ (fun q ↦ F q-G q) := by
  obtain ⟨C,D,hC,hF⟩ := hF
  obtain ⟨A,B,hA,hG⟩ := hG
  refine ⟨C+A,max D B,by positivity,fun q hq p ↦ ?_⟩
  change ‖TauCeti.twistedFourierCoeff 0 (F q-G q) p‖ ≤ _
  rw [FourierCoeff_sub (hE q hq).1 (hE q hq).2]
  have hD' : (1+(p.natAbs : ℝ))^D ≤ (1+(p.natAbs : ℝ))^(max D B) :=
    pow_le_pow_right₀ (by simp) (le_max_left _ _)
  have hB' : (1+(p.natAbs : ℝ))^B ≤ (1+(p.natAbs : ℝ))^(max D B) :=
    pow_le_pow_right₀ (by simp) (le_max_right _ _)
  refine (norm_sub_le _ _).trans ((add_le_add (hF q hq p) (hG q hq p)).trans ?_)
  rw [add_mul, ← add_mul (C * _) (A * _)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left hD' hC) (mul_le_mul_of_nonneg_left hB' hA)

theorem CuspPoleEnvelope.replace {W K a M n : ℕ} {ρ : ℝ} {U : ℂ → Series} {G : ℂ → ℂ → ℂ}
    (hU : CuspPoleEnvelope W K a M ρ U) (hG : CuspModeEnvelope W K a n ρ G) :
    CuspPoleEnvelope W K a M ρ (fun q ↦ PowerSeries.mk fun j ↦ if j = n then G q else coeff j (U q)) := by
  obtain ⟨C,D,hC,hU⟩ := hU
  obtain ⟨A,B,hA,hG⟩ := hG
  refine ⟨C+A,max D B,by positivity,fun q hq j hj p ↦ ?_⟩
  rw [coeff_mk]
  split_ifs with he
  · subst j
    refine (hG q hq p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by simp) (le_max_right _ _)) (by positivity)
      (by positivity)
  · refine (hU q hq j hj p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by simp) (le_max_left _ _)) (by positivity)
      (by positivity)

theorem CuspPoleEnvelope.flow_wall {W K a M : ℕ} {ρ : ℝ} (hW : 0 < W) (hρ : ρ ≤ 1)
    {U : ℂ → Series} (hU : CuspPoleEnvelope W K a M ρ U)
    (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q))
    {w : ℂ → Walls} {s : ℚ} (hs₁ : -9/2 ≤ s) (hs₂ : s ≤ 9/2)
    (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWall : ∀ q ∈ cuspDisk ρ, ∀ j ≤ M, ∀ p : ℤ, ‖atIndex (w q j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j)) :
    CuspPoleEnvelope W K a M ρ (fun q ↦ flow a (wall (Periodic.invQParam W q) (w q) s) (U q)) := by
  obtain ⟨C,D,hC,hBounds⟩ := hU
  refine ⟨cuspWallFlowCost a M D C Cw,D+M,cuspWallFlowCost_nonneg a M D hC hCw,fun q hq j hj p ↦ ?_⟩
  have hQ : ‖q‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).le.trans hρ
  exact norm_flow_cusp_le hW K a M hq.2 hQ (w q) hs₁ hs₂ (invQParam_im_pos_on_disk hW hρ hq)
    (hE q hq).1 (hE q hq).2 hC hCw D (hBounds q hq) hDiv (hWall q hq) hj p

theorem CuspPoleEnvelope.step_of_deck {W K a M : ℕ} {ρ : ℝ} (hW : 0 < W) (hρ : ρ ≤ 1)
    {U : ℂ → Series}
    (hU : CuspPoleEnvelope W K a M ρ (fun q ↦ bareDeckStep (Periodic.invQParam W q) a (U q)))
    (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q))
    {w : ℂ → Walls} (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWall : ∀ q ∈ cuspDisk ρ, ∀ j ≤ M, ∀ p : ℤ, ‖atIndex (w q j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j))
    (N : ℕ) :
    CuspPoleEnvelope W K a M ρ (fun q ↦ step (Periodic.invQParam W q) (w q) a N (U q)) := by
  let V (q : ℂ) := bareDeckStep (Periodic.invQParam W q) a (U q)
  let fold (ss : List ℚ) (q : ℂ) :=
    ss.foldr (fun s ↦ flow a (wall (Periodic.invQParam W q) (w q) s)) (V q)
  have hFold (ss : List ℚ) (hS : ∀ s ∈ ss, -9/2 ≤ s ∧ s ≤ 9/2) :
      CuspPoleEnvelope W K a M ρ (fold ss) ∧
      ∀ q ∈ cuspDisk ρ, Entire (fold ss q) ∧ PeriodicSeries (fold ss q) := by
    induction ss with
    | nil =>
      refine ⟨hU, fun q hq ↦ ?_⟩
      let τ := Periodic.invQParam W q
      let d := data τ (invQParam_im_pos_on_disk hW hρ hq)
      change Entire (deckNumerator d a (U q)) ∧ PeriodicSeries (poleStandardStep (d := d) (w q) [] a (U q))
      exact ⟨(hE q hq).1.deckNumerator (d := d) a, (hE q hq).2.poleStandardStep (d := d) (w q) [] a⟩
    | cons s ss ih =>
      obtain ⟨hY, hYe⟩ := ih (fun r hr ↦ hS r (List.mem_cons_of_mem _ hr))
      have hs := hS s (List.mem_cons_self ..)
      refine ⟨hY.flow_wall hW hρ hYe hs.1 hs.2 hDiv Cw hCw hWall, fun q hq ↦ ?_⟩
      let τ := Periodic.invQParam W q
      have ht := invQParam_im_pos_on_disk hW hρ hq
      change Entire (flow a (wall τ (w q) s) (fold ss q)) ∧ PeriodicSeries (flow a (wall τ (w q) s) (fold ss q))
      rw [flow_eq, wall_eq τ ht]
      exact ⟨(entire_wall (d := data τ ht) (w q) s).poleFlow (hYe q hq).1 a,
        (periodic_wall (d := data τ ht) (w q) s).poleFlow (hYe q hq).2 a⟩
  apply (hFold (slopes N) ?_).1
  intro s hs
  unfold slopes at hs
  simp only [Finset.mem_sort, Finset.mem_filter] at hs
  exact ⟨hs.2.1.le, hs.2.2⟩

end DegreeNine
