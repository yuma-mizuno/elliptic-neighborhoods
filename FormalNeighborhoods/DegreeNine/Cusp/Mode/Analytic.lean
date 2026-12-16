module

public import FormalNeighborhoods.DegreeNine.Cusp.PoleBounds

/-!
# Analyticity of polar modes on a punctured cusp disk

Boundary theta modes, deck transport, and the wall action preserve
holomorphic dependence on the ramified cusp coordinate away from the origin.
The statement is made coefficientwise in transverse height and elliptic mode.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Function PowerSeries

/-- Every mode in the stated jet is holomorphic on a common punctured disk. -/
def AnalyticCuspModes (ρ : ℝ) (U : ℂ → Series) (M : ℕ) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ TauCeti.twistedFourierCoeff 0 (coeff j (U q)) p) (cuspDisk ρ)

private theorem differentiableOn_cusp_zpow (ρ : ℝ) (n : ℤ) :
    DifferentiableOn ℂ (fun q : ℂ ↦ q^n) (cuspDisk ρ) :=
  differentiableOn_id.zpow (Or.inl fun _ hq ↦ hq.2)

theorem AnalyticCuspModes.sigma {W a M : ℕ} {ρ : ℝ} (hW : 0 < W) (hρ : ρ ≤ 1) (hDiv : 18*a ∣ W)
    (i : Fin (9*a)) : AnalyticCuspModes ρ (fun q ↦ C (cuspSigma W a i q)) M := by
  intro j hj p
  obtain ⟨L,hL⟩ := hDiv
  cases j with
  | zero =>
    by_cases hp : p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ)
    · apply (differentiableOn_cusp_zpow ρ ((L : ℤ)*p^2)).congr
      intro q hq
      rw [coeff_zero_C, cuspSigma_fourier_mode hW hL i p hq.2 (invQParam_im_pos_on_disk hW hρ hq), ite_eq_left hp]
    · apply (differentiableOn_const (c := (0 : ℂ))).congr
      intro q hq
      rw [coeff_zero_C, cuspSigma_fourier_mode hW hL i p hq.2 (invQParam_im_pos_on_disk hW hρ hq), ite_eq_right hp]
  | succ j =>
    apply (differentiableOn_const (c := (0 : ℂ))).congr
    intro q hq
    simp only [coeff_C_of_ne_zero (Nat.succ_ne_zero j), TauCeti.twistedFourierCoeff_eq_integral,
      Pi.zero_apply, mul_zero, intervalIntegral.integral_zero]

theorem AnalyticCuspModes.replace {ρ : ℝ} {M n : ℕ} {U : ℂ → Series} {G : ℂ → ℂ → ℂ}
    (hU : AnalyticCuspModes ρ U M)
    (hG : ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ TauCeti.twistedFourierCoeff 0 (G q) p) (cuspDisk ρ)) :
    AnalyticCuspModes ρ (fun q ↦ PowerSeries.mk fun j ↦ if j = n then G q else coeff j (U q)) M := by
  intro j hj p
  by_cases he : j = n
  · simpa only [coeff_mk, ite_eq_left he] using hG p
  · simpa only [coeff_mk, ite_eq_right he] using hU j hj p

theorem AnalyticCuspModes.sub {ρ : ℝ} {M : ℕ} {U V : ℂ → Series} (hU : AnalyticCuspModes ρ U M)
    (hV : AnalyticCuspModes ρ V M) (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ Entire (V q)) :
    AnalyticCuspModes ρ (fun q ↦ U q - V q) M := by
  intro j hj p
  apply ((hU j hj p).sub (hV j hj p)).congr
  intro q hq
  change TauCeti.twistedFourierCoeff 0 (coeff j (U q - V q)) p = _
  rw [map_sub, FourierCoeff_sub ((hE q hq).1.continuous j) ((hE q hq).2.continuous j)]
  rfl

private theorem differentiableOn_wall_amplitude (W : ℕ) (hW : 0 < W) {ρ : ℝ}
    {w : ℂ → Walls} (s : ℚ) (j : ℕ) (hDiv : 0 < j → 18*j ∣ W)
    (hWall : DifferentiableOn ℂ (fun q ↦ atIndex (w q j) ⌊s*j⌋) (cuspDisk ρ)) :
    DifferentiableOn ℂ (fun q ↦ coeff j (wall (Periodic.invQParam W q) (w q) s) 0) (cuspDisk ρ) := by
  by_cases h : 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j)
  · obtain ⟨L,hL⟩ := hDiv h.1
    exact (hWall.mul (differentiableOn_cusp_zpow ρ (-(L : ℤ)*⌊s*j⌋^2))).congr
      (fun q hq ↦ wall_amplitude_eq_zpow hW hL hq.2 (w q) s h)
  · apply (differentiableOn_const (c := (0 : ℂ))).congr
    intro q hq
    simp only [wall, coeff_mk, ite_eq_right h]

private theorem differentiableOn_wallModeAction (W : ℕ) {ρ : ℝ} {w : ℂ → Walls} (s : ℚ) (a M : ℕ)
    {C : ℂ → ℕ → ℤ → ℂ}
    (hW : ∀ j ≤ M, DifferentiableOn ℂ (fun q ↦ coeff j (wall (Periodic.invQParam W q) (w q) s) 0) (cuspDisk ρ))
    (hC : ∀ j ≤ M, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ C q j p) (cuspDisk ρ))
    (m : ℕ) (hm : m ≤ M) (p : ℤ) :
    DifferentiableOn ℂ (fun q ↦ wallModeAction (Periodic.invQParam W q) (w q) s a (C q) m p) (cuspDisk ρ) := by
  unfold wallModeAction
  apply DifferentiableOn.fun_sum
  intro j hj
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  exact (hW j.1 (by omega)).mul ((hC j.2 (by omega) _).const_mul _)

theorem AnalyticCuspModes.flow_wall {W : ℕ} (hW : 0 < W) {ρ : ℝ} (hρ : ρ ≤ 1)
    {w : ℂ → Walls} (s : ℚ) (a M : ℕ) {U : ℂ → Series} (hU : AnalyticCuspModes ρ U M)
    (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q))
    (hw : ∀ j ≤ M, DifferentiableOn ℂ (fun q ↦ coeff j (wall (Periodic.invQParam W q) (w q) s) 0) (cuspDisk ρ)) :
    AnalyticCuspModes ρ (fun q ↦ flow a (wall (Periodic.invQParam W q) (w q) s) (U q)) M := by
  let C (q : ℂ) (j : ℕ) (p : ℤ) := TauCeti.twistedFourierCoeff 0 (coeff j (U q)) p
  let A (q : ℂ) := wallModeAction (Periodic.invQParam W q) (w q) s a
  have hIter (i : ℕ) : ∀ j ≤ M, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ ((A q)^[i] (C q)) j p) (cuspDisk ρ) := by
    induction i with
    | zero => exact hU
    | succ i ih =>
      intro j hj p
      simp only [Function.iterate_succ_apply']
      exact differentiableOn_wallModeAction W s a M hw ih j hj p
  intro j hj p
  let T (i : ℕ) (q : ℂ) := (i.factorial : ℂ)⁻¹ * ((A q)^[i] (C q)) j p
  have hT (i : ℕ) : DifferentiableOn ℂ (T i) (cuspDisk ρ) := (hIter i j hj p).const_mul _
  have hSum : DifferentiableOn ℂ (fun q ↦ ∑ i ∈ Finset.range (j+1), T i q) (cuspDisk ρ) :=
    DifferentiableOn.fun_sum (fun i _ ↦ hT i)
  apply hSum.congr
  intro q hq
  exact FourierCoeff_flow_wall (Periodic.invQParam W q) (invQParam_im_pos_on_disk hW hρ hq) (w q) s a j p
    (hE q hq).1 (hE q hq).2

theorem AnalyticCuspModes.deck {W : ℕ} (hW : 0 < W) (hdiv : 2 ∣ W) {ρ : ℝ} (hρ : ρ ≤ 1)
    (a M : ℕ) {U : ℂ → Series} (hU : AnalyticCuspModes ρ U M)
    (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q)) :
    AnalyticCuspModes ρ (fun q ↦ bareDeckStep (Periodic.invQParam W q) a (U q)) M := by
  intro j hj p
  obtain ⟨L,hL⟩ := hdiv
  apply ((differentiableOn_cusp_zpow ρ ((L : ℤ)*(2*p+9*((j : ℤ)-a)))).mul
    (hU j hj (p+9*((j : ℤ)-a)))).congr
  intro q hq
  exact FourierCoeff_bareDeckStep hW hL a j p (hE q hq).1 (hE q hq).2
    (invQParam_im_pos_on_disk hW hρ hq) hq.2

theorem AnalyticCuspModes.step {W : ℕ} (hW : 0 < W) (hdiv : 2 ∣ W) {ρ : ℝ} (hρ : ρ ≤ 1)
    {w : ℂ → Walls} (a M N : ℕ) {U : ℂ → Series} (hU : AnalyticCuspModes ρ U M)
    (hE : ∀ q ∈ cuspDisk ρ, Entire (U q) ∧ PeriodicSeries (U q))
    (hw : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hWall : ∀ j ≤ M, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ atIndex (w q j) p) (cuspDisk ρ)) :
    AnalyticCuspModes ρ (fun q ↦ step (Periodic.invQParam W q) (w q) a N (U q)) M := by
  let V (q : ℂ) := bareDeckStep (Periodic.invQParam W q) a (U q)
  let fold (ss : List ℚ) (q : ℂ) := ss.foldr
    (fun s ↦ flow a (wall (Periodic.invQParam W q) (w q) s)) (V q)
  have hh (ss : List ℚ) : AnalyticCuspModes ρ (fold ss) M ∧
      ∀ q ∈ cuspDisk ρ, Entire (fold ss q) ∧ PeriodicSeries (fold ss q) := by
    induction ss with
    | nil =>
      refine ⟨hU.deck hW hdiv hρ a M hE, fun q hq ↦ ?_⟩
      let τ := Periodic.invQParam W q
      let d := data τ (invQParam_im_pos_on_disk hW hρ hq)
      change Entire (deckNumerator d a (U q)) ∧ PeriodicSeries (poleStandardStep (d := d) (w q) [] a (U q))
      exact ⟨(hE q hq).1.deckNumerator (d := d) a, (hE q hq).2.poleStandardStep (d := d) (w q) [] a⟩
    | cons s ss ih =>
      refine ⟨ih.1.flow_wall hW hρ s a M ih.2
        (fun j hj ↦ differentiableOn_wall_amplitude W hW s j (hw j hj) (hWall j hj _)), fun q hq ↦ ?_⟩
      let τ := Periodic.invQParam W q
      have ht := invQParam_im_pos_on_disk hW hρ hq
      change Entire (flow a (wall τ (w q) s) (fold ss q)) ∧ PeriodicSeries (flow a (wall τ (w q) s) (fold ss q))
      rw [flow_eq, wall_eq τ ht]
      exact ⟨(entire_wall (d := data τ ht) (w q) s).poleFlow (ih.2 q hq).1 a,
        (periodic_wall (d := data τ ht) (w q) s).poleFlow (ih.2 q hq).2 a⟩
  exact (hh (slopes N)).1

private theorem differentiableOn_backwardsSum {F : ℤ → ℂ → ℂ} {ρ : ℝ}
    (hF : ∀ j, DifferentiableOn ℂ (F j) (cuspDisk ρ)) (p : ℤ) :
    DifferentiableOn ℂ (fun q ↦ backwardsSum (fun j ↦ F j q) p) (cuspDisk ρ) := by
  cases p with
  | ofNat n =>
    change DifferentiableOn ℂ (fun q ↦ -(∑ i ∈ Finset.range n, F (i : ℤ) q)) (cuspDisk ρ)
    have hS : DifferentiableOn ℂ (fun q ↦ ∑ i ∈ Finset.range n, F (i : ℤ) q) (cuspDisk ρ) :=
      DifferentiableOn.fun_sum (fun i _ ↦ hF i)
    exact hS.neg
  | negSucc n =>
    change DifferentiableOn ℂ (fun q ↦ ∑ i ∈ Finset.range (n+1), F (-(i : ℤ)-1) q) (cuspDisk ρ)
    exact DifferentiableOn.fun_sum (fun i _ ↦ hF _)

private theorem differentiableOn_positiveLaurentCoeff {R : ℤ → ℂ → ℂ} {ρ : ℝ}
    (hR : ∀ p, DifferentiableOn ℂ (R p) (cuspDisk ρ)) (n b : ℕ) [NeZero (n*b)] (L : ℕ) (hL : 0 < L)
    (p : ℤ) : DifferentiableOn ℂ (fun q ↦ positiveLaurentCoeff n b (Periodic.invQParam (2*n*b*L : ℕ) q)
      (fun j ↦ R j q) p) (cuspDisk ρ) := by
  let e := Int.divModEquiv (n*b)
  let w (j : ℤ) (q : ℂ) := q ^ ((L : ℤ)*j^2)
  let r (i : Fin (n*b)) (j : ℤ) (q : ℂ) := R (residueIndex (n*b) i j) q / w (residueIndex (n*b) i j) q
  have hdw (j : ℤ) : DifferentiableOn ℂ (w j) (cuspDisk ρ) := differentiableOn_cusp_zpow ρ _
  have hdr (i : Fin (n*b)) (j : ℤ) : DifferentiableOn ℂ (r i j) (cuspDisk ρ) :=
    (hR _).div (hdw _) (fun q hq ↦ zpow_ne_zero _ hq.2)
  apply ((hdw p).mul (differentiableOn_backwardsSum (hdr (e p).2) (e p).1)).congr
  intro q hq
  simp only [positiveLaurentCoeff, gaussianWeight_invQParam n b (Nat.pos_of_ne_zero (NeZero.ne _)) L hL hq.2,
    w, r, e, Pi.mul_apply]

private theorem differentiableOn_zeroLaurentCoeff {R : ℤ → ℂ → ℂ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hR : ∀ p, DifferentiableOn ℂ (R p) (cuspDisk ρ)) (W : ℕ) (hW : 0 < W) (p : ℤ) :
    DifferentiableOn ℂ (fun q ↦ zeroLaurentCoeff (Periodic.invQParam W q) (fun j ↦ R j q) p) (cuspDisk ρ) := by
  by_cases hp : p = 0
  · simpa only [zeroLaurentCoeff, hp, Int.cast_zero, mul_zero, Complex.exp_zero, sub_self, div_zero] using
      (differentiableOn_const (0 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ ↦ (0 : ℂ)) (cuspDisk ρ))
  · have hD : DifferentiableOn ℂ (fun q : ℂ ↦ 1-q^(-(W : ℤ)*p)) (cuspDisk ρ) :=
      DifferentiableOn.sub (differentiableOn_const (1 : ℂ)) (differentiableOn_cusp_zpow ρ _)
    have hD0 (q : ℂ) (hq : q ∈ cuspDisk ρ) : 1-q^(-(W : ℤ)*p) ≠ 0 := by
      intro he
      have hN : ‖q‖ < 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).trans_le hρ
      have hWz : (W : ℤ) ≠ 0 := by exact_mod_cast hW.ne'
      have hm : -(W : ℤ)*p ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hWz) hp
      have hn := congrArg norm (sub_eq_zero.mp he)
      rw [norm_one, norm_zpow, eq_comm, zpow_eq_one_iff_right₀ (norm_nonneg q) hN.ne] at hn
      exact hm hn
    apply ((hR p).div hD hD0).congr
    intro q hq
    rw [zeroLaurentCoeff, Pi.div_apply, ← invQParam_exp_rat W hW hq.2]
    have hW' : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
    congr 3
    push_cast
    field_simp

theorem differentiableOn_cuspPoleCorrection {W : ℕ} (hW : 0 < W) {ρ : ℝ} (hρ : ρ ≤ 1) (b : ℕ)
    (hdiv : 0 < b → 18*b ∣ W) {R : ℂ → ℂ → ℂ}
    (hR : ∀ p, DifferentiableOn ℂ (fun q ↦ periodicLaurentCoeff (R q) p) (cuspDisk ρ))
    (hE : ∀ q ∈ cuspDisk ρ, Differentiable ℂ (R q) ∧ Periodic (R q) 1) (p : ℤ) :
    DifferentiableOn ℂ (fun q ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R q) p) (cuspDisk ρ) := by
  by_cases hb : 0 < b
  · have : NeZero (9*b) := ⟨(by omega : 9*b ≠ 0)⟩
    obtain ⟨L,hL⟩ := hdiv hb
    have hPos : 0 < L := by
      by_contra! h
      have hzero : L = 0 := by omega
      rw [hzero, mul_zero] at hL
      exact hW.ne' hL
    have h := differentiableOn_positiveLaurentCoeff hR 9 b L hPos (-p)
    rw [show 2*9*b*L = W by rw [hL]] at h
    apply h.congr
    intro q hq
    rw [cuspPoleCorrection_pos W b hb R q, FourierCoeff_laurentSum
      (positive_correction_summable (invQParam_im_pos_on_disk hW hρ hq) hb
        (periodicLaurentCoeff_summable (hE q hq).1 (hE q hq).2))]
  · apply (differentiableOn_zeroLaurentCoeff hρ hR W hW (-p)).congr
    intro q hq
    rw [cuspPoleCorrection_nonpos W b hb R q, FourierCoeff_laurentSum
      (zero_correction_summable (invQParam_im_pos_on_disk hW hρ hq)
        (periodicLaurentCoeff_summable (hE q hq).1 (hE q hq).2))]

end DegreeNine
