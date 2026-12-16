module

public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Sum

/-!
# Rationality of the Fourier modes of polar lifts

Theta modes, Fourier convolutions, and Gaussian wall amplitudes are compared
in the ramified cusp coordinate. The formulas show that pole corrections
and the ordered wall product preserve rational cusp germs mode by mode.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods FormalNeighborhoods.LaurentDifference PowerSeries Function Filter
open scoped Topology

/-- Every Fourier mode through the stated normal degree is a rational
meromorphic germ in the cusp variable. -/
def RationalModes (U : ℂ → Series) (M : ℕ) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (coeff j (U z)) p)

theorem wall_amplitude_eq_zpow {W L j : ℕ} (hW : 0 < W) (hL : W = 18*j*L)
    {z : ℂ} (hz : z ≠ 0) (w : Walls) (s : ℚ) (h : 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j)) :
    coeff j (wall (Periodic.invQParam W z) w s) 0 = atIndex (w j) ⌊s*j⌋ * z^(-(L : ℤ)*⌊s*j⌋^2) := by
  have hWc : (W : ℂ) = 18*(j : ℂ)*(L : ℂ) := by exact_mod_cast hL
  have hL' : (L : ℂ) ≠ 0 := by
    intro hz'
    have hN : L = 0 := by exact_mod_cast hz'
    rw [hN, mul_zero] at hL
    exact hW.ne' hL
  have hj' : (j : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  rw [wall, coeff_mk, ite_eq_left h, ← invQParam_exp_rat W hW hz, Periodic.qParam]
  congr 2
  simp only [mul_zero, add_zero, Complex.ofReal_one, div_one, kappa]
  push_cast
  rw [hWc]
  field_simp

theorem rationalCusp_wall_amplitude (W : ℕ) (hW : 0 < W) {w : ℂ → Walls} (s : ℚ) (j : ℕ)
    (hdiv : 0 < j → 18*j ∣ W)
    (hr : RationalCusp (fun z ↦ atIndex (w z j) ⌊s*j⌋)) :
    RationalCusp (fun z ↦ coeff j (wall (Periodic.invQParam W z) (w z) s) 0) := by
  by_cases h : 0 < j ∧ ((↑⌊s*j⌋ : ℚ) = s*j)
  · obtain ⟨L, hL⟩ := hdiv h.1
    apply (hr.mul (RationalCusp.coordinate_zpow (-(L : ℤ)*⌊s*j⌋^2))).congr
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    exact (wall_amplitude_eq_zpow hW hL hz (w z) s h).symm
  · apply (RationalCusp.const 0).congr
    exact Eventually.of_forall fun z ↦ by
      change ((0 : ℚ) : ℂ) = coeff j (wall (Periodic.invQParam W z) (w z) s) 0
      simp only [wall, coeff_mk, ite_eq_right h, Rat.cast_zero]

private theorem rationalCusp_wallModeAction (W : ℕ) {w : ℂ → Walls} (s : ℚ) (a M : ℕ)
    {C : ℂ → ℕ → ℤ → ℂ}
    (hW : ∀ j ≤ M, RationalCusp (fun z ↦ coeff j (wall (Periodic.invQParam W z) (w z) s) 0))
    (hC : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun z ↦ C z j p))
    (m : ℕ) (hm : m ≤ M) (p : ℤ) :
    RationalCusp (fun z ↦ wallModeAction (Periodic.invQParam W z) (w z) s a (C z) m p) := by
  let F (i : ℕ × ℕ) (z : ℂ) :=
    let l : ℤ := ⌊s*i.1⌋
    let c := coeff i.1 (wall (Periodic.invQParam W z) (w z) s) 0
    c * (((i.1 : ℂ)*((p+l : ℤ) : ℂ)+(l : ℂ)*((i.2 : ℂ)-a)) * C z i.2 (p+l))
  have hF (i : ℕ × ℕ) (hi : i ∈ Finset.HasAntidiagonal.antidiagonal m) : RationalCusp (F i) := by
    have hi' := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    let l : ℤ := ⌊s*i.1⌋
    let q : ℤ := (i.1 : ℤ)*(p+l)+l*((i.2 : ℤ)-a)
    have hprod := (hW i.1 (by omega)).mul (((RationalCusp.const (q : ℚ)).mul (hC i.2 (by omega) (p+l))))
    convert hprod using 1
    funext z
    dsimp [F,q]
    push_cast
    rfl
  convert RationalCusp.finset_sum (Finset.HasAntidiagonal.antidiagonal m) hF using 1
  funext z
  simp only [wallModeAction, Finset.sum_apply, F]

theorem eventually_invQParam_positive {W : ℕ} (hW : 0 < W) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 < (Periodic.invQParam W z).im := by
  have hBall : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 1 := Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [hBall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz0
  refine Periodic.im_invQParam_pos_of_norm_lt_one (by exact_mod_cast hW) ?_ hz0
  simpa only [Metric.mem_ball, dist_zero_right] using hz

/-- The finite exponential recurrence preserves the rational Laurent
property at every fixed normal degree and Fourier mode. -/
theorem RationalModes.flow_wall {W : ℕ} (hW : 0 < W) {w : ℂ → Walls} (s : ℚ) (a M : ℕ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (U z) ∧ PeriodicSeries (U z))
    (hw : ∀ j ≤ M, RationalCusp (fun z ↦ coeff j (wall (Periodic.invQParam W z) (w z) s) 0)) :
    RationalModes (fun z ↦ flow a (wall (Periodic.invQParam W z) (w z) s) (U z)) M := by
  let C (z : ℂ) (j : ℕ) (p : ℤ) := TauCeti.twistedFourierCoeff 0 (coeff j (U z)) p
  let A (z : ℂ) := wallModeAction (Periodic.invQParam W z) (w z) s a
  have hIter (i : ℕ) : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun z ↦ ((A z)^[i] (C z)) j p) := by
    induction i with
    | zero => exact hU
    | succ i ih =>
      intro j hj p
      simp only [Function.iterate_succ_apply']
      exact rationalCusp_wallModeAction W s a M hw ih j hj p
  intro j hj p
  let T (i : ℕ) (z : ℂ) := (i.factorial : ℂ)⁻¹ * ((A z)^[i] (C z)) j p
  have hT (i : ℕ) : RationalCusp (T i) := by
    convert ((RationalCusp.const ((i.factorial : ℚ)⁻¹)).mul (hIter i j hj p)) using 1
    funext z
    simp only [T, Rat.cast_inv, Rat.cast_natCast, Pi.mul_apply]
  apply (RationalCusp.finset_sum (Finset.range (j+1)) (fun i _ ↦ hT i)).congr
  filter_upwards [hE, eventually_invQParam_positive hW] with z hz ht
  have he := FourierCoeff_flow_wall (Periodic.invQParam W z) ht (w z) s a j p hz.1 hz.2
  simpa only [T, A, C, Finset.sum_apply] using he.symm

/-- The bare degree-nine deck action, defined on all parameter values. -/
def bareDeckStep (τ : ℂ) (a : ℕ) (U : Series) : Series :=
  PowerSeries.mk fun j z ↦
    let t := TauCeti.thetaFactor 9 τ 0 0 0 1 z
    t^j * t⁻¹^a * coeff j U (z+τ)

theorem FourierCoeff_bareDeckStep {W L : ℕ} (hW : 0 < W) (hL : W = 2*L) (a j : ℕ) (p : ℤ)
    {U : Series} (hE : Entire U) (hP : PeriodicSeries U) {z : ℂ} (ht : 0 < (Periodic.invQParam W z).im)
    (hz0 : z ≠ 0) :
    TauCeti.twistedFourierCoeff 0 (coeff j (bareDeckStep (Periodic.invQParam W z) a U)) p =
      z^((L : ℤ)*(2*p+9*((j : ℤ)-a))) * TauCeti.twistedFourierCoeff 0 (coeff j U) (p+9*((j : ℤ)-a)) := by
  let e : ℤ := (L : ℤ)*(2*p+9*((j : ℤ)-a))
  let τ := Periodic.invQParam W z
  have hD : bareDeckStep τ a U = deckNumerator (data τ ht) a U := rfl
  rw [hD, FourierCoeff_deckNumerator ht a j p hE hP,
    ← invQParam_exp_rat W hW hz0 e]
  congr 2
  dsimp [e]
  push_cast
  have hWc : (W : ℂ) = 2*(L : ℂ) := by exact_mod_cast hL
  rw [hWc]
  have hLc : (L : ℂ) ≠ 0 := by
    intro h
    have hL0 : L = 0 := by exact_mod_cast h
    rw [hL0, mul_zero] at hL
    exact hW.ne' hL
  field_simp

theorem RationalModes.deck {W : ℕ} (hW : 0 < W) (hdiv : 2 ∣ W) (a M : ℕ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (U z) ∧ PeriodicSeries (U z)) :
    RationalModes (fun z ↦ bareDeckStep (Periodic.invQParam W z) a (U z)) M := by
  intro j hj p
  obtain ⟨L, hL⟩ := hdiv
  let e : ℤ := (L : ℤ)*(2*p+9*((j : ℤ)-a))
  apply ((RationalCusp.coordinate_zpow e).mul (hU j hj (p+9*((j : ℤ)-a)))).congr
  filter_upwards [hE, eventually_invQParam_positive hW, self_mem_nhdsWithin] with z hz ht (hz0 : z ≠ 0)
  exact (FourierCoeff_bareDeckStep hW hL a j p hz.1 hz.2 ht hz0).symm

theorem RationalModes.step {W : ℕ} (hW : 0 < W) (hdiv : 2 ∣ W) {w : ℂ → Walls} (a M N : ℕ)
    {U : ℂ → Series} (hU : RationalModes U M)
    (hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (U z) ∧ PeriodicSeries (U z))
    (hw : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hRat : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun z ↦ atIndex (w z j) p)) :
    RationalModes (fun z ↦ step (Periodic.invQParam W z) (w z) a N (U z)) M := by
  let V (z : ℂ) := bareDeckStep (Periodic.invQParam W z) a (U z)
  let fold (ss : List ℚ) (z : ℂ) := ss.foldr
    (fun s ↦ flow a (wall (Periodic.invQParam W z) (w z) s)) (V z)
  have hh (ss : List ℚ) : RationalModes (fold ss) M ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (fold ss z) ∧ PeriodicSeries (fold ss z) := by
    induction ss with
    | nil =>
      refine ⟨hU.deck hW hdiv a M hE, ?_⟩
      filter_upwards [hE, eventually_invQParam_positive hW] with z hz ht
      let τ := Periodic.invQParam W z
      change Entire (deckNumerator (data τ ht) a (U z)) ∧
        PeriodicSeries (poleStandardStep (d := data τ ht) (w z) [] a (U z))
      exact ⟨hz.1.deckNumerator (d := data τ ht) a,
        hz.2.poleStandardStep (d := data τ ht) (w z) [] a⟩
    | cons s ss ih =>
      refine ⟨RationalModes.flow_wall (U := fold ss) hW (w := w) s a M ih.1 ih.2 (fun j hj ↦
        rationalCusp_wall_amplitude W hW s j (hw j hj) (hRat j hj _)), ?_⟩
      filter_upwards [ih.2, eventually_invQParam_positive hW] with z hz ht
      let τ := Periodic.invQParam W z
      change Entire (flow a (wall τ (w z) s) (fold ss z)) ∧
        PeriodicSeries (flow a (wall τ (w z) s) (fold ss z))
      rw [flow_eq, wall_eq τ ht]
      exact ⟨(entire_wall (d := data τ ht) (w z) s).poleFlow hz.1 a,
        (periodic_wall (d := data τ ht) (w z) s).poleFlow hz.2 a⟩
  exact (hh (slopes N)).1

theorem RationalModes.sub {U V : ℂ → Series} {M : ℕ} (hU : RationalModes U M)
    (hV : RationalModes V M)
    (hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (U z) ∧ Entire (V z)) :
    RationalModes (fun z ↦ U z - V z) M := by
  intro j hj p
  apply ((hU j hj p).sub (hV j hj p)).congr
  filter_upwards [hE] with z hz
  change TauCeti.twistedFourierCoeff 0 (coeff j (U z)) p -
      TauCeti.twistedFourierCoeff 0 (coeff j (V z)) p =
    TauCeti.twistedFourierCoeff 0 (coeff j (U z-V z)) p
  rw [map_sub]
  conv_rhs => rw [sub_eq_add_neg]
  have hA : Continuous (coeff j (U z)) := continuous_iff_continuousAt.mpr fun t ↦ (hz.1 j t).continuousAt
  have hB : Continuous (coeff j (V z)) := continuous_iff_continuousAt.mpr fun t ↦ (hz.2 j t).continuousAt
  rw [TauCeti.twistedFourierCoeff_add ((hA.comp Complex.continuous_ofReal).intervalIntegrable _ _)
    ((hB.neg.comp Complex.continuous_ofReal).intervalIntegrable _ _)]
  have hNeg : -(coeff j (V z)) = (-1 : ℂ) • coeff j (V z) := by simp
  rw [hNeg, TauCeti.twistedFourierCoeff_smul, neg_mul, one_mul, sub_eq_add_neg]

theorem FourierCoeff_laurentSum {r : ℤ → ℂ} (hr : LaurentSummable r) (p : ℤ) :
    TauCeti.twistedFourierCoeff 0
      (fun z ↦ laurentSum r (Complex.exp (kappa*z))) p = r (-p) := by
  have h := hasSum_twistedFourierCoeff r (fun j ↦ -j) (summable_norm_iff.mpr hr.summable)
    (f := fun z ↦ laurentSum r (Complex.exp (kappa*z))) (fun t ↦ by
      refine ((hr.summable_at (Complex.exp_ne_zero (kappa*(t : ℂ)))).hasSum).congr_fun fun j ↦ ?_
      rw [← Complex.exp_intCast_mul]
      congr 2
      push_cast
      ring) p
  refine h.unique ((hasSum_ite_eq (-p) (r (-p))).congr_fun fun j ↦ ?_)
  simp only [neg_eq_iff_eq_neg]
  split_ifs with hj <;> simp [hj]

theorem zero_correction_summable {τ : ℂ} (hτ : 0 < τ.im)
    {r : ℤ → ℂ} (hr : LaurentSummable r) : LaurentSummable (zeroLaurentCoeff τ r) := by
  let c := 2*Real.pi*τ.im
  have hc : 0 < c := mul_pos Real.two_pi_pos hτ
  let δ := min (Real.exp c - 1) (1 - Real.exp (-c))
  have hδ : 0 < δ := spectral_gap_pos hc
  intro B hB
  refine ((hr B hB).mul_left δ⁻¹).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  by_cases hj : j = 0
  · simp [hj, zeroLaurentCoeff]
    positivity
  · rw [zeroLaurentCoeff, norm_div, div_eq_mul_inv, mul_comm (‖r j‖), mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ (norm_spectral_gap_of_le τ hc le_rfl hj)) (by positivity)

theorem positive_correction_summable {τ : ℂ} (hτ : 0 < τ.im) {b : ℕ}
    [NeZero (9*b)] (hb : 0 < b) {r : ℤ → ℂ} (hr : LaurentSummable r) :
    LaurentSummable (positiveLaurentCoeff 9 b τ r) :=
  laurentSummable_of_weighted_bounds fun B hB ↦
    ⟨_, fun j ↦ (positiveLaurentCoeff_spec (data τ hτ) hb hr).1 B hB j⟩

/-- The literal Fourier solve used to choose the next pole coefficient, in
the ramified cusp parameter. -/
def cuspPoleCorrection (W b : ℕ) (R : ℂ → ℂ → ℂ) (z x : ℂ) : ℂ :=
  let τ := Periodic.invQParam W z
  let r := periodicLaurentCoeff (R z)
  let c := if hb : 0 < b then
    letI : NeZero (9*b) := ⟨(by omega : 9*b ≠ 0)⟩
    positiveLaurentCoeff 9 b τ r else zeroLaurentCoeff τ r
  laurentSum c (Complex.exp (kappa*x))

theorem cuspPoleCorrection_pos (W b : ℕ) (hb : 0 < b) [NeZero (9*b)]
    (R : ℂ → ℂ → ℂ) (z : ℂ) :
    cuspPoleCorrection W b R z = fun x ↦ laurentSum
      (positiveLaurentCoeff 9 b (Periodic.invQParam W z) (periodicLaurentCoeff (R z)))
      (Complex.exp (kappa*x)) := by
  funext x
  unfold cuspPoleCorrection
  dsimp only
  rw [dite_eq_left hb]

theorem cuspPoleCorrection_nonpos (W b : ℕ) (hb : ¬0 < b) (R : ℂ → ℂ → ℂ) (z : ℂ) :
    cuspPoleCorrection W b R z = fun x ↦ laurentSum
      (zeroLaurentCoeff (Periodic.invQParam W z) (periodicLaurentCoeff (R z)))
      (Complex.exp (kappa*x)) := by
  funext x
  unfold cuspPoleCorrection
  dsimp only
  rw [dite_eq_right hb]

theorem rationalCusp_poleCorrection {W : ℕ} (hW : 0 < W) (b : ℕ)
    (hdiv : 0 < b → 18*b ∣ W) {R : ℂ → ℂ → ℂ}
    (hR : ∀ p, RationalCusp (fun z ↦ periodicLaurentCoeff (R z) p))
    (hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Differentiable ℂ (R z) ∧ Periodic (R z) 1) (p : ℤ) :
    RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (cuspPoleCorrection W b R z) p) := by
  by_cases hb : 0 < b
  · have : NeZero (9*b) := ⟨(by omega : 9*b ≠ 0)⟩
    obtain ⟨L, hL⟩ := hdiv hb
    have hPos : 0 < L := by
      by_contra! h
      have hzero : L = 0 := by omega
      rw [hzero, mul_zero] at hL
      exact hW.ne' hL
    have h := rationalCusp_positiveLaurentCoeff hR 9 b L hPos (-p)
    rw [show 2*9*b*L = W by rw [hL]] at h
    apply h.congr
    filter_upwards [hE, eventually_invQParam_positive hW] with z hz ht
    rw [cuspPoleCorrection_pos W b hb R z, FourierCoeff_laurentSum
      (positive_correction_summable ht hb (periodicLaurentCoeff_summable hz.1 hz.2))]
  · apply (rationalCusp_zeroLaurentCoeff hR W hW (-p)).congr
    filter_upwards [hE, eventually_invQParam_positive hW] with z hz ht
    rw [cuspPoleCorrection_nonpos W b hb R z, FourierCoeff_laurentSum (zero_correction_summable ht
      (periodicLaurentCoeff_summable hz.1 hz.2))]

theorem cuspPoleCorrection_solves {W b : ℕ} {R : ℂ → ℂ → ℂ} {z : ℂ}
    (hτ : 0 < (Periodic.invQParam W z).im) (hR : Differentiable ℂ (R z))
    (pR : Periodic (R z) 1)
    (hMean : b = 0 → ∫ x : ℝ in 0..1, R z x = 0) :
    let G := cuspPoleCorrection W b R z
    let τ := Periodic.invQParam W z
    Differentiable ℂ G ∧ Periodic G 1 ∧ ∀ x,
      G x - ((data τ hτ).factor (0, 1) x)⁻¹ ^ b * G (x+τ) = R z x := by
  intro G τ
  dsimp only [G]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [cuspPoleCorrection_nonpos W 0 (by omega) R z]
    simp only [pow_zero, one_mul]
    exact zeroDeck_series_spec (data τ hτ) hR pR (hMean rfl)
  · have : NeZero (9*b) := ⟨(by omega : 9*b ≠ 0)⟩
    rw [cuspPoleCorrection_pos W b hb R z]
    exact positiveDeck_series_spec (data τ hτ) hb hR pR

end DegreeNine
