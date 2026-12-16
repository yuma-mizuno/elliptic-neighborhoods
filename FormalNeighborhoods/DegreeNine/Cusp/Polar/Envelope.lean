module

public import FormalNeighborhoods.DegreeNine.Cusp.Series.Arithmetic
public import FormalNeighborhoods.DegreeNine.Cusp.Series.Sum

/-!
# Gaussian envelopes for polar numerators

Polar numerators with theta boundary data admit Gaussian bounds on their
Laurent modes. The dependence on transverse height and elliptic mode makes
these bounds suitable for the obstruction convolution.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods LaurentDifference Function PowerSeries Filter
open scoped Topology

/-- The Gaussian order bound for every mode of a formal Laurent jet. -/
def GaussianCuspBound (W K a M : ℕ) (U : ℕ → ℤ → CuspSeries) : Prop :=
  ∀ j ≤ M, ∀ p : ℤ, (cuspModeOrder W K a j p : WithTop ℤ) ≤ (U j p).orderTop

theorem CuspPoleEnvelope.gaussianBound {W K a M : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {U : ℂ → Series} (eU : CuspPoleEnvelope W K a M ρ U)
    (rU : RationalModes U M) (aU : AnalyticCuspModes ρ U M) :
    GaussianCuspBound W K a M rU.series := by
  intro j hj p
  obtain ⟨C,D,hC,hU⟩ := eU
  rw [rU.series_of_le hj]
  apply (rU j hj p).orderTop_of_mode_bound hρ (C*(1+(p.natAbs : ℝ))^D) _ (aU j hj p)
  intro q hq
  rw [norm_mul,norm_zpow]
  apply (mul_le_mul_of_nonneg_left (hU q hq j hj p) (by positivity)).trans_eq
  have he := zpow_neg_mul_zpow_self (cuspModeOrder W K a j p) (norm_ne_zero_iff.mpr hq.2)
  calc
    _ = (C*(1+(p.natAbs : ℝ))^D) * (‖q‖^(-cuspModeOrder W K a j p)*‖q‖^cuspModeOrder W K a j p) := by ring
    _ = _ := by rw [he,mul_one]

theorem eventually_cuspDisk {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ cuspDisk ρ := by
  filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ),
    self_mem_nhdsWithin] with q hq hq0
  exact ⟨hq,hq0⟩

private theorem deck_constant_of_theta {W a : ℕ} {q : ℂ} {f : ℂ → ℂ}
    (ht : 0 < (Periodic.invQParam W q).im) (hF : f ∈ Sections (Periodic.invQParam W q) a) :
    bareDeckStep (Periodic.invQParam W q) a (C f) = C f := by
  let τ := Periodic.invQParam W q
  let d := data τ ht
  apply PowerSeries.ext
  intro j
  change coeff j (deckNumerator d a (C f)) = coeff j (C f)
  funext x
  rw [deckNumerator, coeff_mk]
  cases j with
  | zero =>
    rw [coeff_zero_C, pow_zero, one_mul]
    have hfx := (TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul.mp hF).2 0 1 x
    change f (x+((0 : ℤ) : ℂ)+((1 : ℤ) : ℂ)*τ) = TauCeti.thetaFactor (↑(9*a : ℕ)) τ 0 0 0 1 x * f x at hfx
    simp only [Int.cast_zero, Int.cast_one, add_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat] at hfx
    have hpow : TauCeti.thetaFactor (9*a) τ 0 0 0 1 x = (d.factor (0,1) x)^a := by
      simp [Data.factor, d, ← Complex.exp_natCast_mul]
      congr 1
      ring
    rw [hfx,hpow,← mul_assoc,← mul_pow,inv_mul_cancel₀ (d.factor_nonzero _ _),one_pow,one_mul]
  | succ j =>
    simp only [coeff_C_of_ne_zero (Nat.succ_ne_zero j), Pi.zero_apply, mul_zero]

private theorem deck_replace_of_solves {W a N : ℕ} (hN : N ≤ a)
    {q : ℂ} (ht : 0 < (Periodic.invQParam W q).im) {U : Series} {G R : ℂ → ℂ}
    (hG : ∀ x, G x - ((data (Periodic.invQParam W q) ht).factor (0,1) x)⁻¹^(a-N) *
      G (x+Periodic.invQParam W q) = R x) :
    bareDeckStep (Periodic.invQParam W q) a (PowerSeries.mk fun j ↦ if j = N then G else coeff j U) =
      PowerSeries.mk fun j ↦ if j = N then G-R else coeff j (bareDeckStep (Periodic.invQParam W q) a U) := by
  let τ := Periodic.invQParam W q
  let d := data τ ht
  have hPow (z : ℂ) : d.factor (0,1) z ^ N * (d.factor (0,1) z)⁻¹ ^ a =
      (d.factor (0,1) z)⁻¹ ^ (a-N) := by
    have he : (d.factor (0,1) z)⁻¹ ^ a = (d.factor (0,1) z)⁻¹ ^ N * (d.factor (0,1) z)⁻¹ ^ (a-N) := by
      rw [← pow_add, show N+(a-N) = a by omega]
    rw [he, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (d.factor_nonzero _ _), one_pow, one_mul]
  apply PowerSeries.ext
  intro j
  change coeff j (deckNumerator d a _) = _
  rw [deckNumerator, coeff_mk, coeff_mk]
  funext x
  by_cases hj : j = N
  · subst j
    simp only [coeff_mk, hPow, ite_true]
    change _ = G x - R x
    linear_combination -(hG x)
  · simp only [coeff_mk, ite_eq_right hj]
    rw [bareDeckStep, coeff_mk]
    rfl

/-- Polynomial representatives of normalized theta symbols, with a uniform
Gaussian bound and rational cusp germs for all the represented modes. -/
theorem exists_sigma_polar_envelope {W K a M : ℕ} (hW : 0 < W) (hEven : 2 ∣ W)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ < 1) (haM : a ≤ M)
    {w : ℂ → Walls} (i : Fin (9*a))
    (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hRat : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun q ↦ atIndex (w q j) p))
    (hAnalytic : ∀ j ≤ M, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ atIndex (w q j) p) (cuspDisk ρ))
    (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hWall : ∀ q ∈ cuspDisk ρ, ∀ j ≤ M, ∀ p : ℤ, ‖atIndex (w q j) p‖ ≤ Cw*‖q‖^(-(K : ℤ)*j)) :
    ∃ (U : ℂ → Series) (hU : RationalModes U M),
      hU.series = cuspPolarSeries W (fun j p ↦ if hj : j ≤ M then (hRat j hj p).series else 0) a i a ∧
      (∀ n ≤ a, cuspDeckSeries W a (cuspPolarSeries W (fun j p ↦ if hj : j ≤ M then (hRat j hj p).series else 0) a i n) =
        cuspPolarDeck W (fun j p ↦ if hj : j ≤ M then (hRat j hj p).series else 0) a i n) ∧
      (∀ n ≤ a, let wQ := fun j p ↦ if hj : j ≤ M then (hRat j hj p).series else 0
        let U := cuspPolarSeries W wQ a i n
        let V := cuspPolarDeck W wQ a i n
        GaussianCuspBound W K a M U ∧ GaussianCuspBound W K a M V ∧
          ∀ N, GaussianCuspBound W K a M (cuspWallProduct W wQ a N V)) ∧
      AnalyticCuspModes ρ U M ∧ CuspPoleEnvelope W K a M ρ U ∧
      CuspPoleEnvelope W K a M ρ (fun q ↦ bareDeckStep (Periodic.invQParam W q) a (U q)) ∧
      ∀ q ∈ cuspDisk ρ, ∃ hf,
        IsPolarRepresentative (Periodic.invQParam W q) (w q) a ⟨cuspSigma W a i q, hf⟩ (U q) := by
  let τ := Periodic.invQParam (W : ℝ)
  let f := cuspSigma W a i
  let wQ (j : ℕ) (p : ℤ) := if hj : j ≤ M then (hRat j hj p).series else 0
  have ha : 0 < a := by have := i.isLt; omega
  have hθ (q : ℂ) (hq : q ∈ cuspDisk ρ) : f q ∈ Sections (τ q) a := by
    have ht := invQParam_im_pos_on_disk hW hρ.le hq
    simpa only [f, cuspSigma, dite_eq_left ht] using (sigma (data (τ q) ht) a i).property
  have hPrefix (n : ℕ) (hn : n ≤ a) : ∃ (U : ℂ → Series) (hU : RationalModes U M),
      hU.series = cuspPolarSeries W wQ a i n ∧
      (∀ l ≤ n, cuspDeckSeries W a (cuspPolarSeries W wQ a i l) = cuspPolarDeck W wQ a i l) ∧
      AnalyticCuspModes ρ U M ∧
      CuspPoleEnvelope W K a M ρ U ∧
      CuspPoleEnvelope W K a M ρ (fun q ↦ bareDeckStep (τ q) a (U q)) ∧
      ∀ q ∈ cuspDisk ρ, ∃ ht : 0 < (τ q).im,
        polePrefix (d := data (τ q) ht) (w q) slopeCut a n (U q) ∧ coeff 0 (U q) = f q := by
    induction n with
    | zero =>
      have hEnv := CuspPoleEnvelope.sigma (K := K) (M := M) hW hρ.le (hDiv a haM ha) i
      let hU := RationalModes.constant M (rationalCusp_sigma_mode hW (hDiv a haM ha) i)
      have hUQ : hU.series = cuspPolarSeries W wQ a i 0 := by
        funext j p
        by_cases hj : j ≤ M
        · exact series_cuspSigma_constant hW (hDiv a haM ha) i hU j hj p
        · rw [cuspPolarSeries_eq_zero_of_lt W wQ a i (by omega : 0 < j) p]
          simp only [RationalModes.series,dite_eq_right hj]
      refine ⟨fun q ↦ C (f q), hU, hUQ, ?_,
        AnalyticCuspModes.sigma hW hρ.le (hDiv a haM ha) i,
        hEnv, ?_, ?_⟩
      · intro l hl
        have he : l = 0 := by omega
        subst l
        have hE : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Entire (C (f q)) ∧ PeriodicSeries (C (f q)) :=
          (eventually_cuspDisk hρ₀).mono fun q hq ↦
            let ht := invQParam_im_pos_on_disk hW hρ.le hq
            let hP := polePrefix_zero (d := data (τ q) ht) (w q) slopeCut a ⟨f q,hθ q hq⟩
            ⟨hP.1,hP.2.1⟩
        have hD := hU.deck hW hEven a M hE
        obtain ⟨L,hL⟩ := hEven
        have hQ : W/2 = L := by rw [hL,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        funext j p
        by_cases hj : j ≤ M
        · have hs := series_bareDeckStep hW hL hj p hU hE hD
          rw [← hUQ,cuspDeckSeries,hQ,← hs]
          rw [cuspPolarDeck,← cuspPolarSeries,← hUQ]
          rw [hD.series_of_le hj,hU.series_of_le hj]
          apply RationalCusp.series_congr
          filter_upwards [eventually_cuspDisk hρ₀] with q hq
          rw [deck_constant_of_theta (invQParam_im_pos_on_disk hW hρ.le hq) (hθ q hq)]
        · rw [cuspDeckSeries_eq_zero_of_lt W wQ a i (by omega : 0 < j) p,
            cuspPolarDeck_eq_zero_of_lt W wQ a i (by omega : 0 < j) p]
      · obtain ⟨C,D,hC,hU⟩ := hEnv
        refine ⟨C,D,hC,fun q hq j hj p ↦ ?_⟩
        change ‖TauCeti.twistedFourierCoeff 0
          (coeff j (bareDeckStep (Periodic.invQParam W q) a (PowerSeries.C (f q)))) p‖ ≤ _
        rw [deck_constant_of_theta (invQParam_im_pos_on_disk hW hρ.le hq) (hθ q hq)]
        exact hU q hq j hj p
      · intro q hq
        have ht := invQParam_im_pos_on_disk hW hρ.le hq
        exact ⟨ht, polePrefix_zero (d := data (τ q) ht) (w q) slopeCut a ⟨f q,hθ q hq⟩, coeff_zero_C _⟩
    | succ n ih =>
      obtain ⟨U, hU, hUQ, hUT, hUA, hEnv, hDeck, hPre⟩ := ih (by omega)
      let S (q : ℂ) := step (τ q) (w q) a (n+1) (U q)
      let R (q : ℂ) := coeff (n+1) (S q-U q)
      have hE (q : ℂ) (hq : q ∈ cuspDisk ρ) : Entire (U q) ∧ PeriodicSeries (U q) := by
        obtain ⟨_,hP,_⟩ := hPre q hq
        exact ⟨hP.1, hP.2.1⟩
      have hStepE (q : ℂ) (hq : q ∈ cuspDisk ρ) : Entire (S q) ∧ PeriodicSeries (S q) := by
        obtain ⟨ht,hP,_⟩ := hPre q hq
        change Entire (step (τ q) (w q) a (n+1) (U q)) ∧ PeriodicSeries (step (τ q) (w q) a (n+1) (U q))
        rw [step_eq (τ q) ht]
        exact ⟨hP.1.poleStandardStep (d := data (τ q) ht) (w q) (slopes (n+1)) a,
          hP.2.1.poleStandardStep (d := data (τ q) ht) (w q) (slopes (n+1)) a⟩
      have hReg (q : ℂ) (hq : q ∈ cuspDisk ρ) : Differentiable ℂ (R q) ∧ Periodic (R q) 1 :=
        ⟨fun x ↦ (((hStepE q hq).1.sub (hE q hq).1) (n+1) x).differentiableAt,
          ((hStepE q hq).2.sub (hE q hq).2) (n+1)⟩
      have hnM : n+1 ≤ M := by omega
      have hDisk := eventually_cuspDisk hρ₀
      have hRatS : RationalModes S M := hU.step hW hEven a M (n+1) (hDisk.mono hE) hDiv hRat
      have hRatD : RationalModes (fun q ↦ S q-U q) M :=
        hRatS.sub hU (hDisk.mono fun q hq ↦ ⟨(hStepE q hq).1,(hE q hq).1⟩)
      have hRatR (p : ℤ) : RationalCusp (fun q ↦ periodicLaurentCoeff (R q) p) := by
        apply (hRatD (n+1) hnM (-p)).congr
        filter_upwards [hDisk] with q hq
        simpa only [neg_neg, R] using (positive_mode_eq_twistedFourierCoeff (f := R q) (hReg q hq).2 (-p)).symm
      have hAS : AnalyticCuspModes ρ S M := hUA.step hW hEven hρ.le a M (n+1) hE hDiv hAnalytic
      have hAD : AnalyticCuspModes ρ (fun q ↦ S q-U q) M :=
        hAS.sub hUA (fun q hq ↦ ⟨(hStepE q hq).1,(hE q hq).1⟩)
      have hAR (p : ℤ) : DifferentiableOn ℂ (fun q ↦ periodicLaurentCoeff (R q) p) (cuspDisk ρ) := by
        apply (hAD (n+1) hnM (-p)).congr
        intro q hq
        simpa only [neg_neg, R] using (positive_mode_eq_twistedFourierCoeff (f := R q) (hReg q hq).2 (-p))
      have hSEnv : CuspPoleEnvelope W K a M ρ S := hDeck.step_of_deck hW hρ.le hE hDiv Cw hCw hWall (n+1)
      have hREnv : CuspModeEnvelope W K a (n+1) ρ R := by
        change CuspModeEnvelope W K a (n+1) ρ (fun q ↦ coeff (n+1) (S q-U q))
        simp only [map_sub]
        exact (hSEnv.mode hnM).sub (hEnv.mode hnM)
          (fun q hq ↦ ⟨(hStepE q hq).1.continuous _, (hE q hq).1.continuous _⟩)
      let b := a-(n+1)
      let G := cuspPoleCorrection W b R
      have hB (hb : 0 < b) : 18*b ∣ W := hDiv b (by omega) hb
      have hRatG := rationalCusp_poleCorrection hW b hB hRatR (hDisk.mono hReg)
      have hAG := differentiableOn_cuspPoleCorrection hW hρ.le b hB hAR hReg
      have hGEnv : CuspModeEnvelope W K a (n+1) ρ G := hREnv.poleCorrection hW hρ hn hB hReg
      let V (q : ℂ) := PowerSeries.mk fun j ↦ if j = n+1 then G q else coeff j (U q)
      have hSol (q : ℂ) (hq : q ∈ cuspDisk ρ) :
          Differentiable ℂ (G q) ∧ Periodic (G q) 1 ∧ ∀ x,
          G q x - ((data (τ q) (invQParam_im_pos_on_disk hW hρ.le hq)).factor (0, 1) x)⁻¹ ^ b *
            G q (x+τ q) = R q x := by
        apply cuspPoleCorrection_solves _ (hReg q hq).1 (hReg q hq).2
        intro he
        have he' : a = n+1 := by omega
        change (∫ x : ℝ in 0..1, coeff (n+1) (step (τ q) (w q) a (n+1) (U q)-U q) x) = 0
        rw [step_eq (τ q) (invQParam_im_pos_on_disk hW hρ.le hq), ← he']
        exact poleTopMean_zero (d := data (τ q) (invQParam_im_pos_on_disk hW hρ.le hq)) (w q) (slopes a) a
          (U := U q) (hE q hq).1 (hE q hq).2
      have hGR := hGEnv.sub hREnv (fun q hq ↦ ⟨(hSol q hq).1.continuous, (hReg q hq).1.continuous⟩)
      let hV : RationalModes V M := hU.replace hRatG
      have hRQ (p : ℤ) : (hRatR (-p)).series =
            cuspStepSeries W wQ a (n+1) (cuspPolarSeries W wQ a i n) (n+1) p -
              cuspPolarSeries W wQ a i n (n+1) p := by
          have he : (fun q ↦ periodicLaurentCoeff (R q) (-p)) =ᶠ[𝓝[≠] (0 : ℂ)]
              (fun q ↦ TauCeti.twistedFourierCoeff 0 (coeff (n+1) (S q-U q)) p) := by
            filter_upwards [hDisk] with q hq
            exact positive_mode_eq_twistedFourierCoeff (f := R q) (hReg q hq).2 p
          rw [(hRatR (-p)).series_congr (hRatD (n+1) hnM p) he,← hRatD.series_of_le hnM p,
            RationalModes.series_sub hRatS hU (hDisk.mono fun q hq ↦ ⟨(hStepE q hq).1,(hE q hq).1⟩)
              hRatD hnM p,
            series_step hW hEven a (n+1) hU (hDisk.mono hE) hDiv hRat hRatS hnM p, hUQ]
      have hVQ : hV.series = cuspPolarSeries W wQ a i (n+1) := by
        funext j p
        by_cases hj : j ≤ M
        · rw [RationalModes.series_replace hU hRatG hV hj p, cuspPolarSeries,hUQ,
            series_cuspPoleCorrection hW b hB (hDisk.mono hReg) hRatR p (hRatG p)]
          simp only [hRQ,b]
        · rw [cuspPolarSeries_eq_zero_of_lt W wQ a i (by omega : n+1 < j) p]
          simp only [RationalModes.series,dite_eq_right hj]
      refine ⟨V,hV,hVQ,?_,hUA.replace hAG,hEnv.replace hGEnv,?_,?_⟩
      · intro l hl
        by_cases he : l ≤ n
        · exact hUT l he
        have he : l = n+1 := by omega
        subst l
        have hVE (q : ℂ) (hq : q ∈ cuspDisk ρ) : Entire (V q) ∧ PeriodicSeries (V q) := by
          exact ⟨fun j x ↦ by
            change AnalyticAt ℂ (coeff j (PowerSeries.mk _)) x
            rw [coeff_mk]
            split_ifs
            · exact (hSol q hq).1.analyticAt x
            · exact (hE q hq).1 j x,
            fun j ↦ by
              change Periodic (coeff j (PowerSeries.mk _)) 1
              rw [coeff_mk]
              split_ifs
              · exact (hSol q hq).2.1
              · exact (hE q hq).2 j⟩
        have hUDeck := hU.deck hW hEven a M (hDisk.mono hE)
        have hVDeck := hV.deck hW hEven a M (hDisk.mono hVE)
        obtain ⟨L,hL⟩ := hEven
        have hQ : W/2 = L := by rw [hL,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        have hUD (j : ℕ) (hj : j ≤ M) (p : ℤ) : hUDeck.series j p = cuspPolarDeck W wQ a i n j p := by
          rw [series_bareDeckStep hW hL hj p hU (hDisk.mono hE) hUDeck, hUQ,
            ← hUT n le_rfl]
          simp only [cuspDeckSeries,hQ]
        funext j p
        by_cases hj : j ≤ M
        · have hs := series_bareDeckStep hW hL hj p hV (hDisk.mono hVE) hVDeck
          rw [← hVQ,cuspDeckSeries,hQ,← hs]
          by_cases hjN : j = n+1
          · subst j
            rw [cuspPolarDeck]
            dsimp only
            rw [ite_eq_left rfl,hVDeck.series_of_le hj]
            have hRmode (p : ℤ) : RationalCusp (fun q ↦ TauCeti.twistedFourierCoeff 0 (R q) p) := by
              apply (hRatR (-p)).congr
              filter_upwards [hDisk] with q hq
              exact positive_mode_eq_twistedFourierCoeff (f := R q) (hReg q hq).2 p
            have hModeEq : (fun q ↦ TauCeti.twistedFourierCoeff 0
                (coeff (n+1) (bareDeckStep (τ q) a (V q))) p) =ᶠ[𝓝[≠] (0 : ℂ)]
                ((fun q ↦ TauCeti.twistedFourierCoeff 0 (G q) p) - fun q ↦ TauCeti.twistedFourierCoeff 0 (R q) p) := by
              filter_upwards [hDisk] with q hq
              rw [deck_replace_of_solves hn (invQParam_im_pos_on_disk hW hρ.le hq) (hSol q hq).2.2,coeff_mk,
                ite_eq_left rfl,FourierCoeff_sub (hSol q hq).1.continuous (hReg q hq).1.continuous]
              rfl
            have hRQ' (p : ℤ) : (hRatR (-p)).series = cuspWallProduct W wQ a (n+1) (cuspPolarDeck W wQ a i n) (n+1) p := by
              rw [hRQ,cuspStepSeries,hUT n le_rfl,cuspPolarSeries_eq_zero_of_lt W wQ a i (Nat.lt_succ_self n) p,sub_zero]
            rw [RationalCusp.series_congr (hVDeck (n+1) hj p) ((hRatG p).sub (hRmode p)) hModeEq,
              (hRatG p).series_sub (hRmode p),series_cuspPoleCorrection hW b hB (hDisk.mono hReg) hRatR p (hRatG p)]
            have hEqR : (hRmode p).series = (hRatR (-p)).series := by
              apply RationalCusp.series_congr
              filter_upwards [hDisk] with q hq
              exact (positive_mode_eq_twistedFourierCoeff (f := R q) (hReg q hq).2 p).symm
            simp_rw [hEqR,hRQ',b]
          · rw [cuspPolarDeck]
            dsimp only
            rw [ite_eq_right hjN,← hUD j hj p,hVDeck.series_of_le hj,hUDeck.series_of_le hj]
            apply RationalCusp.series_congr
            filter_upwards [hDisk] with q hq
            change TauCeti.twistedFourierCoeff 0 (coeff j (bareDeckStep (τ q) a (V q))) p = _
            rw [deck_replace_of_solves hn (invQParam_im_pos_on_disk hW hρ.le hq) (hSol q hq).2.2,
              coeff_mk,ite_eq_right hjN]
        · rw [cuspDeckSeries_eq_zero_of_lt W wQ a i (by omega : n+1 < j) p,
            cuspPolarDeck_eq_zero_of_lt W wQ a i (by omega : n+1 < j) p]
      · obtain ⟨C,D,hC,hBounds⟩ := hDeck.replace hGR
        refine ⟨C,D,hC,fun q hq j hj p ↦ ?_⟩
        change ‖TauCeti.twistedFourierCoeff 0 (coeff j (bareDeckStep (τ q) a (V q))) p‖ ≤ _
        rw [deck_replace_of_solves hn (invQParam_im_pos_on_disk hW hρ.le hq) (hSol q hq).2.2]
        exact hBounds q hq j hj p
      · intro q hq
        obtain ⟨ht,hP,hF'⟩ := hPre q hq
        obtain ⟨hGe,hGp,hGs⟩ := hSol q hq
        have he := polePrefix_extend_of_solution (d := data (τ q) ht) (w q) slopeCut a n hn
          (slopes_spec (τ q) ht (n+1)) hP hGe hGp
          (by simpa only [R,S,τ,step_eq (Periodic.invQParam W q) ht] using hGs)
        exact ⟨ht, he.1, (PowerSeries.jet_eq_jet_iff.mp he.2 0 (by omega)).trans hF'⟩
  have hEnvAll (n : ℕ) (hn : n ≤ a) :
      GaussianCuspBound W K a M (cuspPolarSeries W wQ a i n) ∧ GaussianCuspBound W K a M (cuspPolarDeck W wQ a i n) ∧
        ∀ N, GaussianCuspBound W K a M (cuspWallProduct W wQ a N (cuspPolarDeck W wQ a i n)) := by
    obtain ⟨U,hU,hUQ,hUDeck,hA,hEnv,hDeck,hP⟩ := hPrefix n hn
    have hRegular (q : ℂ) (hq : q ∈ cuspDisk ρ) : Entire (U q) ∧ PeriodicSeries (U q) := by
      obtain ⟨_,hP,_⟩ := hP q hq
      exact ⟨hP.1,hP.2.1⟩
    have hDisk := eventually_cuspDisk hρ₀
    have hE := hDisk.mono hRegular
    let hD := hU.deck hW hEven a M hE
    obtain ⟨L,hL⟩ := (show 2 ∣ W from hEven)
    have hQ : W/2 = L := by rw [hL,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    refine ⟨hUQ ▸ hEnv.gaussianBound hρ₀ hU hA,?_,?_⟩
    · have hB := hDeck.gaussianBound hρ₀ hD (hA.deck hW hEven hρ.le a M hRegular)
      intro j hj p
      specialize hB j hj p
      rw [series_bareDeckStep hW hL hj p hU hE hD,hUQ] at hB
      rw [← hUDeck n le_rfl]
      simpa only [cuspDeckSeries,hQ] using hB
    · intro N j hj p
      have hR := hU.step hW hEven a M N hE hDiv hRat
      have hE := hDeck.step_of_deck hW hρ.le hRegular hDiv Cw hCw hWall N
      have hB := hE.gaussianBound hρ₀ hR (hA.step hW hEven hρ.le a M N hRegular hDiv hAnalytic) j hj p
      rw [series_step hW hEven a N hU (hDisk.mono hRegular) hDiv hRat hR hj p,hUQ,
        cuspStepSeries,hUDeck n le_rfl] at hB
      exact hB
  obtain ⟨U,hU,hUQ,hUDeck,hA,hEnv,hDeck,hP⟩ := hPrefix a le_rfl
  refine ⟨U,hU,hUQ,hUDeck,hEnvAll,hA,hEnv,hDeck,fun q hq ↦ ?_⟩
  obtain ⟨ht,hU',hF'⟩ := hP q hq
  exact ⟨hθ q hq, (isPolarRepresentative_iff (τ q) ht (w q) a ⟨f q,hθ q hq⟩ _).mpr ⟨hU',hF'⟩⟩

end DegreeNine
