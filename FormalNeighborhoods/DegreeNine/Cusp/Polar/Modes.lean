module

public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Arithmetic

/-!
# Polar numerators with rational cusp modes

The theta boundary modes are monomials in the ramified cusp coordinate.
Polar lifts may be chosen so that every Fourier mode of the numerator
remains a rational cusp germ.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods FormalNeighborhoods.LaurentDifference PowerSeries Function Filter
open scoped Topology

theorem RationalModes.constant (M : ℕ) {f : ℂ → ℂ → ℂ}
    (hR : ∀ p : ℤ, RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (f z) p)) :
    RationalModes (fun z ↦ C (f z)) M := by
  intro j hj p
  cases j with
  | zero =>
    simpa only [coeff_zero_C] using hR p
  | succ j =>
    apply (RationalCusp.const 0).congr
    exact Eventually.of_forall fun z ↦ by
      simp [coeff_C_of_ne_zero (Nat.succ_ne_zero j), TauCeti.twistedFourierCoeff_eq_integral]

theorem RationalModes.replace {M n : ℕ} {U : ℂ → Series} {G : ℂ → ℂ → ℂ}
    (hU : RationalModes U M) (hG : ∀ p : ℤ, RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (G z) p)) :
    RationalModes (fun z ↦ PowerSeries.mk fun j ↦ if j = n then G z else coeff j (U z)) M := by
  intro j hj p
  by_cases h : j = n
  · simpa only [coeff_mk, ite_eq_left h] using hG p
  · simpa only [coeff_mk, ite_eq_right h] using hU j hj p

/-- Ramified cusp monomials of a Gaussian-normalized theta basis section. -/
def cuspSigma (W a : ℕ) (i : Fin (9*a)) (z : ℂ) : ℂ → ℂ :=
  let τ := Periodic.invQParam W z
  if hτ : 0 < τ.im then (sigma (data τ hτ) a i).val else 0

theorem cuspSigma_fourier_mode {W a L : ℕ} (hW : 0 < W) (hL : W = 18*a*L)
    (i : Fin (9*a)) (p : ℤ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : 0 < (Periodic.invQParam W z).im) :
    TauCeti.twistedFourierCoeff 0 (cuspSigma W a i z) p =
      if p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ) then z^((L : ℤ)*p^2) else 0 := by
  simp only [cuspSigma, dite_eq_left hz, sigma_fourier_mode, thetaTerm]
  by_cases hp : p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ)
  · simp only [ite_eq_left hp]
    rw [← invQParam_exp_rat W hW hz0]
    congr 1
    have hWc : (W : ℂ) = 18 * a * L := by exact_mod_cast hL
    have hAc : (a : ℂ) ≠ 0 := by
      exact_mod_cast (by have := i.isLt; omega : a ≠ 0)
    have hLc : (L : ℂ) ≠ 0 := by
      intro h
      have hL0 : L = 0 := by exact_mod_cast h
      rw [hL0, mul_zero] at hL
      exact hW.ne' hL
    simp only [mul_zero, add_zero]
    push_cast
    rw [hWc]
    field_simp
    ring
  · simp only [ite_eq_right hp]

theorem rationalCusp_sigma_mode {W a : ℕ} (hW : 0 < W) (hdiv : 18*a ∣ W)
    (i : Fin (9*a)) (p : ℤ) :
    RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (cuspSigma W a i z) p) := by
  obtain ⟨L, hL⟩ := hdiv
  by_cases hp : p % (↑(9*a : ℕ) : ℤ) = (i.val : ℤ)
  · apply (RationalCusp.coordinate_zpow ((L : ℤ)*p^2)).congr
    filter_upwards [eventually_invQParam_positive hW, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    exact ((cuspSigma_fourier_mode hW hL i p hz0 hz).trans (ite_eq_left hp)).symm
  · apply (RationalCusp.const 0).congr
    filter_upwards [eventually_invQParam_positive hW, self_mem_nhdsWithin] with z hz (hz0 : z ≠ 0)
    simpa only [Rat.cast_zero] using ((cuspSigma_fourier_mode hW hL i p hz0 hz).trans (ite_eq_right hp)).symm

/-- The polynomial pole representative can be chosen by the prescribed
difference solves so that all modes through degree (M) remain rational
meromorphic germs in the cusp variable. -/
theorem exists_rational_polar_modes {W : ℕ} (hW : 0 < W) (hEven : 2 ∣ W)
    {a M : ℕ} (haM : a ≤ M) {w : ℂ → Walls} {f : ℂ → ℂ → ℂ}
    (hDiv : ∀ j ≤ M, 0 < j → 18*j ∣ W)
    (hRat : ∀ j ≤ M, ∀ p : ℤ, RationalCusp (fun z ↦ atIndex (w z j) p))
    (hF : ∀ p : ℤ, RationalCusp (fun z ↦ TauCeti.twistedFourierCoeff 0 (f z) p))
    (hTheta : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ Sections (Periodic.invQParam W z) a) :
    ∃ U : ℂ → Series, RationalModes U M ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ hf,
      IsPolarRepresentative (Periodic.invQParam W z) (w z) a ⟨f z, hf⟩ (U z) := by
  let τ := Periodic.invQParam (W : ℝ)
  have hPrefix (n : ℕ) (hn : n ≤ a) : ∃ U : ℂ → Series, RationalModes U M ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ ht : 0 < (τ z).im,
        polePrefix (d := data (τ z) ht) (w z) slopeCut a n (U z) ∧ coeff 0 (U z) = f z := by
    induction n with
    | zero =>
      refine ⟨fun z ↦ C (f z), RationalModes.constant M hF, ?_⟩
      filter_upwards [eventually_invQParam_positive hW, hTheta] with z ht hf
      exact ⟨ht, polePrefix_zero (d := data (τ z) ht) (w z) slopeCut a ⟨f z,hf⟩, coeff_zero_C _⟩
    | succ n ih =>
      obtain ⟨U, hU, hPre⟩ := ih (by omega)
      let S (z : ℂ) := step (τ z) (w z) a (n+1) (U z)
      let R (z : ℂ) := coeff (n+1) (S z-U z)
      have hE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (U z) ∧ PeriodicSeries (U z) :=
        hPre.mono fun z ⟨_, hP, _⟩ ↦ ⟨hP.1, hP.2.1⟩
      have hStepE : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Entire (S z) ∧ PeriodicSeries (S z) := by
        filter_upwards [hPre] with z ⟨ht,hP,_⟩
        change Entire (step (τ z) (w z) a (n+1) (U z)) ∧ PeriodicSeries (step (τ z) (w z) a (n+1) (U z))
        rw [step_eq (τ z) ht]
        exact ⟨hP.1.poleStandardStep (d := data (τ z) ht) (w z) (slopes (n+1)) a,
          hP.2.1.poleStandardStep (d := data (τ z) ht) (w z) (slopes (n+1)) a⟩
      have hReg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Differentiable ℂ (R z) ∧ Periodic (R z) 1 := by
        filter_upwards [hStepE, hE] with z hS hU'
        exact ⟨fun x ↦ ((hS.1.sub hU'.1) (n+1) x).differentiableAt, (hS.2.sub hU'.2) (n+1)⟩
      have hRatS : RationalModes S M := hU.step hW hEven a M (n+1) hE hDiv hRat
      have hRatD : RationalModes (fun z ↦ S z-U z) M :=
        hRatS.sub hU (by filter_upwards [hStepE,hE] with z hS hU'; exact ⟨hS.1,hU'.1⟩)
      have hRatR (p : ℤ) : RationalCusp (fun z ↦ periodicLaurentCoeff (R z) p) := by
        apply (hRatD (n+1) (by omega) (-p)).congr
        filter_upwards [hReg] with z hz
        simpa only [neg_neg, R] using (positive_mode_eq_twistedFourierCoeff (f := R z) hz.2 (-p)).symm
      let b := a-(n+1)
      let G := cuspPoleCorrection W b R
      have hRatG := rationalCusp_poleCorrection hW b (fun hb ↦ hDiv b (by omega) hb) hRatR hReg
      let V (z : ℂ) := PowerSeries.mk fun j ↦ if j = n+1 then G z else coeff j (U z)
      refine ⟨V, hU.replace hRatG, ?_⟩
      filter_upwards [hPre,hReg] with z ⟨ht,hP,hF'⟩ hReg'
      have hMean (he : b = 0) : ∫ x : ℝ in 0..1, R z x = 0 := by
        have he' : a = n+1 := by omega
        change (∫ x : ℝ in 0..1, coeff (n+1) (step (τ z) (w z) a (n+1) (U z)-U z) x) = 0
        rw [step_eq (τ z) ht, ← he']
        exact poleTopMean_zero (d := data (τ z) ht) (w z) (slopes a) a
          (U := U z) hP.1 hP.2.1
      obtain ⟨hGe,hGp,hGs⟩ := cuspPoleCorrection_solves ht hReg'.1 hReg'.2 hMean
      have he := polePrefix_extend_of_solution (d := data (τ z) ht) (w z) slopeCut a n hn
        (slopes_spec (τ z) ht (n+1)) hP hGe hGp
        (by simpa only [R,S,τ,step_eq (Periodic.invQParam W z) ht] using hGs)
      exact ⟨ht, he.1, (PowerSeries.jet_eq_jet_iff.mp he.2 0 (by omega)).trans hF'⟩
  obtain ⟨U,hU,hP⟩ := hPrefix a le_rfl
  refine ⟨U,hU,?_⟩
  filter_upwards [hTheta,hP] with z hf ⟨ht,hU',hF'⟩
  exact ⟨hf, (isPolarRepresentative_iff (τ z) ht (w z) a ⟨f z,hf⟩ _).mpr ⟨hU',hF'⟩⟩

end DegreeNine
