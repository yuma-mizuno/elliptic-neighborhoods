module

public import FormalNeighborhoods.Polar.CutChange
public import FormalNeighborhoods.Polar.Obstruction
public import FormalNeighborhoods.Polar.Pairing
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# The first wall discrepancy

When the lower lifts exist and the lower wall rows agree, the first wall discrepancy annihilates the theta bracket span and therefore defines a functional on the Poisson quotient.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {h k : Walls d} {μ : ℝ}

theorem IsPoleNumerator.sub {a : ℕ} {F G : Series}
    (hF : IsPoleNumerator h μ a F) (hG : IsPoleNumerator h μ a G) : IsPoleNumerator h μ a (F - G) := by
  refine ⟨hF.1.sub hG.1, ?_, fun M ss hs ↦ ?_⟩
  · intro j z
    simp only [map_sub, Pi.sub_apply, hF.2.1 j z, hG.2.1 j z]
  · have hf := PowerSeries.jet_eq_jet_iff.mp (hF.2.2 M ss hs)
    have hg := PowerSeries.jet_eq_jet_iff.mp (hG.2.2 M ss hs)
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_sub h ss a hF.1 hG.1, map_sub, map_sub, hf j hj, hg j hj]

theorem IsPoleNumerator.x_mul {a : ℕ} {F : Series}
    (hF : IsPoleNumerator h μ a F) : IsPoleNumerator h μ (a + 1) (X * F) := by
  refine ⟨?_, ?_, fun M ss hs ↦ ?_⟩
  · intro j z
    cases j with
    | zero => rw [coeff_zero_X_mul]; exact analyticAt_const
    | succ j => rw [coeff_succ_X_mul]; exact hF.1 j z
  · intro j z
    cases j with
    | zero => simp [coeff_zero_X_mul]
    | succ j => rw [coeff_succ_X_mul]; exact hF.2.1 j z
  · apply PowerSeries.jet_eq_jet_iff.mpr
    rw [poleStandardStep_x_mul]
    cases M with
    | zero =>
      intro j hj
      have hzero : j = 0 := by omega
      simp [hzero, coeff_zero_X_mul]
    | succ M =>
      obtain ⟨tt, ht⟩ := exists_isSlopeList d μ M
      have he := poleStandardStep_agree_of_le h hs ht (Nat.le_succ M) a F
      have hf := PowerSeries.jet_eq_jet_iff.mp (hF.2.2 M tt ht)
      exact AgreeBelow.x_mul_series (fun j hj ↦ (he j hj).trans (hf j hj))

theorem liftsAt_zero (h : Walls d) (μ : ℝ) : LiftsAt h μ 0 := by
  intro u
  have hu : u.val ∈ TauCeti.thetaSections 0 d.τ 0 0 := by simpa only [ThetaPiece, Nat.mul_zero] using u.property
  obtain ⟨c, hc⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne'
    ⟨0, by simp⟩ ⟨0, by simp⟩).mp hu
  refine ⟨C (fun _ ↦ c), ⟨?_, ?_, fun M ss _ ↦ ?_⟩, ?_⟩
  · intro j z
    rw [coeff_C]
    split_ifs <;> exact analyticAt_const
  · intro j z
    rw [coeff_C]
    split_ifs <;> rfl
  · rw [poleStandardStep_scalar]
  · rw [hc, coeff_zero_C]

private theorem leading_of_invariant (a : ℕ) {F : Series} (hF : Entire F) (hP : PeriodicSeries F)
    (hI : ∀ ss, IsSlopeList d μ a ss → AgreeBelow (a + 1) (poleStandardStep h ss a F) F) :
    coeff 0 F ∈ ThetaPiece d a := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ a
  have hD : coeff 0 (deckNumerator d a F) = coeff 0 F := by
    funext z
    have he := congrFun (hI ss hs 0 (by omega)) z
    rw [coeff_poleStandardStep_zero] at he
    exact (by simp : coeff 0 (deckNumerator d a F) z = _).trans he
  exact leading_of_deckNumerator_zero hF hP hD

private theorem poleNumerator_matches_invariant (a : ℕ) {F : Series} (hL : LiftsThrough h μ a)
    (hF : Entire F) (hP : PeriodicSeries F)
    (hI : ∀ ss, IsSlopeList d μ a ss → AgreeBelow (a + 1) (poleStandardStep h ss a F) F) :
    ∃ U, IsPoleNumerator h μ a U ∧ AgreeBelow (a + 1) U F := by
  induction a generalizing F with
  | zero =>
    let f : ThetaPiece d 0 := ⟨coeff 0 F, leading_of_invariant 0 hF hP hI⟩
    obtain ⟨U, hU, hU₀⟩ := liftsAt_zero h μ f
    refine ⟨U, hU, fun j hj ↦ ?_⟩
    rw [show j = 0 by omega]
    exact hU₀
  | succ a ih =>
    let f : ThetaPiece d (a + 1) := ⟨coeff 0 F, leading_of_invariant (a + 1) hF hP hI⟩
    obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (a + 1)
    obtain ⟨U, hU, hU₀⟩ := hL (a + 1) (by omega) le_rfl f
    let R := U - F
    let T := Series.tail R
    have hR₀ : coeff 0 R = 0 := by rw [map_sub, hU₀]; exact sub_self _
    have hX : X * T = R := x_mul_tail_of_zero hR₀
    have hT : Entire T := by
      intro j z
      simp only [T, Series.tail, coeff_mk]
      exact (hU.1.sub hF) (j + 1) z
    have hTP : PeriodicSeries T := by
      intro j z
      simp only [T, Series.tail, coeff_mk, R, map_sub, Pi.sub_apply, hU.2.1 (j + 1) z, hP (j + 1) z]
    have hTI (tt : List ℚ) (ht : IsSlopeList d μ a tt) :
        AgreeBelow (a + 1) (poleStandardStep h tt a T) T := by
      have hRs : AgreeBelow (a + 2) (poleStandardStep h ss (a + 1) R) R := by
        intro j hj
        have hJ := PowerSeries.jet_eq_jet_iff.mp (hU.2.2 (a + 1) ss hs)
        simp only [R, poleStandardStep_sub h ss (a + 1) hU.1 hF, map_sub, hJ j hj, hI ss hs j hj]
      rw [← hX, poleStandardStep_x_mul] at hRs
      have hTr := AgreeBelow.of_x_mul_series hRs
      have hCut := poleStandardStep_agree_of_le h hs ht (Nat.le_succ a) a T
      exact fun j hj ↦ (hCut j hj).symm.trans (hTr j hj)
    obtain ⟨V, hV, hVF⟩ := ih (F := T) (fun j hj hja ↦ hL j hj (hja.trans (Nat.le_succ a)))
      hT hTP hTI
    refine ⟨U - X * V, hU.sub hV.x_mul, fun j hj ↦ ?_⟩
    rw [map_sub, AgreeBelow.x_mul_series hVF j hj, hX]
    simp [R]

theorem LiftsThrough.matches_polarClass {a : ℕ} {F : Series}
    (hL : LiftsThrough h μ a) (hF : IsPolarClass h μ a F) :
    ∃ U, IsPoleNumerator h μ a U ∧ AgreeBelow (a + 1) U F :=
  poleNumerator_matches_invariant a hL hF.1 hF.2.1
    (fun ss hs ↦ PowerSeries.jet_eq_jet_iff.mp (hF.2.2.2 ss hs))

theorem IsPoleNumerator.trunc_polar {a : ℕ} {F : Series} (hF : IsPoleNumerator h μ a F) :
    IsPolarClass h μ a (trunc (a + 1) F : Series) := by
  let U : Series := trunc (a + 1) F
  have hLow : AgreeBelow (a + 1) U F := fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have hHigh (j : ℕ) (hj : a < j) : coeff j U = 0 := by
    simp [U, Polynomial.coeff_coe, coeff_trunc, show ¬ j < a + 1 by omega]
  refine ⟨?_, ?_, fun j hj ↦ hHigh j hj, fun ss hs ↦ ?_⟩
  · intro j z
    by_cases hj : j < a + 1
    · rw [hLow j hj]; exact hF.1 j z
    · rw [hHigh j (by omega)]; exact analyticAt_const
  · intro j z
    by_cases hj : j < a + 1
    · rw [hLow j hj]; exact hF.2.1 j z
    · rw [hHigh j (by omega)]; rfl
  · apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_input_agree h ss a (a + 1) hLow j hj,
      PowerSeries.jet_eq_jet_iff.mp (hF.2.2 a ss hs) j hj, hLow j hj]

/-- Lifting all leading sections through height `a` makes every polar class at that
height orthogonal to the polar classes of any other height. -/
theorem polarPair_zero_of_liftsThrough {a b : ℕ} {F H : Series} {ss : List ℚ}
    (hs : IsSlopeList d μ (a + b) ss) (hL : LiftsThrough h μ a)
    (hF : IsPolarClass h μ a F) (hH : IsPolarClass h μ b H) :
    polarPair h a b ss F H = 0 := by
  obtain ⟨U, hU, hFU⟩ := hL.matches_polarClass hF
  have hHInv : EqBelow (b + 1) (poleStandardStep h ss b H) H := by
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    have he := hH.defect hs (by omega) j hj
    rwa [map_sub, map_zero, sub_eq_zero] at he
  have hCT : transverseCT (a + b) (poleStandardStep h ss a (F - U) * poleStandardStep h ss b H) =
      transverseCT (a + b) ((F - U) * H) := by
    rw [← poleStandardStep_mul h ss a b (hF.1.sub hU.1) hH.1]
    exact transverseCT_poleStandardStep h ss (a + b) ((hF.1.sub hU.1).mul hH.1)
      ((hF.2.1.sub hU.2.1).mul hH.2.1)
  rw [pair_congr_left h ss a b hF.1 hU.1 hH.1 (PowerSeries.jet_eq_jet_iff.mpr hFU).symm hHInv hCT]
  exact pair_eq_zero_of_step h ss a b (hU.2.2 (a + b) ss hs)

/-- At the first differing height, two liftable prefixes differ by a functional on Qₘ. -/
theorem first_wall_difference {h k : Walls d} {μ ν : ℝ} {m : ℕ} (hm : 0 < m)
    (hh : LiftsThrough h μ (m-1)) (hk : LiftsThrough k ν (m-1))
    (he : ∀ j < m, h j = k j) :
    ∃ ξ : Module.Dual ℂ (PoissonQuotient d m),
      wallValue (h-k) m = ξ.comp (thetaBracketSpan d m).mkQ := by
  let c := min μ ν
  have hh' : LiftsThrough h c (m - 1) := hh.of_le_cut (min_le_left _ _)
  have hk' : LiftsThrough k c (m - 1) := hk.of_le_cut (min_le_right _ _)
  suffices hker : thetaBracketSpan d m ≤ LinearMap.ker (wallValue (h-k) m) from
    ⟨(thetaBracketSpan d m).liftQ (wallValue (h-k) m) hker,
      ((thetaBracketSpan d m).liftQ_mkQ (wallValue (h-k) m) hker).symm⟩
  apply Submodule.span_le.mpr
  rintro v ⟨a, b, f, g, ha, hb, rfl, hv⟩
  apply LinearMap.mem_ker.mpr
  obtain ⟨U, hU, hUf⟩ := hh' a ha (by omega) f
  obtain ⟨V, hV, hVg⟩ := hh' b hb (by omega) g
  let F : Series := trunc (a + 1) U
  let H : Series := trunc (b + 1) V
  have hF : IsPolarClass h c a F := hU.trunc_polar
  have hH : IsPolarClass h c b H := hV.trunc_polar
  have hf : coeff 0 F = f.val := (coeff_coe_trunc_of_lt (by omega)).trans hUf
  have hg : coeff 0 H = g.val := (coeff_coe_trunc_of_lt (by omega)).trans hVg
  obtain ⟨ss, hs⟩ := exists_isSlopeList d c (a + b)
  obtain ⟨hFk, hHk, u, hu, hEq⟩ := polarPair_wall_difference h k c ha hb he hs hF hH
  have huv : u = v := Subtype.ext (by rw [hu, hf, hg, hv])
  have h1 := polarPair_zero_of_liftsThrough hs (fun j hj hja ↦ hh' j hj (by omega)) hF hH
  have h2 := polarPair_zero_of_liftsThrough hs (fun j hj hja ↦ hk' j hj (by omega)) hFk hHk
  rw [huv, h1, h2, sub_self] at hEq
  exact hEq.symm

end FormalNeighborhoods
