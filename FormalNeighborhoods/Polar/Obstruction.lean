module

public import FormalNeighborhoods.Polar.FiniteLift
public import FormalNeighborhoods.Polar.Deck.Difference
public import FormalNeighborhoods.Polar.PoleAlgebra
public import FormalNeighborhoods.Polar.Periodic

/-!
# Obstructions to lifting a polar class

The obstruction to a finite lift is detected by pairings with polar classes up to the required height. Vanishing of those pairings in every height characterizes a full lift.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm MeasureTheory

variable {d : Data} {h : Walls d} {μ : ℝ} {a b : ℕ} {U V : Series}

private theorem ct_sub (m : ℕ) {U V : Series} (eU : Entire U) (eV : Entire V) :
    transverseCT m (U - V) = transverseCT m U - transverseCT m V := by
  have hU := (eU.continuous m |>.comp Complex.continuous_ofReal).intervalIntegrable 0 1 (μ := volume)
  have hV := (eV.continuous m |>.comp Complex.continuous_ofReal).intervalIntegrable 0 1 (μ := volume)
  simp only [transverseCT, map_sub, Pi.sub_apply]
  exact intervalIntegral.integral_sub hU hV

private theorem ct_product_eq_zero_of_small {m n : ℕ}
    (hU : AgreeBelow m U 0) (hV : AgreeBelow n V 0) (hbound : a+b < m+n) :
    transverseCT (a+b) (U * V) = 0 := by
  have he : coeff (a+b) (U * V) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hsum : j.1+j.2 = a+b := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    by_cases hjm : j.1 < m
    · rw [hU _ hjm, map_zero, zero_mul]
    · rw [hV _ (by omega), map_zero, mul_zero]
  simp [transverseCT, he]

private theorem coeff_product_top_of_small {m : ℕ} (hU : AgreeBelow m U 0) :
    coeff m (U * V) = coeff m U * coeff 0 V := by
  rw [coeff_mul, Finset.sum_eq_single (m, 0)]
  · intro j hj hne
    have hjm : j.1 + j.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    have hjlt : j.1 < m := by
      by_contra! hle
      have h₁ : j.1 = m := by omega
      have h₂ : j.2 = 0 := by omega
      exact hne (Prod.ext h₁ h₂)
    rw [hU _ hjlt, map_zero, zero_mul]
  · simp

private theorem step_zero (h : Walls d) (ss : List ℚ) (a : ℕ) :
    poleStandardStep h ss a 0 = 0 := by
  have e : Entire (0 : Series) := fun j z ↦ by rw [map_zero]; exact analyticAt_const
  simpa using poleStandardStep_sub h ss a e e

private theorem step_agree_zero (h : Walls d) (ss : List ℚ) (a : ℕ) {m : ℕ}
    (e : AgreeBelow m U 0) : AgreeBelow m (poleStandardStep h ss a U) 0 :=
  step_zero h ss a ▸ poleStandardStep_input_agree h ss a m e

private theorem stepDifference_agree_zero {M : ℕ} {ss : List ℚ}
    (he : EqBelow (M+1) (poleStandardStep h ss a U) U) :
    AgreeBelow (M+1) (poleStandardStep h ss a U - U) 0 := by
  intro j hj
  rw [map_sub, PowerSeries.jet_eq_jet_iff.mp he j hj, sub_self, map_zero]

private theorem lift_succ_exists (h : Walls d) (μ : ℝ) (a b : ℕ) {U : Series}
    (hU : IsPoleJet h μ a b U) {ss : List ℚ} (hs : IsSlopeList d μ (a+(b+1)) ss)
    (hpair : ∀ f : ThetaPiece d (b+1),
      (∫ x : ℝ in 0..1, coeff (a+(b+1)) (poleStandardStep h ss a U - U) (x : ℂ) * f.val x) = 0) :
    ∃ V, IsPoleJet h μ a (b+1) V ∧ EqBelow (a+b+1) V U := by
  let m := a+(b+1)
  let R := coeff m (poleStandardStep h ss a U - U)
  have heR : Differentiable ℂ R :=
    fun z ↦ (((hU.1.poleStandardStep h ss a).sub hU.1) m z).differentiableAt
  have hpR : Function.Periodic R 1 := ((hU.2.1.poleStandardStep h ss a).sub hU.2.1) m
  obtain ⟨G, hG, pG, hGeq⟩ :=
    (negativeDeck_solvable_iff d (Nat.succ_pos b) heR hpR).mpr hpair
  let V : Series := PowerSeries.mk fun j ↦ if j = m then G else coeff j U
  have hv (j : ℕ) : coeff j V = if j = m then G else coeff j U := coeff_mk _ _
  have hm : 0 < m := by dsimp [m]; omega
  have hLow : AgreeBelow m V U := fun j hj ↦ by rw [hv, ite_eq_right (by omega)]
  have hTop : coeff m V = G := by simp [hv]
  have hUtop : coeff m U = 0 := hU.2.2.1 m (by dsimp [m]; omega)
  refine ⟨V, ⟨?_, ?_, fun j hj ↦ ?_, fun tt ht ↦ ?_⟩,
    PowerSeries.jet_eq_jet_iff.mpr hLow⟩
  · intro j z
    rw [hv]
    split_ifs
    · exact hG.analyticAt z
    · exact hU.1 j z
  · intro j
    rw [hv]
    split_ifs
    · exact pG
    · exact hU.2.1 j
  · rw [hv, ite_eq_right (by dsimp [m] at *; omega), hU.2.2.1 j (by omega)]
  have hPts (z : ℂ) : d.factor (0, 1) z ^ m * (d.factor (0, 1) z)⁻¹ ^ a =
      d.factor (0, 1) z ^ (b+1) := by
    dsimp only [m]
    rw [pow_add, mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (d.factor_nonzero _ _),
      one_pow, one_mul]
  obtain ⟨rr, hr⟩ := exists_isSlopeList d μ (a+b)
  have hDepth := poleStandardStep_depth_agree (by omega : a+b ≤ a+(b+1)) hs hr h a U
  have hUlow := PowerSeries.jet_eq_jet_iff.mp (hU.2.2.2 rr hr)
  have hVlow := poleStandardStep_input_agree h ss a m hLow
  rw [ht.eq hs]
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro j hj
  by_cases hj' : j < m
  · exact (hVlow j hj').trans ((hDepth j hj').trans ((hUlow j hj').trans (hLow j hj').symm))
  · have hjm : j = m := by dsimp [m] at *; omega
    subst j
    funext z
    have hStep := poleStandardStep_coeff_sub_of_agree h ss a hm hLow z
    have hGz := hGeq z
    change G z - d.factor (0, 1) z ^ (b+1) * G (z+d.τ) =
      coeff m (poleStandardStep h ss a U - U) z at hGz
    simp only [hTop, hUtop, Pi.zero_apply, sub_zero, hPts] at hStep
    simp only [map_sub, Pi.sub_apply, hUtop, Pi.zero_apply, sub_zero] at hGz
    rw [hTop]
    linear_combination hStep - hGz

theorem pair_eq_zero_of_step (h : Walls d) (ss : List ℚ) (a b : ℕ) {U V : Series}
    (he : EqBelow (a+b+1) (poleStandardStep h ss a U) U) : polarPair h a b ss U V = 0 := by
  have hzero := stepDifference_agree_zero he
  have hsmall : AgreeBelow (a+b) (poleStandardStep h ss a U - U) 0 :=
    fun j hj ↦ hzero j (by omega)
  have hc : coeff (a+b) ((poleStandardStep h ss a U - U) * V) = 0 := by
    rw [coeff_product_top_of_small hsmall, hzero _ (by omega), map_zero, zero_mul]
  simp [polarPair, transverseCT, hc]

private theorem pair_eq_zero_of_small (h : Walls d) (ss : List ℚ) (a b : ℕ) {U V : Series}
    (eU : Entire U) (eV : Entire V) (hU : AgreeBelow (a+1) U 0)
    (hV : EqBelow (b+1) (poleStandardStep h ss b V) V)
    (hCT : transverseCT (a+b) (poleStandardStep h ss a U * poleStandardStep h ss b V) =
      transverseCT (a+b) (U * V)) :
    polarPair h a b ss U V = 0 := by
  have hSmallV : AgreeBelow (b+1) (V - poleStandardStep h ss b V) 0 := by
    intro j hj
    rw [map_sub, PowerSeries.jet_eq_jet_iff.mp hV j hj, sub_self, map_zero]
  have hz := ct_product_eq_zero_of_small (a := a) (b := b) (step_agree_zero h ss a hU)
    hSmallV (by omega)
  have eSU := eU.poleStandardStep h ss a
  have eSV := eV.poleStandardStep h ss b
  rw [mul_sub, ct_sub _ (eSU.mul eV) (eSU.mul eSV), hCT] at hz
  rw [polarPair, sub_mul, ct_sub _ (eSU.mul eV) (eU.mul eV)]
  exact hz

theorem pair_congr_left (h : Walls d) (ss : List ℚ) (a b : ℕ) {U V H : Series}
    (eU : Entire U) (eV : Entire V) (eH : Entire H)
    (he : EqBelow (a+1) U V)
    (hH : EqBelow (b+1) (poleStandardStep h ss b H) H)
    (hCT : transverseCT (a+b) (poleStandardStep h ss a (U-V) * poleStandardStep h ss b H) =
      transverseCT (a+b) ((U-V) * H)) :
    polarPair h a b ss U H = polarPair h a b ss V H := by
  have hUV : AgreeBelow (a+1) (U - V) 0 := by
    intro j hj
    rw [map_sub, PowerSeries.jet_eq_jet_iff.mp he j hj, sub_self, map_zero]
  have hzero := pair_eq_zero_of_small h ss a b (eU.sub eV) eH hUV hH hCT
  rw [polarPair, poleStandardStep_sub h ss a eU eV] at hzero
  rw [show (poleStandardStep h ss a U - poleStandardStep h ss a V - (U-V)) * H =
      (poleStandardStep h ss a U - U) * H - (poleStandardStep h ss a V - V) * H by ring,
    ct_sub _ (((eU.poleStandardStep h ss a).sub eU).mul eH)
      (((eV.poleStandardStep h ss a).sub eV).mul eH)] at hzero
  exact sub_eq_zero.mp hzero

theorem IsPolarClass.raise (hU : IsPolarClass h μ b U) :
    IsPolarClass h μ (b+1) (X * U) := by
  refine ⟨?_, ?_, fun j hj ↦ ?_, fun ss hs ↦ ?_⟩
  · intro j z
    cases j with
    | zero => rw [coeff_zero_X_mul]; exact analyticAt_const
    | succ j => simpa only [coeff_succ_X_mul] using hU.1 j z
  · intro j
    cases j with
    | zero => rw [coeff_zero_X_mul]; exact fun _ ↦ rfl
    | succ j => simpa only [coeff_succ_X_mul] using hU.2.1 j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [coeff_succ_X_mul]
    exact hU.2.2.1 j (by omega)
  · have hs' : IsSlopeList d μ (b+1) ss := by simpa only [Nat.add_zero] using hs
    obtain ⟨tt, ht⟩ := exists_isSlopeList d μ b
    have ht' : IsSlopeList d μ (b+0) tt := ht
    have hDepth := poleStandardStep_depth_agree (Nat.le_succ b) hs' ht h b U
    have hUstep := PowerSeries.jet_eq_jet_iff.mp (hU.2.2.2 tt ht')
    have hStep : AgreeBelow (b+1) (poleStandardStep h ss b U) U :=
      fun j hj ↦ (hDepth j hj).trans (hUstep j hj)
    rw [poleStandardStep_x_mul]
    exact PowerSeries.jet_eq_jet_iff.mpr (AgreeBelow.x_mul_series hStep)

private def pairingVanishes (h : Walls d) (μ : ℝ) (a b : ℕ) (F : Series) : Prop :=
  ∀ ss, IsSlopeList d μ (a+b) ss → ∀ H, IsPolarClass h μ b H → polarPair h a b ss F H = 0

private theorem pairingVanishes_prev {F : Series}
    (he : pairingVanishes h μ a (b+1) F) : pairingVanishes h μ a b F := by
  intro ss hs H hH
  obtain ⟨tt, ht⟩ := exists_isSlopeList d μ (a+(b+1))
  have hBig := he tt ht (X * H) hH.raise
  have hStep := poleStandardStep_depth_agree (by omega : a+b ≤ a+(b+1)) ht hs h a F
  have hEq : AgreeBelow (a+b+1) (poleStandardStep h tt a F - F)
      (poleStandardStep h ss a F - F) := by
    intro j hj
    simp only [map_sub, hStep j hj]
  have hProd := hEq.mul (show AgreeBelow (a+b+1) H H by intro j hj; rfl)
  rw [polarPair, transverseCT, show (poleStandardStep h tt a F - F) * (X * H) =
    X * ((poleStandardStep h tt a F - F) * H) by ring,
    show a + (b+1) = a+b+1 by omega, coeff_succ_X_mul, hProd (a+b) (by omega)] at hBig
  exact hBig

/-- The finite obstruction test, using leading-section existence and invariance
of the residue under the two pole actions. -/
theorem finite_lift_iff_of_pairing (h : Walls d) (μ : ℝ) (a : ℕ)
    (leading : ∀ b (f : ThetaPiece d b), ∃ H, IsPolarClass h μ b H ∧ coeff 0 H = f.val)
    (pairing : ∀ ss a b {U V : Series}, Entire U → Entire V →
      PeriodicSeries U → PeriodicSeries V →
      transverseCT (a+b) (poleStandardStep h ss a U * poleStandardStep h ss b V) =
        transverseCT (a+b) (U*V))
    {F : Series} (hF : IsPolarClass h μ a F) (b : ℕ) :
    {U | IsPoleJet h μ a b U ∧ EqBelow (a+1) U F}.Nonempty ↔
      ∀ ss, IsSlopeList d μ (a+b) ss →
        ∀ H, IsPolarClass h μ b H → polarPair h a b ss F H = 0 := by
  have hPairEq {b : ℕ} {ss : List ℚ} (hs : IsSlopeList d μ (a+b) ss) {H U : Series}
      (hH : IsPolarClass h μ b H) (eU : Entire U) (pU : PeriodicSeries U)
      (hUF : EqBelow (a+1) U F) : polarPair h a b ss U H = polarPair h a b ss F H := by
    obtain ⟨ts, ht⟩ := exists_isSlopeList d μ b
    have hDepth := poleStandardStep_depth_agree (by omega : b ≤ a+b) hs ht h b H
    have hHstep := PowerSeries.jet_eq_jet_iff.mp (hH.2.2.2 ts ht)
    have hSH : EqBelow (b+1) (poleStandardStep h ss b H) H :=
      PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦ (hDepth j hj).trans (hHstep j hj)
    exact pair_congr_left h ss a b eU hF.1 hH.1 hUF hSH
      (pairing ss a b (eU.sub hF.1) hH.1 (pU.sub hF.2.1) hH.2.1)
  constructor
  · rintro ⟨U, hU, hUF⟩ ss hs H hH
    rw [← hPairEq hs hH hU.1 hU.2.1 hUF]
    exact pair_eq_zero_of_step h ss a b (hU.2.2.2 ss hs)
  · change pairingVanishes h μ a b F → _
    induction b with
    | zero =>
      intro _
      exact ⟨F, hF, rfl⟩
    | succ b ih =>
      intro hv
      obtain ⟨U, hU, hUF⟩ := ih (pairingVanishes_prev hv)
      obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (a+(b+1))
      have hTest (f : ThetaPiece d (b+1)) :
          (∫ x : ℝ in 0..1, coeff (a+(b+1)) (poleStandardStep h ss a U - U) (x : ℂ) * f.val x) = 0 := by
        obtain ⟨H, hH, hf⟩ := leading (b+1) f
        have hPair := (hPairEq hs hH hU.1 hU.2.1 hUF).trans (hv ss hs H hH)
        obtain ⟨ts, ht⟩ := exists_isSlopeList d μ (a+b)
        have hUold := PowerSeries.jet_eq_jet_iff.mp (hU.2.2.2 ts ht)
        have hDepth := poleStandardStep_depth_agree (by omega : a+b ≤ a+(b+1)) hs ht h a U
        have hULow : AgreeBelow (a+(b+1)) (poleStandardStep h ss a U - U) 0 := by
          intro j hj
          rw [map_sub, hDepth j (by omega), hUold j (by omega), sub_self, map_zero]
        simpa only [polarPair, transverseCT, coeff_product_top_of_small hULow, Pi.mul_apply, hf]
          using hPair
      obtain ⟨V, hV, hVU⟩ := lift_succ_exists h μ a b hU hs hTest
      have hVF := PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦
        (PowerSeries.jet_eq_jet_iff.mp hVU j (by omega)).trans (PowerSeries.jet_eq_jet_iff.mp hUF j hj)
      exact ⟨V, hV, hVF⟩

/-- The lifting test on the full formal series obtained by gluing the finite tests. -/
theorem formal_lift_iff_of_pairing (h : Walls d) (μ : ℝ) (a : ℕ)
    (leading : ∀ b (f : ThetaPiece d b), ∃ H, IsPolarClass h μ b H ∧ coeff 0 H = f.val)
    (pairing : ∀ ss a b {U V : Series}, Entire U → Entire V →
      PeriodicSeries U → PeriodicSeries V →
      transverseCT (a+b) (poleStandardStep h ss a U * poleStandardStep h ss b V) =
        transverseCT (a+b) (U*V))
    {F : Series} (hF : IsPolarClass h μ a F) :
    let vanishes := fun b ↦ ∀ ss, IsSlopeList d μ (a+b) ss →
      ∀ H, IsPolarClass h μ b H → polarPair h a b ss F H = 0
    let full := {U | IsPoleNumerator h μ a U ∧ EqBelow (a+1) U F}
    full.Subsingleton ∧ (full.Nonempty ↔ ∀ b, vanishes b) ∧
      ∀ b, let S := {U | IsPoleJet h μ a b U ∧ EqBelow (a+1) U F}
           S.Subsingleton ∧ (S.Nonempty ↔ vanishes b) := by
  have hFinite := finite_lift_iff_of_pairing h μ a leading pairing hF
  exact ⟨fullLift_subsingleton h μ a F, (fullLift_nonempty_iff_finite h μ a F).trans
      (forall_congr' hFinite), fun b ↦ ⟨finiteLift_subsingleton h μ a b F, hFinite b⟩⟩

end FormalNeighborhoods
