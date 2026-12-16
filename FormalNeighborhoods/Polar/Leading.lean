module

public import FormalNeighborhoods.Polar.Obstruction
public import FormalNeighborhoods.Polar.Deck.Positive
public import FormalNeighborhoods.Polar.Deck.Zero
public import FormalNeighborhoods.Polar.Residue

/-!
# Polar representatives with prescribed leading term

A polar representative can be built through its pole order with any specified leading theta section. Extensions beyond that order are characterized by the obstruction pairing.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm LaurentDifference

variable {d : Data}

/-- An entire periodic polynomial numerator of transverse degree at most `M`, invariant under the
pole action through that degree. -/
def polePrefix (h : Walls d) (μ : ℝ) (a M : ℕ) (U : Series) : Prop :=
  Entire U ∧ PeriodicSeries U ∧ (∀ j > M, coeff j U = 0) ∧
    ∀ ss, IsSlopeList d μ M ss → EqBelow (M+1) (poleStandardStep h ss a U) U

theorem polePrefix_zero (h : Walls d) (μ : ℝ) (a : ℕ) (f : ThetaPiece d a) :
    polePrefix h μ a 0 (C f.val) := by
  have hf := thetaPiece_mem_iff.mp f.property
  refine ⟨?_, ?_, fun j hj ↦ coeff_C_of_ne_zero hj.ne', fun ss _ ↦ ?_⟩
  · intro j z
    rw [coeff_C]
    split_ifs
    · exact hf.1.analyticAt z
    · exact analyticAt_const
  · intro j
    rw [coeff_C]
    split_ifs
    · intro z
      simpa using (TauCeti.mem_thetaSections_iff.mp f.property).2.1 z
    · exact fun _ ↦ rfl
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro j hj
  have h0 : j = 0 := by omega
  subst j
  funext z
  rw [coeff_poleStandardStep_zero, coeff_zero_C]
  have hz := hf.2 (0, 1) z
  simp only [Data.shift, Int.cast_zero, add_zero, Int.cast_one, one_mul] at hz
  rw [hz, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (d.factor_nonzero _ _), one_pow, one_mul]

theorem poleTopMean_zero (h : Walls d) (ss : List ℚ) (a : ℕ) {U : Series}
    (eU : Entire U) (pU : PeriodicSeries U) :
    (∫ x : ℝ in 0..1, coeff a (poleStandardStep h ss a U - U) (x : ℂ)) = 0 := by
  have hCT := transverseCT_poleStandardStep h ss a eU pU
  have hStep := eU.poleStandardStep h ss a
  have hInt₁ : IntervalIntegrable (fun x : ℝ ↦
      coeff a (poleStandardStep h ss a U) (x : ℂ)) MeasureTheory.volume 0 1 :=
    ((hStep.continuous a).comp Complex.continuous_ofReal).intervalIntegrable 0 1
  have hInt₂ : IntervalIntegrable (fun x : ℝ ↦ coeff a U (x : ℂ)) MeasureTheory.volume 0 1 :=
    ((eU.continuous a).comp Complex.continuous_ofReal).intervalIntegrable 0 1
  simp only [map_sub, Pi.sub_apply]
  rw [intervalIntegral.integral_sub hInt₁ hInt₂]
  exact sub_eq_zero.mpr hCT

theorem polePrefix_extend_of_solution (h : Walls d) (μ : ℝ) (a M : ℕ) (hM : M+1 ≤ a)
    {ss : List ℚ} (hs : IsSlopeList d μ (M+1) ss) {U : Series} (hU : polePrefix h μ a M U)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (pG : Function.Periodic G 1)
    (hGeq : ∀ z, G z - (d.factor (0, 1) z)⁻¹ ^ (a-(M+1)) * G (z+d.τ) =
      coeff (M+1) (poleStandardStep h ss a U - U) z) :
    let V : Series := PowerSeries.mk fun j ↦ if j = M+1 then G else coeff j U
    polePrefix h μ a (M+1) V ∧ EqBelow (M+1) V U := by
  let V : Series := PowerSeries.mk fun j ↦ if j = M+1 then G else coeff j U
  have hv (j : ℕ) : coeff j V = if j = M+1 then G else coeff j U := coeff_mk _ _
  have hLow : AgreeBelow (M+1) V U := fun j hj ↦ by rw [hv, ite_eq_right (by omega)]
  have hTop : coeff (M+1) V = G := by simp [hv]
  have hUtop : coeff (M+1) U = 0 := hU.2.2.1 _ (by omega)
  refine ⟨⟨?_, ?_, fun j hj ↦ ?_, fun tt ht ↦ ?_⟩, PowerSeries.jet_eq_jet_iff.mpr hLow⟩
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
  · rw [hv, ite_eq_right (by omega), hU.2.2.1 j (by omega)]
  have hPow (z : ℂ) : d.factor (0, 1) z ^ (M+1) * (d.factor (0, 1) z)⁻¹ ^ a =
      (d.factor (0, 1) z)⁻¹ ^ (a-(M+1)) := by
    have he : (d.factor (0, 1) z)⁻¹ ^ a =
        (d.factor (0, 1) z)⁻¹ ^ (M+1) * (d.factor (0, 1) z)⁻¹ ^ (a-(M+1)) := by
      rw [← pow_add, show M+1+(a-(M+1)) = a by omega]
    rw [he, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (d.factor_nonzero _ _), one_pow, one_mul]
  obtain ⟨rr, hr⟩ := exists_isSlopeList d μ M
  have hDepth := poleStandardStep_depth_agree (Nat.le_succ M) hs hr h a U
  have hUlow := PowerSeries.jet_eq_jet_iff.mp (hU.2.2.2 rr hr)
  have hVlow := poleStandardStep_input_agree h ss a (M+1) hLow
  rw [ht.eq hs]
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro j hj
  by_cases hj' : j < M+1
  · exact (hVlow j hj').trans ((hDepth j hj').trans ((hUlow j hj').trans (hLow j hj').symm))
  · have hjm : j = M+1 := by omega
    subst j
    funext z
    have hStep := poleStandardStep_coeff_sub_of_agree h ss a (Nat.succ_pos M) hLow z
    have hGz := hGeq z
    change G z - (d.factor (0, 1) z)⁻¹ ^ (a-(M+1)) * G (z+d.τ) =
      coeff (M+1) (poleStandardStep h ss a U - U) z at hGz
    simp only [hTop, hUtop, Pi.zero_apply, sub_zero, hPow] at hStep
    simp only [map_sub, Pi.sub_apply, hUtop, Pi.zero_apply, sub_zero] at hGz
    rw [hTop]
    linear_combination hStep - hGz

private theorem polePrefix_extend (h : Walls d) (μ : ℝ) (a M : ℕ) (hM : M+1 ≤ a)
    {U : Series} (hU : polePrefix h μ a M U) :
    ∃ V, polePrefix h μ a (M+1) V ∧ EqBelow (M+1) V U := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (M+1)
  let R := coeff (M+1) (poleStandardStep h ss a U - U)
  have hRS : Entire (poleStandardStep h ss a U - U) := (hU.1.poleStandardStep h ss a).sub hU.1
  have hR : Differentiable ℂ R := fun z ↦ (hRS (M+1) z).differentiableAt
  have pR : Function.Periodic R 1 := ((hU.2.1.poleStandardStep h ss a).sub hU.2.1) (M+1)
  have hG : ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Function.Periodic G 1 ∧
      ∀ z, G z - (d.factor (0, 1) z)⁻¹ ^ (a-(M+1)) * G (z+d.τ) = R z := by
    by_cases hlt : M+1 < a
    · exact positiveDeck_solvable d (by omega : 0 < a-(M+1)) hR pR
    · have hEq : a = M+1 := by omega
      have hMean : (∫ x : ℝ in 0..1, R (x : ℂ)) = 0 := by
        change (∫ x : ℝ in 0..1, coeff (M+1) (poleStandardStep h ss a U - U) (x : ℂ)) = 0
        rw [← hEq]
        exact poleTopMean_zero h ss a hU.1 hU.2.1
      simpa only [hEq, Nat.sub_self, pow_zero, one_mul] using zeroDeck_solvable d hR pR hMean
  obtain ⟨G, hG, pG, hGeq⟩ := hG
  exact ⟨_, polePrefix_extend_of_solution h μ a M hM hs hU hG pG hGeq⟩

/-- Every section of the leading theta piece occurs as the leading coefficient
of a polynomial representative of a polar class. -/
theorem exists_polar_leading (h : Walls d) (μ : ℝ) (a : ℕ) (f : ThetaPiece d a) :
    ∃ U, IsPolarClass h μ a U ∧ coeff 0 U = f.val := by
  have hExists (M : ℕ) (hM : M ≤ a) : ∃ U, polePrefix h μ a M U ∧ coeff 0 U = f.val := by
    induction M with
    | zero => exact ⟨C f.val, polePrefix_zero h μ a f, coeff_zero_C _⟩
    | succ M ih =>
      obtain ⟨U, hU, hUf⟩ := ih (by omega)
      obtain ⟨V, hV, hVU⟩ := polePrefix_extend h μ a M hM hU
      exact ⟨V, hV, (PowerSeries.jet_eq_jet_iff.mp hVU 0 (by omega)).trans hUf⟩
  exact hExists a le_rfl

/-- The finite and full extensions of a polar class are characterized by the
corresponding residue pairings. Each such extension is unique. -/
theorem formal_lift_iff (h : Walls d) (μ : ℝ) (a : ℕ)
    {F : Series} (hF : IsPolarClass h μ a F) :
    let vanishes := fun b ↦ ∀ ss, IsSlopeList d μ (a+b) ss →
      ∀ H, IsPolarClass h μ b H → polarPair h a b ss F H = 0
    let full := {U | IsPoleNumerator h μ a U ∧ EqBelow (a+1) U F}
    full.Subsingleton ∧ (full.Nonempty ↔ ∀ b, vanishes b) ∧
      ∀ b, let S := {U | IsPoleJet h μ a b U ∧ EqBelow (a+1) U F}
           S.Subsingleton ∧ (S.Nonempty ↔ vanishes b) := by
  refine formal_lift_iff_of_pairing h μ a (exists_polar_leading h μ) ?_ hF
  intro ss a b U V eU eV pU pV
  rw [← poleStandardStep_mul h ss a b eU eV, transverseCT_poleStandardStep h ss _ (eU.mul eV)
    (pU.mul pV)]

end FormalNeighborhoods
