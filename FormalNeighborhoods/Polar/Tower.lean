module

public import FormalNeighborhoods.Polar.FirstWall

/-! Division by the transverse coordinate on pole numerators and polar classes. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
variable {d : Data} {h : Walls d} {μ : ℝ} {M : ℕ} {F G : Series}

theorem IsPolarClass.sub (hF : IsPolarClass h μ M F) (hG : IsPolarClass h μ M G) :
    IsPolarClass h μ M (F-G) := by
  refine ⟨hF.1.sub hG.1, ?_, ?_, fun ss hs ↦ ?_⟩
  · intro j z
    simp only [map_sub, Pi.sub_apply, hF.2.1 j z, hG.2.1 j z]
  · intro j hj
    rw [map_sub, hF.2.2.1 j hj, hG.2.2.1 j hj, sub_zero]
  · apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_sub h ss M hF.1 hG.1, map_sub, map_sub,
      PowerSeries.jet_eq_jet_iff.mp (hF.2.2.2 ss hs) j hj,
      PowerSeries.jet_eq_jet_iff.mp (hG.2.2.2 ss hs) j hj]

theorem IsPolarClass.tail (hF : IsPolarClass h μ (M+1) F) (hz : coeff 0 F = 0) :
    IsPolarClass h μ M (Series.tail F) := by
  refine ⟨?_, ?_, ?_, fun tt ht ↦ ?_⟩
  · intro j z
    rw [Series.tail, coeff_mk]
    exact hF.1 (j+1) z
  · intro j
    rw [Series.tail, coeff_mk]
    exact hF.2.1 (j+1)
  · intro j hj
    rw [Series.tail, coeff_mk]
    exact hF.2.2.1 (j+1) (by omega)
  · obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (M+1)
    have he : AgreeBelow (M+2) (poleStandardStep h ss (M+1) F) F :=
      PowerSeries.jet_eq_jet_iff.mp (hF.2.2.2 ss hs)
    rw [← x_mul_tail_of_zero hz, poleStandardStep_x_mul] at he
    have e := poleStandardStep_depth_agree (Nat.le_succ M) hs ht h M (Series.tail F)
    exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦ (e j hj).symm.trans
      (AgreeBelow.of_x_mul_series he j hj)

theorem IsPoleNumerator.tail (hF : IsPoleNumerator h μ (M+1) F) (hz : coeff 0 F = 0) :
    IsPoleNumerator h μ M (Series.tail F) := by
  refine ⟨?_, ?_, fun m tt ht ↦ ?_⟩
  · intro j z
    rw [Series.tail, coeff_mk]
    exact hF.1 (j+1) z
  · intro j
    rw [Series.tail, coeff_mk]
    exact hF.2.1 (j+1)
  · obtain ⟨ss, hs⟩ := exists_isSlopeList d μ (m+1)
    have he : AgreeBelow (m+2) (poleStandardStep h ss (M+1) F) F :=
      PowerSeries.jet_eq_jet_iff.mp (hF.2.2 (m+1) ss hs)
    rw [← x_mul_tail_of_zero hz, poleStandardStep_x_mul] at he
    have e := poleStandardStep_depth_agree (Nat.le_succ m) hs ht h M (Series.tail F)
    exact PowerSeries.jet_eq_jet_iff.mpr fun j hj ↦ (e j hj).symm.trans
      (AgreeBelow.of_x_mul_series he j hj)

theorem truncation_onto_iff_of_leading (h : Walls d) (μ : ℝ)
    (leading : ∀ b (f : ThetaPiece d b), ∃ H, IsPolarClass h μ b H ∧ coeff 0 H = f.val) (M : ℕ) :
    (∀ F, IsPolarClass h μ M F → ∃ U, IsPoleNumerator h μ M U ∧ EqBelow (M+1) U F) ↔
      LiftsThrough h μ M := by
  refine ⟨fun onto ↦ ?_, fun hl F hF ↦ ?_⟩
  · induction M with
    | zero => intro j hj hj'; omega
    | succ M ih =>
      intro j hj hj'
      rcases Nat.eq_or_lt_of_le hj' with rfl | hj''
      · intro f
        obtain ⟨F, hF, hf⟩ := leading _ f
        obtain ⟨U, hU, he⟩ := onto F hF
        exact ⟨U, hU, (PowerSeries.jet_eq_jet_iff.mp he 0 (by omega)).trans hf⟩
      · refine ih (fun F hF ↦ ?_) j hj (by omega)
        obtain ⟨U, hU, he⟩ := onto _ hF.raise
        have ha : AgreeBelow (M+2) U (X*F) := PowerSeries.jet_eq_jet_iff.mp he
        have hz : coeff 0 U = 0 := (ha 0 (by omega)).trans (coeff_zero_X_mul _)
        refine ⟨Series.tail U, hU.tail hz, PowerSeries.jet_eq_jet_iff.mpr ?_⟩
        rw [← x_mul_tail_of_zero hz] at ha
        exact AgreeBelow.of_x_mul_series ha
  · obtain ⟨U,hU,he⟩ := hl.matches_polarClass hF
    exact ⟨U,hU,PowerSeries.jet_eq_jet_iff.mpr he⟩

end FormalNeighborhoods
