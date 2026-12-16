module

public import FormalNeighborhoods.Polar.Residue

/-! Skew-symmetry from invariance of the residue. The product of the two
defects has order at least a+b+2 and disappears before integration. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

variable {d : Data} {h : Walls d} {μ : ℝ} {a M : ℕ} {ss : List ℚ} {F : Series}

theorem IsPolarClass.defect (hF : IsPolarClass h μ a F) (hs : IsSlopeList d μ M ss)
    (ha : a ≤ M) : AgreeBelow (a+1) (poleStandardStep h ss a F - F) 0 := by
  obtain ⟨tt, ht⟩ := exists_isSlopeList d μ a
  have he := PowerSeries.jet_eq_jet_iff.mp (hF.2.2.2 tt ht)
  intro j hj
  rw [map_sub, poleStandardStep_agree_of_le h hs ht ha a F j hj, he j hj, sub_self, map_zero]

theorem transverseCT_sub (m : ℕ) {U V : Series} (eU : Entire U) (eV : Entire V) :
    transverseCT m (U - V) = transverseCT m U - transverseCT m V := by
  simp only [transverseCT, map_sub, Pi.sub_apply]
  exact intervalIntegral.integral_sub
    (((eU.continuous m).comp Complex.continuous_ofReal).intervalIntegrable _ _)
    (((eV.continuous m).comp Complex.continuous_ofReal).intervalIntegrable _ _)

/-- Interchanging the two polar classes negates the obstruction pairing, with their pole orders
interchanged. -/
theorem polarPair_skew (h : Walls d) (μ : ℝ) (a b : ℕ)
    {ss : List ℚ} (hs : IsSlopeList d μ (a + b) ss)
    {F H : Series} (hF : IsPolarClass h μ a F) (hH : IsPolarClass h μ b H) :
    polarPair h a b ss F H = -polarPair h b a ss H F := by
  let P := poleStandardStep h ss a F
  let Q := poleStandardStep h ss b H
  have eP : Entire P := hF.1.poleStandardStep h ss a
  have eQ : Entire Q := hH.1.poleStandardStep h ss b
  have h₀ : coeff (a+b) ((P-F)*(Q-H)) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have he := Finset.mem_antidiagonal.mp hj
    by_cases hj' : j.1 < a+1
    · rw [hF.defect hs (by omega) j.1 hj', map_zero, zero_mul]
    · rw [hH.defect hs (by omega) j.2 (by omega), map_zero, mul_zero]
  have e : transverseCT (a+b) ((P-F)*H - (-( (Q-H)*F ))) =
      transverseCT (a+b) (P*Q - F*H) := by
    rw [show (P-F)*H - (-((Q-H)*F)) = P*Q - F*H - (P-F)*(Q-H) by ring]
    simp only [transverseCT, map_sub, h₀, sub_zero]
  have hct : transverseCT (a+b) (P*Q) = transverseCT (a+b) (F*H) := by
    rw [← poleStandardStep_mul h ss a b hF.1 hH.1]
    exact transverseCT_poleStandardStep h ss _ (hF.1.mul hH.1) (hF.2.1.mul hH.2.1)
  have hn {U : Series} (eU : Entire U) : Entire (-U) := by
    intro j z
    rw [map_neg]
    exact (eU j z).neg
  have hneg (U : Series) : transverseCT (a+b) (-U) = -transverseCT (a+b) U := by
    simp [transverseCT, intervalIntegral.integral_neg]
  rw [transverseCT_sub _ (eP.mul eQ) (hF.1.mul hH.1), hct, sub_self,
    transverseCT_sub _ ((eP.sub hF.1).mul hH.1) (hn ((eQ.sub hH.1).mul hF.1)),
    hneg, sub_eq_zero] at e
  rw [polarPair, polarPair, Nat.add_comm b a]
  exact e

end FormalNeighborhoods
