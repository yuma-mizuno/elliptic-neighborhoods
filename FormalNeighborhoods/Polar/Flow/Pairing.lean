module

public import FormalNeighborhoods.Polar.Pairing
public import FormalNeighborhoods.Polar.PoleAlgebra

/-!
# Adjointness of polar flows for the residue

The Hamiltonian flow on regular series is adjoint to the inverse flow on polar numerators for the transverse constant-term pairing.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {H G F : Series}

theorem Entire.neg {U : Series} (eU : Entire U) : Entire (-U) := by
  intro j z
  rw [map_neg]
  exact (eU j z).neg

theorem PeriodicSeries.neg {U : Series} (pU : PeriodicSeries U) : PeriodicSeries (-U) := by
  intro j z
  simp only [map_neg, Pi.neg_apply, pU j z]

private theorem transverseCT_sum_series {ι : Type*} (m : ℕ) (S : Finset ι) (G : ι → Series)
    (eG : ∀ i, Entire (G i)) : transverseCT m (∑ i ∈ S, G i) = ∑ i ∈ S, transverseCT m (G i) := by
  simp only [transverseCT, map_sum, Finset.sum_apply]
  exact intervalIntegral.integral_finsetSum (f := fun i (t : ℝ) ↦ coeff m (G i) (t : ℂ))
    (fun i _ ↦ (((eG i).continuous m).comp Complex.continuous_ofReal).intervalIntegrable 0 1)

private theorem transverseCT_smul_rat (m : ℕ) (q : ℚ) (U : Series) :
    transverseCT m (q • U) = q • transverseCT m U := by
  simp only [transverseCT, coeff_smul, Pi.smul_apply]
  simp only [Algebra.smul_def, intervalIntegral.integral_const_mul]

private theorem Entire.rat_smul {U : Series} (eU : Entire U) (q : ℚ) : Entire (q • U) := by
  intro j z
  rw [coeff_smul, Algebra.smul_def]
  exact analyticAt_const.mul (eU j z)

private theorem ad_residue_adjoint (M : ℕ) (eH : Entire H) (pH : PeriodicSeries H)
    (eG : Entire G) (pG : PeriodicSeries G) (eF : Entire F) (pF : PeriodicSeries F) :
    transverseCT M (ad poleDerivative 0 H G * F) = transverseCT M (G * ad poleDerivative M (-H) F) := by
  rw [ad_neg_left, mul_neg]
  have h := transverseCT_ad M eH (eG.mul eF) pH (pG.mul pF)
  have hb := ad_mul H 0 M eG eF
  simp only [Nat.zero_add] at hb
  rw [hb] at h
  rw [show ad poleDerivative 0 H G * F =
      (ad poleDerivative 0 H G * F + G * ad poleDerivative M H F) - G * ad poleDerivative M H F by abel,
    transverseCT_sub _ (by
      rw [← hb]
      exact eH.adPole (eG.mul eF) M) (eG.mul (eH.adPole eF M))]
  change transverseCT M (ad poleDerivative 0 H G * F + G * ad poleDerivative M H F) - _ = _
  rw [show transverseCT M (ad poleDerivative 0 H G * F + G * ad poleDerivative M H F) = 0 by
    simpa only [Nat.zero_add] using h, zero_sub]
  simp [transverseCT, intervalIntegral.integral_neg]

private theorem iterate_residue_adjoint (M i : ℕ) (eH : Entire H) (pH : PeriodicSeries H)
    (eG : Entire G) (pG : PeriodicSeries G) (eF : Entire F) (pF : PeriodicSeries F) :
    transverseCT M (((ad poleDerivative 0 H)^[i] G) * F) =
      transverseCT M (G * ((ad poleDerivative M (-H))^[i] F)) := by
  have pIter (i : ℕ) : PeriodicSeries ((ad poleDerivative M (-H))^[i] F) := by
    induction i with
    | zero => exact pF
    | succ i ih => rw [Function.iterate_succ_apply']; exact pH.neg.adPole ih M
  induction i generalizing G with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply (ad poleDerivative 0 H) i G,
      ih (eH.adPole eG 0) (pH.adPole pG 0),
      ad_residue_adjoint M eH pH eG pG (eH.neg.iterate_ad eF M i) (pIter i),
      Function.iterate_succ_apply' (ad poleDerivative M (-H)) i F]

/-- For the transverse residue pairing, a regular wall flow can be moved to the polar factor with
the opposite Hamiltonian. -/
theorem poleFlow_residue_adjoint (M : ℕ) (eH : Entire H) (pH : PeriodicSeries H)
    (hH : coeff 0 H = 0) (eG : Entire G) (pG : PeriodicSeries G) (eF : Entire F) (pF : PeriodicSeries F) :
    transverseCT M (poleFlow 0 H G * F) = transverseCT M (G * poleFlow M (-H) F) := by
  have hHN : coeff 0 (-H) = 0 := by rw [map_neg, hH, neg_zero]
  have h1 := (poleFlow_jet 0 hH G M).mul (show AgreeBelow (M+1) F F from fun _ _ ↦ rfl)
  have h2 := (show AgreeBelow (M+1) G G from fun _ _ ↦ rfl).mul (poleFlow_jet M hHN F M)
  have he {U V : Series} (h : AgreeBelow (M+1) U V) : transverseCT M U = transverseCT M V := by
    simp only [transverseCT, h M (Nat.lt_succ_self M)]
  rw [he h1, he h2, Finset.sum_mul, Finset.mul_sum,
    transverseCT_sum_series M _ (fun i ↦ divided 0 H G i * F)
      (fun i ↦ ((eH.iterate_ad eG 0 i).rat_smul _).mul eF),
    transverseCT_sum_series M _ (fun i ↦ G * divided M (-H) F i)
      (fun i ↦ eG.mul ((eH.neg.iterate_ad eF M i).rat_smul _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [divided, divided, smul_mul_assoc, mul_smul_comm, transverseCT_smul_rat, transverseCT_smul_rat,
    iterate_residue_adjoint M i eH pH eG pG eF pF]

end FormalNeighborhoods
