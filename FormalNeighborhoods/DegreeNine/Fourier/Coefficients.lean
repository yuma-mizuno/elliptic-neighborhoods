module

public import Mathlib.Data.Fin.VecNotation

public import FormalNeighborhoods.DegreeNine.Finite.Residual.Certificates
public import FormalNeighborhoods.DegreeNine.Finite.RHS.Basic
public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Verification

/-!
# Leading exponents and coefficients at heights two through five

A single table of rational polynomials passes the residual checks for all
independent rows. Induction first identifies the whole truncated wall with
that table. We then read the seven consecutive coefficients starting at the
actual order of each untwisted Fourier expansion.
-/

public section
noncomputable section
namespace DegreeNine
namespace Finite

theorem candidate_periodic (j : ℕ) (_ : 0 < j) (p : ℤ) :
    candidate j p = candidate j (p % (9*(j : ℤ))) := by
  have he : p % (9*(j : ℤ)) = p - 3 * (j * (3*(p/(9*(j : ℤ))))) := by
    rw [Int.emod_def]; ring
  unfold candidate
  simp only [he,Int.sub_mul_emod_self_left,Int.sub_mul_ediv_left _ _ (by decide : (3 : ℤ) ≠ 0)]

/-- Identification of all candidate rows with Laurent expansions of the
reconstructed walls at the precision needed by the next height. -/
theorem candidate_verified : CandidateVerified :=
  candidate_verified_of_residuals (fun m ↦ normalizedRHS m candidate)
    (normalizedRHS_correct candidate candidate_periodic) candidate_residuals

end Finite
open DegreeNine.Finite

open FormalNeighborhoods (HasLaurentExpansion)

/-- At height 2 and reduced index 0, the leading cusp exponent is $0$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_2_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 2 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 2 0 = walls τ 2 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 2 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![-1/4, 3/2, 3, 4, 9/2, 6, 6] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_zero (m := 2)]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 2)
    (by decide) (by decide) 0 (by decide) 0 0 _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_20
  refine ⟨fun τ ↦ g_eq_wall τ (0 : Fin 2), holomorphic 2 0,
    hasLaurentExpansion_untwist (0 : Fin 2), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 2 and reduced index 1, the leading cusp exponent is $3/4$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_2_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/4 : ℂ) * (τ : ℂ))) * g τ 2 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 2 1 = walls τ 2 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 2 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 1 ∧ (A.order : ℚ) - 1/4 = (3/4) ∧
    ∀ i : Fin 7, A.coeff (1 + (i.val : ℤ)) =
      ((![1, 3, 3, 6, 3, 9, 4] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (1 : Fin 2) (1/4) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 2)
    (by decide) (by decide) 1 (by decide) 1 (3/4) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_21
  refine ⟨fun τ ↦ g_eq_wall τ (1 : Fin 2), holomorphic 2 1,
    hasLaurentExpansion_untwist (1 : Fin 2), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 3 and reduced index 0, the leading cusp exponent is $0$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_3_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 3 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 3 0 = walls τ 3 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 3 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![1/9, -1, 3, 17, 41, 78, 120] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_zero (m := 3)]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 3)
    (by decide) (by decide) 0 (by decide) 0 0 _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_30
  refine ⟨fun τ ↦ g_eq_wall τ (0 : Fin 3), holomorphic 3 0,
    hasLaurentExpansion_untwist (0 : Fin 3), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 3 and reduced index 1, the leading cusp exponent is $5/3$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_3_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/3 : ℂ) * (τ : ℂ))) * g τ 3 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 3 1 = walls τ 3 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 3 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 2 ∧ (A.order : ℚ) - 1/3 = (5/3) ∧
    ∀ i : Fin 7, A.coeff (2 + (i.val : ℤ)) =
      ((![3, 15, 36, 69, 114, 165, 246] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (1 : Fin 3) (1/3) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 3)
    (by decide) (by decide) 1 (by decide) 2 (5/3) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_31
  refine ⟨fun τ ↦ g_eq_wall τ (1 : Fin 3), holomorphic 3 1,
    hasLaurentExpansion_untwist (1 : Fin 3), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 4 and reduced index 0, the leading cusp exponent is $0$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_4_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 4 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 0 = walls τ 4 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![-1/16, 3/4, -27/8, 11/2, 183/2, 693/2, 1829/2] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_zero (m := 4)]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 4)
    (by decide) (by decide) 0 (by decide) 0 0 _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_40
  refine ⟨fun τ ↦ g_eq_wall τ (0 : Fin 4), holomorphic 4 0,
    hasLaurentExpansion_untwist (0 : Fin 4), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 4 and reduced index 1, the leading cusp exponent is $21/8$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_4_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((3/8 : ℂ) * (τ : ℂ))) * g τ 4 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 1 = walls τ 4 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 3 ∧ (A.order : ℚ) - 3/8 = (21/8) ∧
    ∀ i : Fin 7, A.coeff (3 + (i.val : ℤ)) =
      ((![13, 90, 315, 806, 1716, 3195, 5502] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (1 : Fin 4) (3/8) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 4)
    (by decide) (by decide) 1 (by decide) 3 (21/8) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_41
  refine ⟨fun τ ↦ g_eq_wall τ (1 : Fin 4), holomorphic 4 1,
    hasLaurentExpansion_untwist (1 : Fin 4), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 4 and reduced index 2, the leading cusp exponent is $3/2$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_4_2 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/2 : ℂ) * (τ : ℂ))) * g τ 4 2
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 2 = walls τ 4 6) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 2) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 2 ∧ (A.order : ℚ) - 1/2 = (3/2) ∧
    ∀ i : Fin 7, A.coeff (2 + (i.val : ℤ)) =
      ((![-1/4, 9, 297/4, 275, 2901/4, 1575, 5953/2] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (2 : Fin 4) (1/2) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 4)
    (by decide) (by decide) 2 (by decide) 2 (3/2) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_42
  refine ⟨fun τ ↦ g_eq_wall τ (2 : Fin 4), holomorphic 4 2,
    hasLaurentExpansion_untwist (2 : Fin 4), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 5 and reduced index 0, the leading cusp exponent is $0$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_5_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 5 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 0 = walls τ 5 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![1/25, -3/5, 18/5, -49/5, 21/5, 2547/5, 13919/5] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_zero (m := 5)]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 5)
    (by decide) (by decide) 0 (by decide) 0 0 _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_50
  refine ⟨fun τ ↦ g_eq_wall τ (0 : Fin 5), holomorphic 5 0,
    hasLaurentExpansion_untwist (0 : Fin 5), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 5 and reduced index 1, the leading cusp exponent is $18/5$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_5_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((2/5 : ℂ) * (τ : ℂ))) * g τ 5 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 1 = walls τ 5 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 4 ∧ (A.order : ℚ) - 2/5 = (18/5) ∧
    ∀ i : Fin 7, A.coeff (4 + (i.val : ℤ)) =
      ((![68, 600, 2712, 8726, 22746, 51147, 103429] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (1 : Fin 5) (2/5) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 5)
    (by decide) (by decide) 1 (by decide) 4 (18/5) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_51
  refine ⟨fun τ ↦ g_eq_wall τ (1 : Fin 5), holomorphic 5 1,
    hasLaurentExpansion_untwist (1 : Fin 5), ho, ?_, hc⟩
  rw [ho]
  norm_num

/-- At height 5 and reduced index 2, the leading cusp exponent is $12/5$. This gives the leading
coefficient and the six that follow. -/
theorem fourier_5_2 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((3/5 : ℂ) * (τ : ℂ))) * g τ 5 2
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 2 = walls τ 5 6) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 2) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 3 ∧ (A.order : ℚ) - 3/5 = (12/5) ∧
    ∀ i : Fin 7, A.coeff (3 + (i.val : ℤ)) =
      ((![1, 57, 498, 2302, 7557, 20031, 45678] : Fin 7 → ℚ) i : ℂ) := by
  rw [← untwist_eq_exp_mul (2 : Fin 5) (3/5) (by norm_num [phase])]
  dsimp only
  obtain ⟨ho, -, hc⟩ := coefficients_of_verified_table candidate_verified (m := 5)
    (by decide) (by decide) 2 (by decide) 3 (12/5) _ (by decide +kernel) (by decide +kernel)
    (by decide) candidateFirstSeven_52
  refine ⟨fun τ ↦ g_eq_wall τ (2 : Fin 5), holomorphic 5 2,
    hasLaurentExpansion_untwist (2 : Fin 5), ho, ?_, hc⟩
  rw [ho]
  norm_num

end DegreeNine
