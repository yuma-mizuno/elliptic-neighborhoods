module

public import Mathlib.Data.Fin.VecNotation

public import FormalNeighborhoods.DegreeNine.Finite.Residual.Certificates
public import FormalNeighborhoods.DegreeNine.Finite.RHS.Basic
public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Verification
public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Values
public import FormalNeighborhoods.DegreeNine.Cusp.Coefficients
public import FormalNeighborhoods.DegreeNine.Fourier.Rationality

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

open Function Filter
open scoped Topology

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

/-- A certified table determines the leading Fourier phase and the first seven coefficients of
the independent reduced component. -/
theorem coefficients_of_verified_table (hTable : CandidateVerified)
    {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) (k : Fin m) (hk : k.val ≤ m/2)
    (j : ℤ) (r : ℚ) (c : Fin 7 → ℚ)
    (hPhase : phase m k.val + (j : ℚ) = r) (hc : c 0 ≠ 0)
    (hCut : 1080*(j+6) - cuspPhaseShift m k.val (matrixRamification m) ≤ cutoff m)
    (hCandidate : CandidateFirstSeven m k.val
      (1080*j - cuspPhaseShift m k.val (matrixRamification m)) c) :
    (fourier k).order = j ∧ phase m k.val + ((fourier k).order : ℚ) = r ∧
      ∀ i : Fin 7, (fourier k).coeff (j + (i.val : ℤ)) = (c i : ℂ) := by
  let p : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩
  obtain ⟨H,hH⟩ := hTable m hM p
  have hg : (fun q ↦ walls (Periodic.invQParam 1080 q) m p) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun q ↦ g (Periodic.invQParam 1080 q) m k) := by
    exact Eventually.of_forall fun q ↦ (g_eq_wall (Periodic.invQParam 1080 q) k).symm
  let H' := H.congr hg
  have hEq : CuspAgree (cutoff m) H'.series (independentCandidate m k.val).series := by
    rw [← H.series_congr H' hg]
    have he : candidate m (p.val : ℤ) = independentCandidate m k.val := by
      change candidate m ((3*k.val : ℕ) : ℤ) = _
      rw [Int.natCast_mul]
      exact candidate_independent hM (by omega) hk
    simpa only [he] using hH
  apply coefficients_of_wall_series hm (by decide : 0 < (1080 : ℕ)) (matrixRamification_width hm hM)
    k (untwist_mdifferentiable k (holomorphic m k)) (periodic_untwist m k) H' j r c hPhase hc
  · intro i hi
    rw [hEq i (by omega),hCandidate.1 i hi]
  · intro i
    have hi : (i.val : ℤ) ≤ 6 := by have := i.isLt; omega
    rw [hEq _ (by omega)]
    convert hCandidate.2 i using 2
    ring

end Finite
open DegreeNine.Finite

open FormalNeighborhoods (HasLaurentExpansion)

/-- Interpret a certified row in the width-one coordinate used by the explicit components.
The table gives the order after untwisting, so subtract the twist exponent to recover the
leading cusp exponent of the original component. -/
private theorem fourier_component_of_verified_row {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (k : Fin m) (hk : k.val ≤ m/2) (p : Fin (9*m)) (hp : p.val = 3*k.val)
    (j : ℤ) (shift r : ℚ) (c : Fin 7 → ℚ)
    (hShift : -phase m k.val = shift) (hOrder : (j : ℚ) - shift = r) (hc : c 0 ≠ 0)
    (hCut : 1080*(j+6) - cuspPhaseShift m k.val (matrixRamification m) ≤ cutoff m)
    (hCandidate : CandidateFirstSeven m k.val
      (1080*j - cuspPhaseShift m k.val (matrixRamification m)) c) :
    let F (τ : UpperHalfPlane) : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I * ((shift : ℂ) * (τ : ℂ))) * g τ m k
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ m k = walls τ m p) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ m k) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧ A.order = j ∧ (A.order : ℚ) - shift = r ∧
    ∀ i : Fin 7, A.coeff (j + (i.val : ℤ)) = (c i : ℂ) := by
  have hPhase : phase m k.val + (j : ℚ) = r := by
    rw [← hShift, sub_neg_eq_add, add_comm] at hOrder
    exact hOrder
  obtain ⟨ho, hr, hCoeff⟩ :=
    coefficients_of_verified_table candidate_verified hm hM k hk j r c hPhase hc hCut hCandidate
  rw [← untwist_eq_exp_mul k (shift : ℂ) (by exact_mod_cast hShift)]
  have hr' : ((fourier k).order : ℚ) - shift = r := by
    rwa [← hShift, sub_neg_eq_add, add_comm]
  have hWall (τ : UpperHalfPlane) : g τ m k = walls τ m p :=
    (g_eq_wall τ k).trans (congrArg (walls τ m) (Fin.ext hp.symm))
  exact ⟨hWall, holomorphic m k, hasLaurentExpansion_untwist k, ho, hr', hCoeff⟩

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
  simpa only [Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul] using
    fourier_component_of_verified_row (m := 2) (by decide) (by decide) 0 (by decide) 0 (by decide)
      0 0 0 _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_20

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 2) (by decide) (by decide) 1 (by decide) 3 (by decide)
      1 (1/4) (3/4) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_21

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
  simpa only [Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul] using
    fourier_component_of_verified_row (m := 3) (by decide) (by decide) 0 (by decide) 0 (by decide)
      0 0 0 _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_30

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 3) (by decide) (by decide) 1 (by decide) 3 (by decide)
      2 (1/3) (5/3) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_31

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
  simpa only [Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul] using
    fourier_component_of_verified_row (m := 4) (by decide) (by decide) 0 (by decide) 0 (by decide)
      0 0 0 _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_40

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 4) (by decide) (by decide) 1 (by decide) 3 (by decide)
      3 (3/8) (21/8) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_41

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 4) (by decide) (by decide) 2 (by decide) 6 (by decide)
      2 (1/2) (3/2) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_42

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
  simpa only [Rat.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul] using
    fourier_component_of_verified_row (m := 5) (by decide) (by decide) 0 (by decide) 0 (by decide)
      0 0 0 _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_50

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 5) (by decide) (by decide) 1 (by decide) 3 (by decide)
      4 (2/5) (18/5) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_51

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
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    fourier_component_of_verified_row (m := 5) (by decide) (by decide) 2 (by decide) 6 (by decide)
      3 (3/5) (12/5) _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) candidateFirstSeven_52

end DegreeNine
