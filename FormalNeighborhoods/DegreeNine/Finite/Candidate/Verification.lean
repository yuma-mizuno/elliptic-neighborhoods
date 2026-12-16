module

public import FormalNeighborhoods.DegreeNine.Finite.Induction
public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Values
public import FormalNeighborhoods.DegreeNine.Cusp.Coefficients

/-!
# From certified wall rows to the first seven Fourier coefficients

A verified table agrees with the true cusp series through the row cutoffs.
At an independent index its leading exponent and first seven entries give
the corresponding width-one Fourier data after untwisting.
-/

@[expose] public section
noncomputable section
namespace DegreeNine.Finite

open Function Filter
open scoped Topology

/-- The finite candidate has been compared with each actual wall row to the
precision required by the higher rows. -/
def CandidateVerified : Prop :=
  ∀ m ≤ 5, ∀ p : Fin (9*m), ∃ H : WallCusp m p,
    CuspAgree (cutoff m) H.series (candidate m p.val).series

/-- Agreement of the finite matrix equation on the independent rows certifies the proposed wall
table. -/
theorem candidate_verified_of_residuals (RHS : (m : ℕ) → Fin (9*m) → Poly)
    (hRhs : CorrectRHS candidate RHS)
    (hResidual : ∀ m, 2 ≤ m → m ≤ 5 → ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
      CuspAgree (cutoff m) (matrixRow (fun j ↦ candidate m j) m p.val).series (RHS m p).series) :
    CandidateVerified := by
  apply table_agrees_of_residuals candidate RHS _ (fun m _ p ↦ candidate_nonneg m p.val)
    (fun m _ ↦ candidate_reduced m) hRhs hResidual
  intro p
  have he : seedPoly p = candidate 1 (p.val : ℤ) := by
    fin_cases p <;> rfl
  rw [he]
  exact CuspAgree.refl _ _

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
    k H' j r c hPhase hc
  · intro i hi
    rw [hEq i (by omega),hCandidate.1 i hi]
  · intro i
    have hi : (i.val : ℤ) ≤ 6 := by have := i.isLt; omega
    rw [hEq _ (by omega)]
    convert hCandidate.2 i using 2
    ring

end DegreeNine.Finite
