module

public import FormalNeighborhoods.DegreeNine.Finite.Induction
public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Basic

/-!
# Certification of the candidate wall table

A verified table agrees with the true cusp series through the row cutoffs.
-/

@[expose] public section
noncomputable section
namespace DegreeNine.Finite

/-- The table satisfies the support and symmetry conditions of the reduced wall rows. -/
theorem candidate_reduced (m : ℕ) :
    CuspReduced (fun p : Fin (9*m) ↦ (candidate m (p.val : ℤ)).series) := by
  intro p
  rcases canonicalIndex_independent p with ⟨k,hk,hp⟩
  have hm₀ : 0 < m := by have := p.isLt; omega
  change (candidate m (p.val : ℤ)).series =
    if 3 ∣ p.val then (candidate m ((canonicalIndex p).val : ℤ)).series else 0
  by_cases hm : m ≤ 5
  · have hRep : candidate m ((canonicalIndex p).val : ℤ) = independentCandidate m k := by
      rw [hp, Int.natCast_mul]
      exact candidate_independent hm hm₀ hk
    have hIndex : min ((p.val/3)%m) (m-((p.val/3)%m)) = k := by
      change 3 * min ((p.val/3)%m) (m-((p.val/3)%m)) = 3*k at hp
      omega
    rw [candidate_nat, hRep, hIndex]
    by_cases h : 3 ∣ p.val
    · rw [ite_eq_left h, ite_eq_left ⟨hm,h⟩]
    · simp [h,hm]
  · simp [candidate,hm]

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

end DegreeNine.Finite
