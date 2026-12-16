module

public import FormalNeighborhoods.DegreeNine.Finite.Residual.Five

/-!
# Residual identities for the independent wall rows

The finite matrix applied to the candidate equals the normalized obstruction
through the required cutoff on every independent row at heights two through
five. The reduction symmetries identify the remaining rows.
-/

public section
namespace DegreeNine.Finite

/-- The selected bracket matrix and normalized obstruction agree through
the full precision window in each independent component. -/
theorem candidate_residuals : ∀ m, 2 ≤ m → m ≤ 5 → ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
    CuspAgree (cutoff m) (matrixRow (fun j ↦ candidate m j) m p.val).series
      (normalizedRHS m candidate p).series := by
  rintro m hm hM p ⟨k,hk,hp⟩
  apply residual_agrees
  have hh : 3*k < 9*m := hp ▸ p.isLt
  have he : p = ⟨3*k,hh⟩ := Fin.ext hp
  rw [he]
  interval_cases m <;> norm_num at hk <;> interval_cases k
  · exact residual_2_0
  · exact residual_2_1
  · exact residual_3_0
  · exact residual_3_1
  · exact residual_4_0
  · exact residual_4_1
  · exact residual_4_2
  · exact residual_5_0
  · exact residual_5_1
  · exact residual_5_2

end DegreeNine.Finite
