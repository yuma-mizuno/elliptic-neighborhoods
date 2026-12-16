module

public import FormalNeighborhoods.Theta.Bracket.Exceptional.Rows

/-!
# Exceptional quotients of dimension one

Explicit bracket rows determine the one-dimensional Poisson quotients at the remaining pairs of degree and height.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis Filter ExceptionalBracket
open scoped Topology

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

-- Evaluate the selected rows off the zero divisor and normalize the monomial powers.
local macro "normalize_exceptional_rows" W:ident τ:ident D:ident hz:ident : tactic =>
  `(tactic| (
    simp only [$W:ident, Fin.val_mk, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply]
    all_goals
      simp only [weightedRow_apply ($D $τ) _ _ _ _ _ _ $hz, deriv_monomial _ _ _ $hz]
      norm_num [$D:ident, poleIndex, poleExponentX, poleExponentY, monomial]
    all_goals try first | exact Or.inl True.intro | exact Or.inr True.intro))

private def exceptionalOneFive (τ : UpperHalfPlane) (i : Fin 4) : ThetaPiece (oneDegree τ) 5 :=
  match i.val with
  | 0 => weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 2
  | 1 => weightedRow (oneDegree τ) 1 4 (by decide) (by decide) 0 1
  | 2 => weightedRow (oneDegree τ) 1 4 (by decide) (by decide) 0 2
  | _ => weightedRow (oneDegree τ) 1 4 (by decide) (by decide) 0 3

private theorem exceptionalOneFive_low (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    (exceptionalOneFive τ ⟨0, by decide⟩).val z =
      thetaOne τ z ^ 5 * (4 * cubicA τ * X τ z + 6 * cubicB τ) := by
  normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
  left
  linear_combination 6 * cubic_equation τ hz

private theorem exceptionalOneFive_rows_mem (τ : UpperHalfPlane) (i : Fin 4) :
    exceptionalOneFive τ i ∈ thetaBracketSpan (oneDegree τ) 5 := by
  fin_cases i
  · exact weightedRow_mem (oneDegree τ) 2 3 (by decide) (by decide) 1 2
  · exact weightedRow_mem (oneDegree τ) 1 4 (by decide) (by decide) 0 1
  · exact weightedRow_mem (oneDegree τ) 1 4 (by decide) (by decide) 0 2
  · exact weightedRow_mem (oneDegree τ) 1 4 (by decide) (by decide) 0 3

private theorem exceptionalOneFive_order (τ : UpperHalfPlane) (i : Fin 4) (hi : i.val ≠ 0) :
    meromorphicOrderAt (exceptionalOneFive τ i).val (pole τ) = ↑((5 : ℤ) - (i.val : ℤ) - 2) := by
  fin_cases i
  · exact (hi rfl).elim
  · exact weightedRow_order (oneDegree τ) 1 4 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
  · exact weightedRow_order (oneDegree τ) 1 4 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
  · exact weightedRow_order (oneDegree τ) 1 4 (by decide) (by decide) 0 3 (by change (0 : ℤ) ≠ 4; decide)

private theorem exceptionalOneFive_span_1 (τ : UpperHalfPlane) (i : Fin 1) (j : Fin 4) :
    weightedRow (oneDegree τ) 1 4 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalOneFive τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalOneFive τ))
  have hW (k : Fin 4) : exceptionalOneFive τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (oneDegree τ) 1 4 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (oneDegree τ) 1 4 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 1
  · exact hW 2
  · exact hW 3

private theorem exceptionalOneFive_span_2 (τ : UpperHalfPlane) (i : Fin 2) (j : Fin 3) :
    weightedRow (oneDegree τ) 2 3 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalOneFive τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalOneFive τ))
  have hW (k : Fin 4) : exceptionalOneFive τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 1 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 1 =
      (2 : ℂ) • (exceptionalOneFive τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 2 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 0 2 =
      (2 : ℂ) • (exceptionalOneFive τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 0 =
      (-3 : ℂ) • (exceptionalOneFive τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 1 =
      (-1/2 : ℂ) • (exceptionalOneFive τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (oneDegree τ) 2 3 (by decide) (by decide) 1 2 =
      exceptionalOneFive τ ⟨0, by decide⟩ := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneFive τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalOneFive_span (τ : UpperHalfPlane) :
    thetaBracketSpan (oneDegree τ) 5 = Submodule.span ℂ (Set.range (exceptionalOneFive τ)) := by
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have hc : (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨row (oneDegree τ) 1 4 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalOneFive_span_1 τ i j), rfl⟩
    · exact ⟨row (oneDegree τ) 2 3 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalOneFive_span_2 τ i j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact exceptionalOneFive_rows_mem τ i

theorem finrank_poissonQuotient_five_degree_one (d : Data) (hn : d.n = 1) :
    Module.finrank ℂ (PoissonQuotient d 5) = 1 := by
  cases d with | mk n hpos τ ht =>
    change n = 1 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ, ht⟩
    exact finrank_poissonQuotient_of_exceptional_rows (oneDegree t) 5 (by decide)
      5 rfl (by decide) (exceptionalOneFive t) (exceptionalOneFive_span t) (exceptionalOneFive_low t) (exceptionalOneFive_order t)


private def exceptionalOneSix (τ : UpperHalfPlane) (i : Fin 5) : ThetaPiece (oneDegree τ) 6 :=
  match i.val with
  | 0 => (1/3 : ℂ) • (weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 4) +
      (5/6 : ℂ) • (weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 2)
  | 1 => weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 1
  | 2 => weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 2
  | 3 => weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 3
  | _ => weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 4

private theorem exceptionalOneSix_low (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    (exceptionalOneSix τ ⟨0, by decide⟩).val z =
      thetaOne τ z ^ 6 * (4 * cubicA τ * X τ z + 6 * cubicB τ) := by
  normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
  all_goals linear_combination (thetaOne τ z ^ 6 * (6)) * cubic_equation τ hz

private theorem exceptionalOneSix_rows_mem (τ : UpperHalfPlane) (i : Fin 5) :
    exceptionalOneSix τ i ∈ thetaBracketSpan (oneDegree τ) 6 := by
  fin_cases i
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (weightedRow_mem (oneDegree τ) 1 5 (by decide) (by decide) 0 4))
      (Submodule.smul_mem _ _ (weightedRow_mem (oneDegree τ) 2 4 (by decide) (by decide) 1 2))
  · exact weightedRow_mem (oneDegree τ) 1 5 (by decide) (by decide) 0 1
  · exact weightedRow_mem (oneDegree τ) 1 5 (by decide) (by decide) 0 2
  · exact weightedRow_mem (oneDegree τ) 1 5 (by decide) (by decide) 0 3
  · exact weightedRow_mem (oneDegree τ) 1 5 (by decide) (by decide) 0 4

private theorem exceptionalOneSix_order (τ : UpperHalfPlane) (i : Fin 5) (hi : i.val ≠ 0) :
    meromorphicOrderAt (exceptionalOneSix τ i).val (pole τ) = ↑((6 : ℤ) - (i.val : ℤ) - 2) := by
  fin_cases i
  · exact (hi rfl).elim
  · exact weightedRow_order (oneDegree τ) 1 5 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
  · exact weightedRow_order (oneDegree τ) 1 5 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
  · exact weightedRow_order (oneDegree τ) 1 5 (by decide) (by decide) 0 3 (by change (0 : ℤ) ≠ 4; decide)
  · exact weightedRow_order (oneDegree τ) 1 5 (by decide) (by decide) 0 4 (by change (0 : ℤ) ≠ 5; decide)

private theorem exceptionalOneSix_span_1 (τ : UpperHalfPlane) (i : Fin 1) (j : Fin 5) :
    weightedRow (oneDegree τ) 1 5 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalOneSix τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalOneSix τ))
  have hW (k : Fin 5) : exceptionalOneSix τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (oneDegree τ) 1 5 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 1
  · exact hW 2
  · exact hW 3
  · exact hW 4

private theorem exceptionalOneSix_span_2 (τ : UpperHalfPlane) (i : Fin 2) (j : Fin 4) :
    weightedRow (oneDegree τ) 2 4 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalOneSix τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalOneSix τ))
  have hW (k : Fin 5) : exceptionalOneSix τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 1 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 1 =
      (2 : ℂ) • (exceptionalOneSix τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 2 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 2 =
      (2 : ℂ) • (exceptionalOneSix τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 3 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 0 3 =
      (2 : ℂ) • (exceptionalOneSix τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 0 =
      (-4 : ℂ) • (exceptionalOneSix τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 1 =
      (-1 : ℂ) • (exceptionalOneSix τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 2 =
      (6/5 : ℂ) • (exceptionalOneSix τ ⟨0, by decide⟩) +
      (-2/5 : ℂ) • (exceptionalOneSix τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 3 ∈ S
    have he : weightedRow (oneDegree τ) 2 4 (by decide) (by decide) 1 3 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalOneSix_span_3 (τ : UpperHalfPlane) (i : Fin 3) (j : Fin 3) :
    weightedRow (oneDegree τ) 3 3 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalOneSix τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalOneSix τ))
  have hW (k : Fin 5) : exceptionalOneSix τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 1 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 1 =
      (3 : ℂ) • (exceptionalOneSix τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 2 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 0 2 =
      (3 : ℂ) • (exceptionalOneSix τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 0 =
      (-3 : ℂ) • (exceptionalOneSix τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 1 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 1 2 =
      (6/5 : ℂ) • (exceptionalOneSix τ ⟨0, by decide⟩) +
      (3/5 : ℂ) • (exceptionalOneSix τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 0 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 0 =
      (-3 : ℂ) • (exceptionalOneSix τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 1 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 1 =
      (-6/5 : ℂ) • (exceptionalOneSix τ ⟨0, by decide⟩) +
      (-3/5 : ℂ) • (exceptionalOneSix τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 2 ∈ S
    have he : weightedRow (oneDegree τ) 3 3 (by decide) (by decide) 2 2 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalOneSix τ oneDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalOneSix_span (τ : UpperHalfPlane) :
    thetaBracketSpan (oneDegree τ) 6 = Submodule.span ℂ (Set.range (exceptionalOneSix τ)) := by
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have hc : (a = 1 ∧ b = 5) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 3) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨row (oneDegree τ) 1 5 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalOneSix_span_1 τ i j), rfl⟩
    · exact ⟨row (oneDegree τ) 2 4 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalOneSix_span_2 τ i j), rfl⟩
    · exact ⟨row (oneDegree τ) 3 3 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalOneSix_span_3 τ i j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact exceptionalOneSix_rows_mem τ i

theorem finrank_poissonQuotient_six_degree_one (d : Data) (hn : d.n = 1) :
    Module.finrank ℂ (PoissonQuotient d 6) = 1 := by
  cases d with | mk n hpos τ ht =>
    change n = 1 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ, ht⟩
    exact finrank_poissonQuotient_of_exceptional_rows (oneDegree t) 6 (by decide)
      6 rfl (by decide) (exceptionalOneSix t) (exceptionalOneSix_span t) (exceptionalOneSix_low t) (exceptionalOneSix_order t)


private def exceptionalTwoFour (τ : UpperHalfPlane) (i : Fin 7) : ThetaPiece (twoDegree τ) 4 :=
  match i.val with
  | 0 => (3/4 : ℂ) • (weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 4) +
      (5/4 : ℂ) • (weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 2)
  | 1 => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 1
  | 2 => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 2
  | 3 => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 3
  | 4 => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 4
  | 5 => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 5
  | _ => weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 4

private theorem exceptionalTwoFour_low (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    (exceptionalTwoFour τ ⟨0, by decide⟩).val z =
      thetaOne τ z ^ 8 * (4 * cubicA τ * X τ z + 6 * cubicB τ) := by
  normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
  all_goals linear_combination (thetaOne τ z ^ 8 * (6)) * cubic_equation τ hz

private theorem exceptionalTwoFour_rows_mem (τ : UpperHalfPlane) (i : Fin 7) :
    exceptionalTwoFour τ i ∈ thetaBracketSpan (twoDegree τ) 4 := by
  fin_cases i
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 4))
      (Submodule.smul_mem _ _ (weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 1 2))
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 1
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 2
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 3
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 4
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 0 5
  · exact weightedRow_mem (twoDegree τ) 1 3 (by decide) (by decide) 1 4

private theorem exceptionalTwoFour_order (τ : UpperHalfPlane) (i : Fin 7) (hi : i.val ≠ 0) :
    meromorphicOrderAt (exceptionalTwoFour τ i).val (pole τ) = ↑((8 : ℤ) - (i.val : ℤ) - 2) := by
  fin_cases i
  · exact (hi rfl).elim
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 0 3 (by change (0 : ℤ) ≠ 4; decide)
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 0 4 (by change (0 : ℤ) ≠ 5; decide)
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 0 5 (by change (0 : ℤ) ≠ 6; decide)
  · exact weightedRow_order (twoDegree τ) 1 3 (by decide) (by decide) 1 4 (by change (6 : ℤ) ≠ 5; decide)

private theorem exceptionalTwoFour_span_1 (τ : UpperHalfPlane) (i : Fin 2) (j : Fin 6) :
    weightedRow (twoDegree τ) 1 3 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalTwoFour τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalTwoFour τ))
  have hW (k : Fin 7) : exceptionalTwoFour τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 1
  · exact hW 2
  · exact hW 3
  · exact hW 4
  · exact hW 5
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 0 =
      (-3 : ℂ) • (exceptionalTwoFour τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 1 =
      (-1 : ℂ) • (exceptionalTwoFour τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 2 =
      (4/5 : ℂ) • (exceptionalTwoFour τ ⟨0, by decide⟩) +
      (-3/5 : ℂ) • (exceptionalTwoFour τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 3 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 3 =
      (-1/3 : ℂ) • (exceptionalTwoFour τ ⟨5, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 6
  · change weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 5 ∈ S
    have he : weightedRow (twoDegree τ) 1 3 (by decide) (by decide) 1 5 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalTwoFour_span_2 (τ : UpperHalfPlane) (i : Fin 4) (j : Fin 4) :
    weightedRow (twoDegree τ) 2 2 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalTwoFour τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalTwoFour τ))
  have hW (k : Fin 7) : exceptionalTwoFour τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 1 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 1 =
      (2 : ℂ) • (exceptionalTwoFour τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 2 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 2 =
      (2 : ℂ) • (exceptionalTwoFour τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 3 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 0 3 =
      (2 : ℂ) • (exceptionalTwoFour τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 0 =
      (-2 : ℂ) • (exceptionalTwoFour τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 1 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 2 =
      (4/5 : ℂ) • (exceptionalTwoFour τ ⟨0, by decide⟩) +
      (2/5 : ℂ) • (exceptionalTwoFour τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 3 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 1 3 =
      (2/3 : ℂ) • (exceptionalTwoFour τ ⟨5, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 0 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 0 =
      (-2 : ℂ) • (exceptionalTwoFour τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 1 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 1 =
      (-4/5 : ℂ) • (exceptionalTwoFour τ ⟨0, by decide⟩) +
      (-2/5 : ℂ) • (exceptionalTwoFour τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 2 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 2 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 3 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 2 3 =
      (-2 : ℂ) • (exceptionalTwoFour τ ⟨6, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 0 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 0 =
      (-2 : ℂ) • (exceptionalTwoFour τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 1 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 1 =
      (-2/3 : ℂ) • (exceptionalTwoFour τ ⟨5, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 2 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 2 =
      (2 : ℂ) • (exceptionalTwoFour τ ⟨6, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 3 ∈ S
    have he : weightedRow (twoDegree τ) 2 2 (by decide) (by decide) 3 3 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalTwoFour τ twoDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalTwoFour_span (τ : UpperHalfPlane) :
    thetaBracketSpan (twoDegree τ) 4 = Submodule.span ℂ (Set.range (exceptionalTwoFour τ)) := by
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have hc : (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨row (twoDegree τ) 1 3 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalTwoFour_span_1 τ i j), rfl⟩
    · exact ⟨row (twoDegree τ) 2 2 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalTwoFour_span_2 τ i j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact exceptionalTwoFour_rows_mem τ i

theorem finrank_poissonQuotient_four_degree_two (d : Data) (hn : d.n = 2) :
    Module.finrank ℂ (PoissonQuotient d 4) = 1 := by
  cases d with | mk n hpos τ ht =>
    change n = 2 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ, ht⟩
    exact finrank_poissonQuotient_of_exceptional_rows (twoDegree t) 4 (by decide)
      8 rfl (by decide) (exceptionalTwoFour t) (exceptionalTwoFour_span t) (exceptionalTwoFour_low t) (exceptionalTwoFour_order t)


private def exceptionalThreeThree (τ : UpperHalfPlane) (i : Fin 8) : ThetaPiece (threeDegree τ) 3 :=
  match i.val with
  | 0 => (1/3 : ℂ) • (weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 4) +
      (5/3 : ℂ) • (weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 2)
  | 1 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 1
  | 2 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 2
  | 3 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 3
  | 4 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 4
  | 5 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 5
  | 6 => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 4
  | _ => weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 5

private theorem exceptionalThreeThree_low (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    (exceptionalThreeThree τ ⟨0, by decide⟩).val z =
      thetaOne τ z ^ 9 * (4 * cubicA τ * X τ z + 6 * cubicB τ) := by
  normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
  all_goals linear_combination (thetaOne τ z ^ 9 * (6)) * cubic_equation τ hz

private theorem exceptionalThreeThree_rows_mem (τ : UpperHalfPlane) (i : Fin 8) :
    exceptionalThreeThree τ i ∈ thetaBracketSpan (threeDegree τ) 3 := by
  fin_cases i
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 4))
      (Submodule.smul_mem _ _ (weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 1 2))
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 1
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 2
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 3
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 4
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 0 5
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 1 4
  · exact weightedRow_mem (threeDegree τ) 1 2 (by decide) (by decide) 1 5

private theorem exceptionalThreeThree_order (τ : UpperHalfPlane) (i : Fin 8) (hi : i.val ≠ 0) :
    meromorphicOrderAt (exceptionalThreeThree τ i).val (pole τ) = ↑((9 : ℤ) - (i.val : ℤ) - 2) := by
  fin_cases i
  · exact (hi rfl).elim
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 0 3 (by change (0 : ℤ) ≠ 4; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 0 4 (by change (0 : ℤ) ≠ 5; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 0 5 (by change (0 : ℤ) ≠ 6; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 1 4 (by change (4 : ℤ) ≠ 5; decide)
  · exact weightedRow_order (threeDegree τ) 1 2 (by decide) (by decide) 1 5 (by change (4 : ℤ) ≠ 6; decide)

private theorem exceptionalThreeThree_span_1 (τ : UpperHalfPlane) (i : Fin 3) (j : Fin 6) :
    weightedRow (threeDegree τ) 1 2 (by decide) (by decide) i j ∈
      Submodule.span ℂ (Set.range (exceptionalThreeThree τ)) := by
  let S := Submodule.span ℂ (Set.range (exceptionalThreeThree τ))
  have hW (k : Fin 8) : exceptionalThreeThree τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  fin_cases i <;> fin_cases j
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 0 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 0 0 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 1
  · exact hW 2
  · exact hW 3
  · exact hW 4
  · exact hW 5
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 0 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 0 =
      (-2 : ℂ) • (exceptionalThreeThree τ ⟨1, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 1 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 1 =
      (-1/2 : ℂ) • (exceptionalThreeThree τ ⟨3, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 2 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 2 =
      (3/5 : ℂ) • (exceptionalThreeThree τ ⟨0, by decide⟩) +
      (-1/5 : ℂ) • (exceptionalThreeThree τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 3 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 1 3 =
      0 := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · exact hW 6
  · exact hW 7
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 0 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 0 =
      (-2 : ℂ) • (exceptionalThreeThree τ ⟨2, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 1 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 1 =
      (-3/5 : ℂ) • (exceptionalThreeThree τ ⟨0, by decide⟩) +
      (-4/5 : ℂ) • (exceptionalThreeThree τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 2 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 2 =
      (-(cubicA τ)/2 : ℂ) • (exceptionalThreeThree τ ⟨1, by decide⟩) +
      (-1/2 : ℂ) • (exceptionalThreeThree τ ⟨5, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 3 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 3 =
      (-2 : ℂ) • (exceptionalThreeThree τ ⟨6, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals first | (left; ring; done) | (right; ring; done) | ring
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 4 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 4 =
      ((cubicB τ) : ℂ) • (exceptionalThreeThree τ ⟨1, by decide⟩) +
      ((cubicA τ)/4 : ℂ) • (exceptionalThreeThree τ ⟨3, by decide⟩) +
      (-1/2 : ℂ) • (exceptionalThreeThree τ ⟨7, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals linear_combination (thetaOne τ z ^ 9 * (-2*(Y τ z))) * cubic_equation τ hz
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem
  · change weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 5 ∈ S
    have he : weightedRow (threeDegree τ) 1 2 (by decide) (by decide) 2 5 =
      (3*(cubicA τ)/5 : ℂ) • (exceptionalThreeThree τ ⟨0, by decide⟩) +
      (2*(cubicB τ) : ℂ) • (exceptionalThreeThree τ ⟨2, by decide⟩) +
      (4*(cubicA τ)/5 : ℂ) • (exceptionalThreeThree τ ⟨4, by decide⟩) := by
      apply thetaPiece_eq_off
      intro z hz
      normalize_exceptional_rows exceptionalThreeThree τ threeDegree hz
      all_goals linear_combination (thetaOne τ z ^ 9 * (-2*(cubicA τ) - 6*(X τ z)^2)) * cubic_equation τ hz
    rw [he]
    repeat' first | exact S.zero_mem | exact hW _ | apply S.add_mem | apply S.smul_mem

private theorem exceptionalThreeThree_span (τ : UpperHalfPlane) :
    thetaBracketSpan (threeDegree τ) 3 = Submodule.span ℂ (Set.range (exceptionalThreeThree τ)) := by
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have hc : (a = 1 ∧ b = 2) := by omega
    rcases hc with ⟨rfl, rfl⟩
    · exact ⟨row (threeDegree τ) 1 2 ha hb i j, row_mem_of_weightedRow_mem ha hb i j (exceptionalThreeThree_span_1 τ i j), rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact exceptionalThreeThree_rows_mem τ i

theorem finrank_poissonQuotient_three_degree_three (d : Data) (hn : d.n = 3) :
    Module.finrank ℂ (PoissonQuotient d 3) = 1 := by
  cases d with | mk n hpos τ ht =>
    change n = 3 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ, ht⟩
    exact finrank_poissonQuotient_of_exceptional_rows (threeDegree t) 3 (by decide)
      9 rfl (by decide) (exceptionalThreeThree t) (exceptionalThreeThree_span t) (exceptionalThreeThree_low t) (exceptionalThreeThree_order t)

end

end FormalNeighborhoods
