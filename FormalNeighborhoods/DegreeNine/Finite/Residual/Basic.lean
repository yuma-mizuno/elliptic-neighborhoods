module

public import FormalNeighborhoods.DegreeNine.Finite.Candidate.Basic
public import FormalNeighborhoods.DegreeNine.Finite.Matrix.Algorithm
public import FormalNeighborhoods.DegreeNine.Finite.RHS.Algorithm

/-!
# Residuals for the independent rows at heights two and three

The residual is the difference of the finite normalized matrix product and
the obstruction computed from lower wall rows. Its vanishing certifies the
candidate on the displayed coefficient window.
-/

@[expose] public section
namespace DegreeNine.Finite

/-- Compare the two independently constructed polynomials by subtracting
them. The test only needs to recognize the empty coefficient list. -/
def residualZero (m : ℕ) (p : Fin (9*m)) : Bool :=
  let L := matrixRow (fun j ↦ candidate m j) m p.val
  let R := normalizedRHS m candidate p
  (L.add (R.shift 0 (-1) 1)).terms.isEmpty

/-- A zero finite residual implies agreement of the two Laurent series through the test cutoff. -/
theorem residual_agrees {m : ℕ} {p : Fin (9*m)} (h : residualZero m p = true) :
    CuspAgree (cutoff m) (matrixRow (fun j ↦ candidate m j) m p.val).series
      (normalizedRHS m candidate p).series := by
  let L := matrixRow (fun j ↦ candidate m j) m p.val
  let R := normalizedRHS m candidate p
  have he : (L.add (R.shift 0 (-1) 1)).series = 0 := Poly.series_of_empty h
  rw [Poly.series_add,Poly.series_shift,Int.cast_neg,Int.cast_one,Nat.cast_one,div_one,
    HahnSeries.single_neg,HahnSeries.single_zero_one,neg_mul,one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  change CuspAgree (cutoff m) L.series R.series
  rw [he]
  exact CuspAgree.refl _ _

-- Keep kernel computations sequential to bound peak memory during lake build.
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

theorem residual_2_0 : residualZero 2 ⟨0,by decide⟩ = true := by decide +kernel

theorem residual_2_1 : residualZero 2 ⟨3,by decide⟩ = true := by decide +kernel

theorem residual_3_0 : residualZero 3 ⟨0,by decide⟩ = true := by decide +kernel

theorem residual_3_1 : residualZero 3 ⟨3,by decide⟩ = true := by decide +kernel

end DegreeNine.Finite
