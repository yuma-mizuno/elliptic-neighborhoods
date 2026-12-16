module

public import FormalNeighborhoods.DegreeNine.Coefficient.Bounds
public import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# Coefficient recursion for normalized Laurent systems

For a matrix with identity constant term, each coefficient of the solution
is determined by that of the right-hand side and earlier coefficients.
Agreement of the input coefficients in a finite window therefore determines
the solution in the same window.
-/

public section
noncomputable section
namespace DegreeNine

open Matrix Finset

/-- In the normalized cusp system, the nonconstant matrix acts by a finite
convolution involving strictly earlier indices. -/
theorem normalized_system_coeff {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B : Matrix n n (LaurentSeries R)} {x r : n → LaurentSeries R} {L : ℤ}
    (hB : ∀ i j, (1 : WithTop ℤ) ≤ (B i j).orderTop)
    (hx : ∀ j, (L : WithTop ℤ) ≤ (x j).orderTop)
    (hEq : (1+B) *ᵥ x = r) (i : n) (d : ℤ) :
    (x i).coeff d = (r i).coeff d -
      ∑ j, ∑ e ∈ Icc 1 (d-L), (B i j).coeff e * (x j).coeff (d-e) := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hEq
  have h' := congrArg (fun w : n → LaurentSeries R ↦ (w i).coeff d) hEq
  change ((x + B *ᵥ x) i).coeff d = (r i).coeff d at h'
  simp only [Pi.add_apply, HahnSeries.coeff_add, Matrix.mulVec, dotProduct, HahnSeries.coeff_sum]
    at h'
  refine eq_sub_of_add_eq ?_
  convert h' using 2
  exact Finset.sum_congr rfl fun j _ ↦ (LaurentSeries.coeff_mul_eq_sum (hB i j) (hx j) d).symm

/-- Equality of the input coefficients in the finite cutoff region forces
equality of every solution coefficient in that region. -/
theorem normalized_system_coeff_unique {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {B C : Matrix n n (LaurentSeries R)} {x y r s : n → LaurentSeries R} {L U : ℤ}
    (hB : ∀ i j, (1 : WithTop ℤ) ≤ (B i j).orderTop)
    (hC : ∀ i j, (1 : WithTop ℤ) ≤ (C i j).orderTop)
    (hx : ∀ j, (L : WithTop ℤ) ≤ (x j).orderTop)
    (hy : ∀ j, (L : WithTop ℤ) ≤ (y j).orderTop)
    (hEq : (1+B) *ᵥ x = r) (hEq' : (1+C) *ᵥ y = s)
    (hBC : ∀ i j e, 1 ≤ e → e ≤ U-L → (B i j).coeff e = (C i j).coeff e)
    (hrs : ∀ i d, L ≤ d → d ≤ U → (r i).coeff d = (s i).coeff d) :
    ∀ i d, d ≤ U → (x i).coeff d = (y i).coeff d := by
  have hMain (N : ℕ) : ∀ i d, d ≤ U → (d-L).toNat = N → (x i).coeff d = (y i).coeff d := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro i d hd hdN
      by_cases hl : d < L
      · rw [HahnSeries.le_orderTop_iff_forall.mp (hx i) d (by exact_mod_cast hl),
          HahnSeries.le_orderTop_iff_forall.mp (hy i) d (by exact_mod_cast hl)]
      have hld := le_of_not_gt hl
      rw [normalized_system_coeff hB hx hEq, normalized_system_coeff hC hy hEq', hrs i d hld hd]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
      rcases Finset.mem_Icc.mp he with ⟨hl, hu⟩
      rw [hBC i j e hl (by omega), ih (d-e-L).toNat (by omega) j (d-e) (by omega) rfl]
  exact fun i d hd ↦ hMain _ i d hd rfl

end DegreeNine
