module

public import FormalNeighborhoods.Deformation.Diagonal

/-!
# Inversion by weight for triangular maps

The weighted diagonal equivalence and lower-weight part determine a solution through any chosen weight. This gives a weighted-homogeneous inverse on a finite parameter space.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable {I : Type} {w : I → ℕ} {f : (I → ℂ) → I → ℂ}
namespace Triangular
variable [Fintype I] (T : Triangular w f)

theorem inv_weight (i : I) : HasWeight w (w i) (fun x ↦ T.diag.symm x i) := by
  classical
  let a j := T.diag.symm (Pi.single j 1) i
  have he (x : I → ℂ) : T.diag.symm x i = ∑ j, a j * row w (w i) x j := by
    have h : (∑ j, row w (w i) x j • (Pi.single j 1 : I → ℂ)) = row w (w i) x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    have hh := congrFun (congrArg T.diag.symm h) i
    rw [T.inv_commute] at hh
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    simpa [a,row,mul_comm] using hh.symm
  simp_rw [he]
  apply weight_sum (F := fun x j ↦ a j * row w (w i) x j)
  intro j
  apply weight_scale
  by_cases h : w j = w i
  · simpa [row,h] using weight_X w j
  · simpa [row,h] using weight_zero w (w i)

/-- The parameter obtained by inverting the triangular map through the indicated weight. -/
def solve (y : I → ℂ) : ℕ → I → ℂ
  | 0 => 0
  | n+1 => solve y n + T.diag.symm (y - f (solve y n))

theorem solve_weight (n : ℕ) (i : I) : HasWeight w (w i) (fun y ↦ T.solve y n i) := by
  induction n generalizing i with
  | zero => exact weight_zero _ _
  | succ n ih =>
    simp only [solve,Pi.add_apply]
    refine weight_add (ih i) (subst_weight (y := fun y ↦ y - f (T.solve y n)) ?_ (T.inv_weight i))
    intro j
    exact weight_sub (weight_X w j)
      (subst_weight (y := fun y ↦ T.solve y n) ih (T.poly j))

/-- The inverse computed through weight `n` solves the original triangular equations in all
weights at most `n`. -/
theorem solves (y : I → ℂ) (n : ℕ) : ∀ i, w i ≤ n → f (T.solve y n) i = y i := by
  induction n with
  | zero =>
    intro i hi
    exact (not_lt_of_ge hi (T.positive i)).elim
  | succ n ih =>
    let x := T.solve y n
    let u := T.diag.symm (y - f x)
    have hu (j : I) (hj : w j ≤ n) : u j = 0 := by
      have hr : row w (w j) (y - f x) = 0 := by
        funext k
        by_cases h : w k = w j
        · simp only [row,ite_eq_left h,Pi.sub_apply,Pi.zero_apply]
          exact sub_eq_zero.mpr (ih k (h.trans_le hj)).symm
        · simp [row,h]
      have h := T.inv_commute (y - f x) (w j)
      rw [hr,map_zero] at h
      simpa [row,u] using congrFun h.symm j
    intro i hi
    have hl : lower w (w i) (x+u) = lower w (w i) x := by
      funext j
      unfold lower
      split
      · rw [Pi.add_apply,hu j (by omega),add_zero]
      · rfl
    have hd : T.L u = y - f x := T.diag.apply_symm_apply _
    change f (x+u) i = _
    rw [T.formula,map_add,Pi.add_apply,hd,Pi.sub_apply,hl,T.formula x]
    abel

end Triangular
end FormalNeighborhoods.Deformation
