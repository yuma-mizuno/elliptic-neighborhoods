module

public import FormalNeighborhoods.Deformation.Substitution

/-!
# Diagonal blocks of weighted triangular maps

Each output row of a weighted triangular map splits into a linear term of equal weight and a term involving lower weights. The separation condition makes the diagonal linear map invertible.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
variable {I : Type} {w : I → ℕ} {f : (I → ℂ) → I → ℂ}

/-- A weighted polynomial map whose rows separate inputs through their own weights. -/
structure Triangular (w : I → ℕ) (f : (I → ℂ) → I → ℂ) where
  positive : ∀ i, 0 < w i
  poly : ∀ i, HasWeight w (w i) (fun x ↦ f x i)
  sep : ∀ m x y, (∀ i, w i ≤ m → f x i = f y i) → ∀ i, w i ≤ m → x i = y i

namespace Triangular
variable (T : Triangular w f)

include T in
theorem split (i : I) :
    ∃ L : (I → ℂ) →ₗ[ℂ] ℂ, (∀ x, L (row w (w i) x) = L x) ∧
      ∀ x, f x i = L x + f (lower w (w i) x) i := by
  obtain ⟨p,hp,ep⟩ := T.poly i
  exact (decompose T.positive hp).imp fun l h ↦ ⟨h.1,fun x ↦ by
    simpa only [ep] using h.2 x⟩

/-- The linear map retaining the equal-weight part of each output of a triangular map. -/
def L : (I → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i ↦ (T.split i).choose

theorem row_L (x : I → ℂ) (i : I) : T.L (row w (w i) x) i = T.L x i :=
  (T.split i).choose_spec.1 x

/-- Each output splits into its equal-weight linear term and the value on the strictly
lower-weight coordinates. -/
theorem formula (x : I → ℂ) (i : I) : f x i = T.L x i + f (lower w (w i) x) i :=
  (T.split i).choose_spec.2 x

theorem L_congr {x y : I → ℂ} (i : I) (h : ∀ j, w j = w i → x j = y j) :
    T.L x i = T.L y i := by
  have he : row w (w i) x = row w (w i) y := by
    funext j; unfold row; split
    · exact h j ‹_›
    · rfl
  rw [← T.row_L x,he,T.row_L]

theorem L_commute (x : I → ℂ) (m : ℕ) : T.L (row w m x) = row w m (T.L x) := by
  funext i
  by_cases h : w i = m
  · subst m
    rw [T.row_L,row,ite_eq_left rfl]
  · have he : T.L (row w m x) i = T.L 0 i :=
      T.L_congr _ fun j hj ↦ by simp [row,hj,h]
    rw [he,map_zero,Pi.zero_apply]
    simp [row,h]

theorem injective : Function.Injective T.L := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  have he (j : I) (hj : w j ≤ w i) : f (row w (w i) x) j = f 0 j := by
    have hz : lower w (w j) (row w (w i) x) = 0 := by
      funext k
      unfold lower row
      split_ifs <;> first | rfl | omega
    rw [T.formula,T.L_commute,hx,hz]
    simp [row]
  simpa [row] using T.sep (w i) _ _ he i le_rfl

variable [Fintype I]

/-- The invertible equal-weight linear map associated with a separating triangular map. -/
def diag : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) :=
  LinearEquiv.ofBijective T.L ⟨T.injective,LinearMap.injective_iff_surjective.mp T.injective⟩

/-- The inverse diagonal equivalence commutes with restriction to one weight. -/
theorem inv_commute (x : I → ℂ) (m : ℕ) :
    T.diag.symm (row w m x) = row w m (T.diag.symm x) := by
  apply T.diag.injective
  rw [LinearEquiv.apply_symm_apply]
  exact ((T.L_commute _ m).trans (congrArg (row w m) (T.diag.apply_symm_apply x))).symm

end Triangular
end FormalNeighborhoods.Deformation
