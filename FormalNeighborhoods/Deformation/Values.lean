module

public import FormalNeighborhoods.Deformation.Iteration

/-!
# Values of walls on quotient coordinates

Evaluation against quotient representatives defines weighted parameter coordinates on liftable walls. On a separating wall family this coordinate map is triangular by weight.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
/-- The values of the wall functionals on the chosen theta bracket quotient representatives. -/
def values (h : Walls d) : Params d :=
  fun i ↦ wallValue h (weight i) (quotientRepresentatives d i)

theorem weight_pos (i : ParameterIndex d) : 0 < weight i := Nat.succ_pos _

theorem weight_bound (i : ParameterIndex d) : weight i ≤ 6 := i.1.isLt

theorem values_weight {I : Type} {v : I → ℕ} (H : (I → ℂ) → Walls d)
    (hH : ∀ m j, HasWeight v m (fun x ↦ H x m j)) (i : ParameterIndex d) :
    HasWeight v (weight i) (fun x ↦ values (H x) i) := by
  let c (j : Fin (d.n * weight i)) := (wallGaussian d (weight i) j)⁻¹ *
    (TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0).coord j
      (quotientRepresentatives d i)
  have he (x : I → ℂ) : values (H x) i = ∑ j, c j * H x (weight i) j := by
    erw [values,wallValue,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    erw [LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv]
    unfold c wallGaussian
    ring
  simp_rw [he]
  exact weight_sum (F := fun x j ↦ c j * H x (weight i) j) (fun j ↦ weight_scale (hH _ _) _)

theorem values_cut {h k : Walls d} (hh : LiftsAll h μ) (hk : LiftsAll k μ)
    (he : ∀ i, weight i ≤ m → values h i = values k i) : ∀ n ≤ m, h n = k n :=
  liftsThrough_wallValue_rows_eq (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j) he

/-- Evaluating a weighted wall family on the quotient representatives gives a separating
triangular parameter map. -/
theorem WallFamily.triangular (F : WallFamily d μ) :
    Triangular weight (values ∘ F.wall) where
  positive := weight_pos
  poly := values_weight F.wall (fun m j ↦ ⟨_,F.homogeneous m j,fun _ ↦ rfl⟩)
  sep m x y h i hi := by
    exact F.separate m x y (values_cut (F.lift x) (F.lift y) h) i hi

end FormalNeighborhoods.Deformation
