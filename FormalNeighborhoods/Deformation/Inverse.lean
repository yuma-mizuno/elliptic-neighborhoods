module

public import FormalNeighborhoods.Deformation.Values

/-!
# The inverse parameter map for liftable walls

The values on the theta bracket quotient determine every parameter of a weighted wall family. The inverse parameter map preserves weights and characterizes which wall sequences are in the family.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}

/-- An index specifying a height and a Fourier residue class in that wall row. -/
abbrev WallIndex (d : Data) := Σ m : ℕ, Fin (d.n * m)

namespace WallFamily
variable (F : WallFamily d μ)

/-- The inverse parameter map from values of the wall functionals on quotient representatives. -/
def inv (y : Params d) : Params d := F.triangular.solve y 6

theorem inv_weight (i : ParameterIndex d) :
    HasWeight weight (weight i) (fun y ↦ F.inv y i) :=
  F.triangular.solve_weight 6 i

theorem right (y : Params d) : values (F.wall (F.inv y)) = y :=
  funext fun i ↦ F.triangular.solves y 6 i (weight_bound i)

theorem left (x : Params d) : F.inv (values (F.wall x)) = x := by
  apply funext
  intro i
  exact F.triangular.sep 6 _ _ (fun j _ ↦ congrFun (F.right (values (F.wall x))) j)
    i (weight_bound i)

/-- A wall arises from recovered quotient values precisely when it is liftable and has those
values. -/
theorem image_iff (h : Walls d) (y : Params d) :
    (LiftsAll h μ ∧ ∀ i, values h i = y i) ↔ h = F.wall (F.inv y) := by
  refine ⟨fun ⟨hl,he⟩ ↦ liftsAll_wallValue_injective hl (F.lift _) (fun i ↦
    (he i).trans (congrFun (F.right y).symm i)),?_⟩
  rintro rfl
  exact ⟨F.lift _,fun i ↦ congrFun (F.right y) i⟩

/-- Membership in the wall family at a given parameter is characterized by liftability and inverse
coordinate recovery. -/
theorem preimage_iff (h : Walls d) (t : Params d) :
    h = F.wall t ↔ LiftsAll h μ ∧ t = F.inv (values h) := by
  constructor
  · rintro rfl
    exact ⟨F.lift _,(F.left t).symm⟩
  · rintro ⟨hl,rfl⟩
    exact (F.image_iff h _).mp ⟨hl,fun _ ↦ rfl⟩

theorem param_weight (m : ℕ) (j : Fin (d.n*m)) :
    HasWeight weight m (fun x ↦ F.wall (F.inv x) m j) :=
  subst_weight (y := F.inv) (f := fun t ↦ F.wall t m j) F.inv_weight
    ⟨_,F.homogeneous m j,fun _ ↦ rfl⟩

/-- The wall sequence with coefficients given by the function on all wall indices. -/
def sequence (x : WallIndex d → ℂ) : Walls d := fun m j ↦ x ⟨m,j⟩

theorem wall_weight (i : ParameterIndex d) :
    HasWeight (fun j : WallIndex d ↦ j.1) (weight i)
      (fun x ↦ F.inv (values (sequence x)) i) :=
  subst_weight (y := fun x ↦ values (sequence x))
    (values_weight sequence (fun m j ↦ weight_X (fun u : WallIndex d ↦ u.1) ⟨m,j⟩))
    (F.inv_weight i)

end WallFamily
end FormalNeighborhoods.Deformation
