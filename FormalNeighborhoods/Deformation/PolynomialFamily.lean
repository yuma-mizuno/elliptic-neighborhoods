module

public import FormalNeighborhoods.Analytic.Rees.Family
public import FormalNeighborhoods.Deformation.Analytic.Family

/-!
# Existence of polynomial deformation families

A family of homogeneous relation variations gives a polynomial family of liftable walls realizing the associated deformed equations.
-/

public section
noncomputable section

namespace FormalNeighborhoods.Deformation
open MvPolynomial

variable {d : Data} {r k : ℕ}

/-- The polynomial relation perturbations of a Jacobian complement admit a liftable family of wall
sequences. -/
theorem exists_family (D : ThetaCone d r k) (μ : ℝ)
    (P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ)
    (hP : ∀ i j, (weight i ≤ D.e j ∧
      IsWeightedHomogeneous D.w (P i j) (D.e j-weight i)) ∨ P i j = 0) :
    ∃ A : (m : ℕ) → Fin (d.n*m) → MvPolynomial (ParameterIndex d) ℂ,
      (∀ m j, IsWeightedHomogeneous weight (A m j) m) ∧
      (∀ t, LiftsAll (evaluateWall A t) μ) ∧
      ∀ (t : Params d) (h : Walls d),
        Nonempty (PoleReesPresentation h μ D.w D.x
          (weightedDeformationEquations weight D.R P t)) ↔ h = evaluateWall A t := by
  obtain ⟨L,T,U,ha,ht⟩ := D.exists_equationDeckVolume_family
    (weightedDeformationEquations weight D.R P) (equations_analytic D P)
    (equations_homogeneous D hP) (equations_specialize D P)
  exact family_of_deck_volume D μ P hP L T U ha ht

end FormalNeighborhoods.Deformation
