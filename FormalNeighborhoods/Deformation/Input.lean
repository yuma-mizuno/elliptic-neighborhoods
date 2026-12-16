module

public import FormalNeighborhoods.Analytic.Rees.Defs
public import FormalNeighborhoods.Theta.Presentation.Defs
public import FormalNeighborhoods.Theta.LiftableWalls
public import FormalNeighborhoods.Completion.Polynomial

/-!
# Polynomial wall families and equation data

A weighted wall family has liftable values and separates parameters up to the corresponding weight. The deformation input also identifies its walls with presentations of the pole filtration by weighted equations.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}


/-- The positive height of the bracket quotient that indexes a deformation parameter. -/
def weight (i : ParameterIndex d) : ℕ := i.1.val + 1

/-- The complex parameter space with coordinates indexed by the bracket quotients in heights one
through six. -/
abbrev Params (d : Data) := ParameterIndex d → ℂ

/-- The wall sequence obtained by evaluating a family of coefficient polynomials at a parameter. -/
def evaluateWall (A : (m : ℕ) → Fin (d.n * m) → MvPolynomial (ParameterIndex d) ℂ)
    (t : Params d) : Walls d := fun m j ↦ eval t (A m j)

/-- A weighted-homogeneous polynomial family of liftable walls that separates parameters through
each weight. -/
structure WallFamily (d : Data) (μ : ℝ) where
  A : (m : ℕ) → Fin (d.n * m) → MvPolynomial (ParameterIndex d) ℂ
  homogeneous : ∀ m j, IsWeightedHomogeneous weight (A m j) m
  lift : ∀ t, LiftsAll (evaluateWall A t) μ
  separate : ∀ (m : ℕ) (s t : Params d),
    (∀ n ≤ m, evaluateWall A s n = evaluateWall A t n) →
      ∀ i, weight i ≤ m → s i = t i

/-- The wall sequence of a family at the specified parameter. -/
abbrev WallFamily.wall (F : WallFamily d μ) (t : Params d) := evaluateWall F.A t

/-- A wall family together with homogeneous perturbations of the relations that present the
associated pole filtrations. -/
structure Input (μ : ℝ) (D : ThetaCone d r k) extends WallFamily d μ where
  P : ParameterIndex d → Fin k → MvPolynomial (Fin r) ℂ
  shape : ∀ i j, (weight i ≤ D.e j ∧
    IsWeightedHomogeneous D.w (P i j) (D.e j - weight i)) ∨ P i j = 0
  equiv : ∀ (t : Params d) (h : Walls d),
    Nonempty (PoleReesPresentation h μ D.w D.x
      (weightedDeformationEquations weight D.R P t)) ↔ h = evaluateWall A t

end FormalNeighborhoods.Deformation
