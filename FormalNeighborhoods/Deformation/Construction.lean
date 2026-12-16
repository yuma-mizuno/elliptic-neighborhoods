module

public import FormalNeighborhoods.Deformation.Separation
public import FormalNeighborhoods.Deformation.PolynomialFamily

/-!
# Deformation input from Jacobian complements

Polynomial representatives of a Jacobian cokernel basis lead to separating wall families with the specified weighted equations.
-/

public section
noncomputable section

namespace FormalNeighborhoods.Deformation

variable {d : Data} {r k : ℕ} {μ : ℝ} {D : ThetaCone d r k}

/-- A wall family presenting the complementary relation perturbations supplies a deformation
input. -/
theorem Complement.input_of_family (C : Complement D)
    {A : (m : ℕ) → Fin (d.n*m) → MvPolynomial (ParameterIndex d) ℂ}
    (hA : ∀ m j, (A m j).IsWeightedHomogeneous weight m)
    (hLift : ∀ t, LiftsAll (evaluateWall A t) μ)
    (hEq : ∀ (t : Params d) (h : Walls d),
      Nonempty (PoleReesPresentation h μ D.w D.x
        (weightedDeformationEquations weight D.R C.P t)) ↔ h = evaluateWall A t) :
    Nonempty (Input μ D) := by
  have hSep (m : ℕ) (s t : Params d)
      (hw : ∀ n ≤ m, evaluateWall A s n = evaluateWall A t n) :
      ∀ i, weight i ≤ m → s i = t i := by
    obtain ⟨P⟩ := (hEq s _).mpr rfl
    obtain ⟨Q⟩ := (hEq t _).mpr rfl
    exact C.parameter_separate s t P Q (equations_homogeneous D C.shape) m hw
  exact ⟨⟨⟨A,hA,hLift,hSep⟩,C.P,C.shape,hEq⟩⟩

end FormalNeighborhoods.Deformation

namespace FormalNeighborhoods

variable {d : Data} {r k : ℕ}

/-- Any low-degree theta cone admits deformation input consisting of a weighted liftable wall
family and perturbations of its relations. -/
theorem ThetaCone.deformation_input (D : ThetaCone d r k) (hn : d.n ≤ 4) (μ : ℝ) :
    Nonempty (Deformation.Input μ D) := by
  obtain ⟨C⟩ := Deformation.exists_complement D hn
  obtain ⟨A,hA,hLift,hEq⟩ := Deformation.exists_family D μ C.P C.shape
  exact C.input_of_family hA hLift hEq

end FormalNeighborhoods
