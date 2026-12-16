module

public import FormalNeighborhoods.DegreeNine.Completion.Transfer
public import FormalNeighborhoods.DegreeNine.Holomorphic.Basic
public import FormalNeighborhoods.DegreeNine.Plane.Reconstruction

/-! # Holomorphy and completion of the reconstructed rows -/

public section
noncomputable section
namespace DegreeNine

/-- Each component of the reconstructed reduced wall vector is holomorphic on the upper
half-plane. -/
theorem holomorphic (m : ℕ) (k : Fin m) :
    AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet :=
  holomorphic_of_solves (fun τ hτ ↦ (reconstruction τ hτ).1) m k

/-- There is a unique analytic family satisfying the triangular lower-variable equations and
their holomorphic normalization. -/
theorem unique_completion : ∃! H, IsCompletion H :=
  unique_completion_of_holomorphic holomorphic

/-- The chosen completion satisfies the normalized differential equation and the locally uniform
lower-end limit. -/
theorem completed_spec : IsCompletion completed :=
  completed_spec_of_exists unique_completion.exists

/-- Both the completed and holomorphic first rows are the constant unit row. -/
theorem first_level (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) :
    completed τ u 1 = 1 ∧ g τ 1 = 1 :=
  first_level_of_completion completed_spec τ u hτ hu

/-- The conjugate-diagonal completion has the stated antiholomorphic derivative at each height. -/
theorem diagonal_anomaly (m : ℕ) : DiagonalEquation m :=
  diagonal_anomaly_of_completion completed_spec m

end DegreeNine
