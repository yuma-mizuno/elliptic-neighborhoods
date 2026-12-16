module

public import FormalNeighborhoods.DegreeNine.Plane.Normalization
public import FormalNeighborhoods.DegreeNine.Wall.Reflection
public import FormalNeighborhoods.DegreeNine.Theta.HalfIntegral
public import FormalNeighborhoods.DegreeNine.Completion.Transfer
public import FormalNeighborhoods.DegreeNine.Holomorphic.Basic
public import FormalNeighborhoods.Completion.Family

/-!
# Consequences of the plane cubic construction

The normalized lift supplies existence at every height. Spanning by brackets
then gives uniqueness, and the general family theorem gives completion.
-/

public section
noncomputable section
namespace DegreeNine

/-- The lifting obstruction determines a unique next wall row once the lower rows satisfy the
normalized equations. -/
theorem unique_next (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) (hm : 2 ≤ m)
    (h₁ : w 1 = seed) (prev : ∀ j, 2 ≤ j → j < m → IsNextRow τ hτ w j (w j)) :
    ∃! x, IsNextRow τ hτ w m x :=
  unique_next_of_brackets_span_lifts_iff_plane_cubic (bracketsSpan τ hτ) (lifts_iff τ hτ)
    (plane_cubic τ hτ) w m hm h₁ prev

/-- The degree-nine reconstruction equations have a unique solution with the prescribed first
wall. -/
theorem unique_solution (τ : ℂ) (hτ : 0 < τ.im) : ∃! w, Solves τ hτ w :=
  unique_solution_of_brackets_span_lifts_iff_plane_cubic (bracketsSpan τ hτ) (lifts_iff τ hτ)
    (plane_cubic τ hτ)

/-- The recursively reconstructed walls satisfy the obstruction equations, lift every leading
section, and admit a smooth cubic model. -/
theorem reconstruction (τ : ℂ) (hτ : 0 < τ.im) :
    Solves τ hτ (walls τ) ∧ Lifts τ (walls τ) ∧ Nonempty (PlaneModel τ hτ (walls τ)) :=
  reconstruction_of_brackets_span_lifts_iff_plane_cubic (bracketsSpan τ hτ) (lifts_iff τ hτ)
    (plane_cubic τ hτ)

/-- Multiplication by the indicated eta power identifies a liftable wall sequence with the
first-row-normalized reconstruction. -/
theorem compare_original (τ : ℂ) (hτ : 0 < τ.im) (h : Walls)
    (initial : ∀ j, ModularForm.eta τ ^ 3 * h 1 j = seed j) (lift : Lifts τ h) :
    ∀ m j, ModularForm.eta τ ^ (3*m) * h m j = walls τ m j :=
  compare_original_of_brackets_span_lifts_iff_plane_cubic (bracketsSpan τ hτ) (lifts_iff τ hτ)
    (plane_cubic τ hτ) h initial lift

/-- The full wall row is supported on multiples of three and is recovered from the even,
shorter-period reduced row. -/
theorem reduction (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
    atIndex (g τ m) (-p) = atIndex (g τ m) p :=
  reduction_of_plane_cubic τ hτ (plane_cubic τ hτ) m p

/-- Each component of the reconstructed reduced wall vector is holomorphic on the upper
half-plane. -/
theorem holomorphic (m : ℕ) (k : Fin m) :
    AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet :=
  holomorphic_of_plane_cubic plane_cubic m k

theorem unique_completion_of_holomorphic
    (hol : ∀ m k, AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet) :
    ∃! H, IsCompletion H :=
  unique_completion_of_family_completion hol
    (fun F ↦ (FormalNeighborhoods.existsUnique_familyCompletion F).exists)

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
