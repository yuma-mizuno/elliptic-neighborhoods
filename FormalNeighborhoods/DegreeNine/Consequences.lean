module

public import FormalNeighborhoods.DegreeNine.Plane.Normalization
public import FormalNeighborhoods.DegreeNine.Wall.Reflection
public import FormalNeighborhoods.DegreeNine.Theta.HalfIntegral
public import FormalNeighborhoods.DegreeNine.Completion.Transfer
public import FormalNeighborhoods.DegreeNine.Holomorphic.Basic
public import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Consequences of the plane cubic construction

The normalized lift supplies existence at every height. Spanning by brackets
then gives uniqueness, and the general family theorem gives completion.
-/

public section
noncomputable section
namespace DegreeNine

/-- The recursively reconstructed walls satisfy the obstruction equations, lift every leading
section, and admit a smooth cubic model. -/
theorem reconstruction (τ : ℂ) (hτ : 0 < τ.im) :
    Solves τ hτ (walls τ) ∧ Lifts τ (walls τ) ∧ Nonempty (PlaneModel τ hτ (walls τ)) := by
  obtain ⟨v, h₁, hP, hL⟩ := plane_cubic τ hτ
  have hv : Solves τ hτ v := ⟨h₁, (lifts_iff τ hτ v).mp hL⟩
  have hw : walls τ = v := by
    funext m
    exact walls_eq_below (M := m+1) hv.1 (fun j hj _ ↦ hv.2 j hj) m (Nat.lt_succ_self m)
  rw [hw]
  exact ⟨hv, hL, hP⟩

/-- The reconstructed walls lift at all heights, including height zero. -/
theorem walls_lift_all (τ : ℂ) (hτ : 0 < τ.im) :
    FormalNeighborhoods.LiftsAll (d := data τ hτ) (walls τ) slopeCut :=
  (lifts_iff_liftsAll τ hτ _).mp (reconstruction τ hτ).2.1

/-- The lifting obstruction determines a unique next wall row once the lower rows satisfy the
normalized equations. -/
theorem unique_next (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) (hm : 2 ≤ m)
    (h₁ : w 1 = seed) (prev : ∀ j, 2 ≤ j → j < m → IsNextRow τ hτ w j (w j)) :
    ∃! x, IsNextRow τ hτ w m x := by
  have hn := (isNextRow_congr (walls_eq_below h₁ prev)).mp ((reconstruction τ hτ).1.2 m hm)
  exact ⟨walls τ m, hn, fun _ hx ↦ IsNextRow.unique hm hx hn⟩

/-- The degree-nine reconstruction equations have a unique solution with the prescribed first
wall. -/
theorem unique_solution (τ : ℂ) (hτ : 0 < τ.im) : ∃! w, Solves τ hτ w := by
  obtain ⟨hs, hl, _⟩ := reconstruction τ hτ
  exact ⟨walls τ, hs, fun w hw ↦
    Lifts.eq_of_first hτ ((lifts_iff τ hτ w).mpr hw.2) hl (hw.1.trans hs.1.symm)⟩

/-- Multiplication by the indicated eta power identifies a liftable wall sequence with the
first-row-normalized reconstruction. -/
theorem compare_original (τ : ℂ) (hτ : 0 < τ.im) (h : Walls)
    (initial : ∀ j, ModularForm.eta τ ^ 3 * h 1 j = seed j) (lift : Lifts τ h) :
    ∀ m j, ModularForm.eta τ ^ (3*m) * h m j = walls τ m j := by
  obtain ⟨hs, hl, _⟩ := reconstruction τ hτ
  let w := FormalNeighborhoods.Walls.scaleRows (ModularForm.eta τ ^ 3) h
  have h₁ : w 1 = seed := funext (by simpa [w] using initial)
  have heq : w = walls τ := Lifts.eq_of_first hτ (lifts_scale hτ lift) hl (h₁.trans hs.1.symm)
  intro m j
  rw [← heq, pow_mul]
  rfl

/-- The full wall row is supported on multiples of three and is recovered from the even,
shorter-period reduced row. -/
theorem reduction (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
    atIndex (g τ m) (-p) = atIndex (g τ m) p := by
  obtain ⟨hs, hl, _⟩ := reconstruction τ hτ
  exact reduction_of_walls_lifts τ hτ hs.1 hl m p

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
