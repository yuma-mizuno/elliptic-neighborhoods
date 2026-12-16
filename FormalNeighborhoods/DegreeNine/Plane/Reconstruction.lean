module

public import FormalNeighborhoods.DegreeNine.Plane.Normalization
public import FormalNeighborhoods.DegreeNine.Reconstruction

/-! # Existence and uniqueness of the normalized walls -/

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

end DegreeNine
