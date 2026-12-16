module

public import FormalNeighborhoods.DegreeNine.Wall.Reflection
public import FormalNeighborhoods.DegreeNine.Plane.Reconstruction

/-! # Reduction to the even row of period m -/

public section
noncomputable section
namespace DegreeNine

/-- The full wall row is supported on multiples of three and is recovered from the even,
shorter-period reduced row. -/
theorem reduction (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
    atIndex (g τ m) (-p) = atIndex (g τ m) p := by
  obtain ⟨hs, hl, _⟩ := reconstruction τ hτ
  exact reduction_of_walls_lifts τ hτ hs.1 hl m p

end DegreeNine
