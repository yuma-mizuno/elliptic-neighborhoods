module

public import FormalNeighborhoods.DegreeNine.Plane.Reconstruction
public import Mathlib.NumberTheory.ModularForms.DedekindEta

/-! # Comparison with the eta-normalized walls -/

public section
noncomputable section
namespace DegreeNine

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

end DegreeNine
