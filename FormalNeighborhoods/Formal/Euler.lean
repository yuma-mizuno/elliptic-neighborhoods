module

public import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# The Euler operator on formal power series

The operator multiplies the degree-m coefficient by m. Its product rule
gives the factor m/2 in a quadratic term without requiring division by two.
-/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

/-- The Euler operator X d/dX in the formal variable. -/
def euler {R : Type*} [CommSemiring R] (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f

variable {R : Type*} [CommSemiring R]

theorem coeff_euler (f : R⟦X⟧) (m : ℕ) :
    coeff m (euler f) = m * coeff m f :=
  coeff_X_mul_derivative f m

/-- Symmetrization of the Euler derivative of a square over any commutative semiring. -/
theorem twice_coeff_mul_euler (A : R⟦X⟧) (m : ℕ) :
    2 * coeff m (A * euler A) = m * coeff m (A * A) := by
  rw [← coeff_euler]
  unfold euler
  rw [X_mul_derivative_mul, mul_comm (X * d⁄dX A) A,
    map_add, two_mul]

end FormalNeighborhoods
