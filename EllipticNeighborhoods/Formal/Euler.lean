module

public import TauCeti.RingTheory.PowerSeries.Derivative

/-! The factor m/2 in the nonlinear term of the anomaly equation. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

variable {R : Type*} [CommSemiring R]

@[expose] def euler (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f

theorem coeff_euler (f : R⟦X⟧) (m : ℕ) :
    coeff m (euler f) = m * coeff m f :=
  coeff_X_mul_derivative f m

theorem twice_coeff_mul_euler (A : R⟦X⟧) (m : ℕ) :
    2 * coeff m (A * euler A) = m * coeff m (A * A) := by
  rw [← coeff_euler]
  unfold euler
  rw [X_mul_derivative_mul, mul_comm (X * d⁄dX A) A,
    map_add, two_mul]

end EllipticNeighborhoods
