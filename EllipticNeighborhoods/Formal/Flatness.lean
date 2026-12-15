module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.LinearCombination

/-! Curvature after the change of variable v' = v exp(A/T).
All primed expressions in this file have already been pulled back by substitution.
The bracket uses ∂ζ, so it includes the factor 2πi in the manuscript.
-/
public section

namespace EllipticNeighborhoods

variable {R : Type*} [CommRing R]

/-- Polynomial part of the zero-curvature calculation. Here t = 1/T, c = 2πi n s,
B = A/(2T²), a = LA, b = LU. No division in the coefficient ring is needed. -/
theorem curvature_numerator
    (t c B a b Az As Au Uz Us : R)
    (hA : Az + t * As = c * a)
    (hU : Uz + t * Us = c * b - B)
    (hflow : Au - Us = B * a) :
    (Au - 2 * B * a) - ((1 + t * a) * Us - t * b * As) -
      (a * Uz - Az * b) = 0 := by
  linear_combination hflow + b * hA - a * hU

/-- The three chain rules and invertibility of the logarithmic Jacobian
suffice to pass to the Hamiltonian equation at fixed v'. -/
theorem primed_curvature
    (t c B a b Az As Au Uz Us P Q K : R)
    (hA : Az + t * As = c * a)
    (hU : Uz + t * Us = c * b - B)
    (hflow : Au - Us = B * a) (hJ : IsUnit (1 + t * a))
    (hP : (1 + t * a) * P = Au - 2 * B * a)
    (hQ : (1 + t * a) * Q = (1 + t * a) * Us - t * b * As)
    (hK : (1 + t * a) * K = a * Uz - Az * b) :
    P - Q - K = 0 := by
  apply hJ.mul_right_inj.mp
  rw [mul_zero, mul_sub, mul_sub, hP, hQ, hK]
  exact curvature_numerator t c B a b Az As Au Uz Us hA hU hflow

end EllipticNeighborhoods
