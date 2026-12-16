module

public import Mathlib.Analysis.Complex.Periodic

/-!
# The local parameter at width one

For period one the exponential parameter is a character of the additive
group of complex numbers, trivial on integer translations.
-/

public section
namespace Function.Periodic

theorem qParam_one_add (z w : ℂ) : qParam 1 (z + w) = qParam 1 z * qParam 1 w := by
  simp [qParam, mul_add, Complex.exp_add]

@[simp] theorem qParam_one_intCast (n : ℤ) : qParam 1 (n : ℂ) = 1 := by
  simpa [qParam, mul_comm] using Complex.exp_int_mul_two_pi_mul_I n

end Function.Periodic
