module

public import Mathlib.Algebra.Ring.Int.Defs

/-! # Arithmetic parameters of the normalized cusp rows -/

@[expose] public section
namespace DegreeNine

/-- The positive difference between the height and the residue of the row index. -/
def cuspRowDifference (m p : ℕ) : ℕ := m - p % m

/-- The integer exponent of the leading Gaussian in the ramified cusp coordinate. -/
def cuspRowScaleExponent (L m p : ℕ) : ℤ := (L : ℤ)*(cuspRowDifference m p : ℤ)^2

end DegreeNine
