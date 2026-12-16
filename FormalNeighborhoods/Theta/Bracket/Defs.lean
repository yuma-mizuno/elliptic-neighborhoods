module

public import FormalNeighborhoods.Basic

/-!
# Poisson brackets and their homogeneous quotients
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

/-- The Poisson bracket in the additive parameter z, normalized by 2πi. -/
def thetaBracket (a b : ℕ) (f g : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ ((b : ℂ) * g z * deriv f z - (a : ℂ) * f z * deriv g z) / kappa

/-- The span of brackets of positive-degree sections of complementary degrees. -/
def thetaBracketSpan (d : Data) (m : ℕ) : Submodule ℂ (ThetaPiece d m) :=
  Submodule.span ℂ {u | ∃ (a b : ℕ) (f : ThetaPiece d a) (g : ThetaPiece d b),
    0 < a ∧ 0 < b ∧ a + b = m ∧ u.val = thetaBracket a b f.val g.val}
/-- The degree-m space of theta sections modulo Poisson brackets. -/
abbrev PoissonQuotient (d : Data) (m : ℕ) := ThetaPiece d m ⧸ thetaBracketSpan d m

/-- Coordinates of the homogeneous Poisson quotients in degrees one through six. -/
abbrev ParameterIndex (d : Data) :=
  Σ j : Fin 6, Fin (Module.finrank ℂ (PoissonQuotient d (j.val+1)))

end FormalNeighborhoods
