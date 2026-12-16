module

public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
public import Mathlib.Analysis.Complex.Periodic

/-!
# Gaussian normalization of the theta basis

The basis is indexed by residues modulo the degree. Multiplication by
the Gaussian factor gives mode j the coefficient q^(j²/(2n)).
This normalization is used for both the cubic coordinates and the shadow.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

local notation "e" => Function.Periodic.qParam 1

/-- An indexed vector of complex numbers. -/
abbrev Vec (n : ℕ) := Fin n → ℂ
/-- The Fourier normalization of the theta basis element of residue `j` and degree `n`. -/
def gaussian (τ : ℂ) (n j : ℕ) : ℂ := e (τ * (j : ℂ)^2 / (2 * n))

/-- The Gaussian factor changes the coefficient of mode i from 1 to q^(i²/2a). -/
def theta (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) :
    TauCeti.thetaSections a τ 0 0 :=
  gaussian τ a i.val • TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt i.isLt) hτ 0 0 i

end DegreeNine
