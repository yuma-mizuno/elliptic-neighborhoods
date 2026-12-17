module

public import FormalNeighborhoods.Basic

/-!
# Normalized theta coordinates and dual wall functionals
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open scoped Numerals

variable {d : Data}

/-- Coordinates through height j. The empty fiber at zero contributes no index,
so the leading scalar factor in ThetaVector records the entire constant part. -/
abbrev ThetaIndex (n j : ℕ) := Σ m : Fin (j+1), Fin (n * m.val)
/-- A scalar and the theta coordinates of all positive levels through j. -/
abbrev ThetaVector (n j : ℕ) := ℂ × (ThetaIndex n j → ℂ)
/-- A bilinear multiplication law on theta vectors with additive height bounds. -/
abbrev ThetaProduct (n a b : ℕ) :=
  ThetaVector n a →ₗ[ℂ] ThetaVector n b →ₗ[ℂ] ThetaVector n (a+b)

/-- Contract a wall variation against the positive levels of a theta vector. -/
def pair {j : ℕ} (ξ : Walls d) (x : ThetaVector d.n j) : ℂ :=
  ∑ i, ξ i.1.val i.2 * x.2 i

/-- Normalize the j-th Fourier coefficient of the theta basis by its Gaussian factor. -/
def sigma (d : Data) (m : ℕ) (j : Fin (d.n*m)) : ThetaPiece d m :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m)) •
    TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0 j

/-- Recover a section from its normalized coordinates, including the constant level. -/
def thetaLevel (d : Data) {M : ℕ} (x : ThetaVector d.n M) (m : ℕ) (hm : m ≤ M) :
    ThetaPiece d m :=
  if h : m = 0 then ⟨fun _ ↦ x.1, by simp [ThetaPiece, h, TauCeti.mem_thetaSections_iff]⟩
  else ∑ j, x.2 ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩ • sigma d m j

/-- A wall is a functional on sections in the Gaussian-normalized basis. -/
def wallValue (c : Walls d) (m : ℕ) : Module.Dual ℂ (ThetaPiece d m) :=
  ∑ j : Fin (d.n * m), (c m j /
    Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m))) •
    (TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0).coord j

namespace ThetaVector
variable {n j : ℕ}
/-- Extend the positive-level coordinates by zero above the cutoff. -/
def extend (x : ThetaIndex n j → ℂ) (m : ℕ) (k : Fin (n*m)) : ℂ :=
  if hm : m ≤ j then x ⟨⟨m, Nat.lt_succ_of_le hm⟩, k⟩ else 0
end ThetaVector

end FormalNeighborhoods
