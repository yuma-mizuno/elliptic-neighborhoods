module

public import FormalNeighborhoods.Basic
public import FormalNeighborhoods.Formal.Series
public import FormalNeighborhoods.Formal.Flow.Defs

/-!
# Ordered wall actions on pole numerators
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries
open scoped Numerals

variable {d : Data}

/-- Extend the row periodically to all integer modes, taking the empty row to zero. -/
def Walls.entry (h : Walls d) (m : ℕ) (p : ℤ) : ℂ :=
  if e : (p % (↑(d.n * m) : ℤ)).toNat < d.n * m then
    h m ⟨_, e⟩
  else 0

/-- The Hamiltonian on the ray of slope s collects all modes p/m = s. -/
def wall (h : Walls d) (s : ℚ) : Series :=
  PowerSeries.mk fun m z ↦
    let p : ℤ := ⌊s * m⌋
    if 0 < m ∧ (p : ℚ) = s * m then
      h.entry m p * Complex.exp (-kappa *
        (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
    else 0

/-- The increasing enumeration of slopes in the cut interval up to height M. -/
def IsSlopeList (d : Data) (μ : ℝ) (M : ℕ) (ss : List ℚ) : Prop :=
  ss.Pairwise (· < ·) ∧ ∀ s : ℚ, s ∈ ss ↔
    μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

/-- The formal Hamiltonian action on a pole numerator with base derivative ∂z/(2πi). -/
def poleFlow (a : ℕ) : Series → Series → Series :=
  flow (fun f z ↦ deriv f z / kappa) a

/-- Pull back a pole-cleared numerator. The smallest slope acts outermost. -/
def poleStandardStep (h : Walls d) (ss : List ℚ) (m : ℕ) (F : Series) : Series :=
  ss.foldr (fun s ↦ poleFlow m (wall h s)) (PowerSeries.mk fun k z ↦
    d.factor (0,1) z ^ k * (d.factor (0,1) z)⁻¹ ^ m * coeff k F (z+d.τ))

/-- The second deck transformation on series of pole order zero. -/
def standardStep (h : Walls d) (ss : List ℚ) := poleStandardStep h ss 0

/-- Differentiate the ordered product by inserting one variation after each prefix. -/
def wallVariation (h ξ : Walls d) (ss : List ℚ) : Series :=
  ∑ s ∈ ss.toFinset, (ss.filter fun t ↦ decide (t < s)).foldr
    (fun t ↦ poleFlow 0 (wall h t)) (wall ξ s)

end FormalNeighborhoods
