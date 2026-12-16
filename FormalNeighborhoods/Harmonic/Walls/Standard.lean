module

public import FormalNeighborhoods.Harmonic.Defs
public import FormalNeighborhoods.Formal.LogForm
public import FormalNeighborhoods.Polar.Flow.Pairing

/-!
# The ordered Hamiltonian wall action

A ray acts by the Hamiltonian bracket flow of its wall series. The standard period step combines
the second-period deck pullback with the ordered ray flows.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series
/-- The Poisson bracket in log coordinates, with x ∂ₓ = (2πi)⁻¹ ∂ζ for x = exp(2πiζ). -/
def bracket (H F : Series) : Series :=
  C (fun _ ↦ kappa⁻¹) * (euler H * dz F - dz H * euler F)

/-- The exponential of the wall derivation, a finite sum in each degree. -/
def rayFlow (h : Walls d) (s : ℚ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ ∑ k ∈ Finset.range (m+1),
    coeff m ((bracket (wall h s))^[k] F) z / k.factorial

/-- The linear deck pullback followed by the wall flows, with the least slope outermost. -/
def hamiltonStep (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (rayFlow h) (PowerSeries.mk fun m z ↦
    d.factor (0, 1) z ^ m * coeff m F (z + d.τ))

theorem deck_mul (d : Data) (l : ℤ × ℤ) (F G : Series) :
    deckPull d l (F * G) = deckPull d l F * deckPull d l G := by
  ext m z
  simp only [deckPull, coeff_mk, coeff_mul, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

end FormalNeighborhoods
