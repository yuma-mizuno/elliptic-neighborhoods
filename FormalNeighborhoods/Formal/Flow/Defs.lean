module

public import FormalNeighborhoods.Formal.Euler
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Formal Hamiltonian flow on pole numerators

The coefficientwise operator and the pole order determine an action on a
power series over a rational algebra. When the Hamiltonian has positive
order, the exponential truncates in each degree.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

/-- Hamiltonian flow on the numerator of v⁻ᵃU, valid also over formal Tate coefficients.
D acts as x∂ₓ on coefficients. The exponent is finite in every jet for H ∈ (v). -/
def flow {R : Type*} [CommRing R] [Algebra ℚ R] (D : R → R) (a : ℕ)
    (H U : PowerSeries R) : PowerSeries R :=
  let δ (P : PowerSeries R) := PowerSeries.mk fun j ↦ D (coeff j P)
  let ad (P : PowerSeries R) := euler H * δ P - δ H * (euler P - a • P)
  PowerSeries.mk fun j ↦ ∑ i ∈ Finset.range (j+1),
    (i.factorial : ℚ)⁻¹ • coeff j (ad^[i] U)

end FormalNeighborhoods
