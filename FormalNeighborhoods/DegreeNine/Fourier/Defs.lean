module

public import FormalNeighborhoods.DegreeNine.Basic
public import FormalNeighborhoods.DegreeNine.Theta.Kernel
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-!
# Fourier coordinates of the reduced wall

Removing the translation phase gives a function on the upper half-plane
with period one. Its coefficient of index n corresponds to the exponent
n + phase m k in the original component.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

local notation "e" => Function.Periodic.qParam 1

/-- Remove the translation phase of one reduced wall component to obtain the function expanded at
width one. -/
def untwist {m : ℕ} (k : Fin m) (τ : UpperHalfPlane) : ℂ :=
  e (-(phase m k.val : ℂ) * (τ : ℂ)) * g τ m k

/-- The width-one Laurent expansion at the cusp of the phase-untwisted component. -/
abbrev fourier {m : ℕ} (k : Fin m) :=
  TauCeti.UpperHalfPlane.laurentQExpansion 1 (untwist k)

end DegreeNine
