module

public import FormalNeighborhoods.Theta.Cubic.Presentation

/-! # Weierstrass basis of the order-three theta sections -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.CubicPresentation

/-- The degree-three theta basis associated with the Weierstrass presentation of the elliptic curve.
-/
def weierstrassBasis (τ : UpperHalfPlane) :
    Module.Basis (Fin 3) ℂ (TauCeti.thetaSections 3 τ 0 0) :=
  let d : Data := ⟨3, by decide, τ, τ.im_pos⟩
  thetaBasisByOrder d 1 Nat.one_pos

theorem weierstrassBasis_apply (τ : UpperHalfPlane) (i : Fin 3) :
    weierstrassBasis τ i = sectionAt τ i := by
  have : FiniteDimensional ℂ (TauCeti.thetaSections 3 τ 0 0) := Module.Finite.of_basis (weierstrassBasis τ)
  unfold weierstrassBasis thetaBasisByOrder
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  fin_cases i <;> simp [poleVector, poleIndex, poleExponentX, poleExponentY, sectionAt]

end FormalNeighborhoods.CubicPresentation
