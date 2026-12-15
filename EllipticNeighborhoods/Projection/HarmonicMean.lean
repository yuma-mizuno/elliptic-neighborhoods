module

public import EllipticNeighborhoods.Projection.TranslatedMean

/-! Harmonic means with the normal-coordinate Jacobian and the two lattice periods. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}

/-- Multiplication by the strict-coordinate Jacobian gives the scalar correction
in the positive-weight pairing. -/
theorem HarmonicProjection.normalJacobian_mean {m : ℕ} {a : Am g.S m} {s : Sections d}
    (hs : HarmonicProjection g p a s) {F : Series} (hF : HarmonicExpansion g p a F)
    (ξ : Walls d) (u : ℂ) :
    torusMean d (coeff m ((1 + C (fun _ ↦ (d.τ - u)⁻¹) * euler (thetaPotential ξ)) * F)) =
      s.1 - pair (Walls.weight ξ) s / (kappa * (d.τ - u)) := by
  let c := (d.τ - u)⁻¹
  let T := coeff m (euler (thetaPotential ξ) * F)
  have hc : Continuous T := by
    change Continuous (coeff m (euler (thetaPotential ξ) * F))
    rw [euler_thetaPotential, coeff_mul]
    change Continuous (fun z ↦ (∑ q ∈ Finset.antidiagonal m,
      coeff q.1 (thetaPotential (Walls.weight ξ)) * coeff q.2 F) z)
    simp only [Finset.sum_apply]
    exact continuous_finsetSum (Finset.antidiagonal m) fun q _ ↦
      ((smooth_thetaPotential (Walls.weight ξ) q.1).continuous.mul ((hF.1 q.2).continuous))
  have he := hs.euler_thetaPotential_mean hF ξ
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul]
  change torusMean d (coeff m F + c • T) = _
  rw [torusMean_add d (hF.1 m).continuous (hc.const_smul c),
    torusMean_smul, ← (hs.2.2 F hF).1]
  change s.1 + c • torusMean d (coeff m (euler (thetaPotential ξ) * F)) = _
  rw [he, smul_eq_mul, div_eq_mul_inv, mul_inv]
  dsimp only [c]
  ring

/-- The coefficient whose mean produces the weight correction has both lattice periods. -/
theorem HarmonicExpansion.normalJacobian_periodic (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F)
    (ξ : Walls d) (c : ℂ) :
    let f := coeff m ((1 + C (fun _ ↦ c) * euler (thetaPotential ξ)) * F)
    Function.Periodic f 1 ∧ Function.Periodic f d.τ := by
  apply hF.periodic_mul_top hp
  intro l
  have h₁ : deckPull d l 1 = 1 := by
    rw [show (1 : Series) = C (fun _ ↦ 1) from (map_one C).symm, deckPull_C_const]
  rw [deckPull_add, h₁, deck_mul, deckPull_C_const, euler_thetaPotential, deckPull_thetaPotential]

/-- The coefficient used to pair the harmonic expansion with each potential has both periods. -/
theorem HarmonicExpansion.thetaPotential_periodic (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F)
    (ξ : Walls d) :
    let f := coeff m (C (fun _ ↦ -kappa) * thetaPotential ξ * F)
    Function.Periodic f 1 ∧ Function.Periodic f d.τ := by
  apply hF.periodic_mul_top hp
  intro l
  rw [deck_mul, deckPull_C_const, deckPull_thetaPotential]

end EllipticNeighborhoods
