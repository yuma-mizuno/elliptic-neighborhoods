module

public import EllipticNeighborhoods.Projection.Result
public import EllipticNeighborhoods.Projection.Change

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}

private theorem coeff_normalized_potential (ξ : Walls d) (m : ℕ) :
    coeff m (C (fun _ ↦ -kappa) * thetaPotential ξ) =
      fun z ↦ ∑ j : Fin (d.n * m), ξ m j * (frame d m z * eta d m j z) := by
  ext z
  simp only [coeff_C_mul, Pi.mul_apply, thetaPotential, coeff_mk, ← mul_assoc, neg_mul_neg]
  rw [mul_inv_cancel₀ kappa_ne_zero, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Pairing the harmonic projection with theta coefficients is the degree-zero mean of the
corresponding potential times the pole expansion. -/
theorem HarmonicProjection.pair_thetaPotential {m : ℕ} {a : Am g.S m} {s : Sections d}
    (hs : HarmonicProjection g p a s) {F : Series} (hF : HarmonicExpansion g p a F)
    (ξ : Walls d) :
    torusMean d (coeff m (C (fun _ ↦ -kappa) * thetaPotential ξ * F)) = pair ξ s := by
  classical
  have he (k : ℕ) (hk : k ≤ m) :
      torusMean d (coeff k (C (fun _ ↦ -kappa) * thetaPotential ξ) * coeff (m - k) F) =
        ∑ j, ξ k j * s.2 k j := by
    by_cases h0 : k = 0
    · subst k
      rw [coeff_normalized_potential]
      simp [torusMean]
    rw [coeff_normalized_potential]
    have e : ((fun z ↦ ∑ j : Fin (d.n * k), ξ k j * (frame d k z * eta d k j z)) *
          coeff (m - k) F) = ∑ j : Fin (d.n * k),
            ξ k j • (fun z ↦ frame d k z * coeff (m - k) F z * eta d k j z) := by
      funext z
      simp only [Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_mul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e, torusMean_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [torusMean_smul, (hs.2.2 F hF).2 k (Nat.pos_of_ne_zero h0) hk |>.2 j]
      rfl
    · intro j _
      exact (((continuous_frame d k).mul ((hF.1 _).continuous)).mul
        (continuous_eta d k j)).const_smul _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, torusMean_sum]
  · trans (∑ k ∈ Finset.range (m + 1), ∑ j, ξ k j * s.2 k j)
    · exact Finset.sum_congr rfl fun k hk ↦ he k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · symm
      unfold pair
      exact DFinsupp.sum_of_support_subset (fun k hk ↦ Finset.mem_range.mpr (by
        by_contra! h
        exact DFinsupp.mem_support_iff.mp hk (hs.1 k (by omega))))
        (fun k _ ↦ by simp)
  · intro k _
    rw [coeff_normalized_potential]
    have hcont : Continuous fun z ↦
        ∑ j : Fin (d.n * k), ξ k j * (frame d k z * eta d k j z) :=
      continuous_finsetSum _ fun j _ ↦ ((continuous_frame d k).mul (continuous_eta d k j)).const_mul _
    exact hcont.mul ((hF.1 _).continuous)

theorem euler_thetaPotential (ξ : Walls d) :
    euler (thetaPotential ξ) = thetaPotential (Walls.weight ξ) := by
  ext m z
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, thetaPotential, coeff_mk, Walls.weight]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The mean containing the normal derivative of the potential is the weight pairing of the
harmonic projection with the theta data. -/
theorem HarmonicProjection.euler_thetaPotential_mean {m : ℕ} {a : Am g.S m} {s : Sections d}
    (hs : HarmonicProjection g p a s) {F : Series} (hF : HarmonicExpansion g p a F)
    (ξ : Walls d) :
    torusMean d (coeff m (euler (thetaPotential ξ) * F)) =
      -kappa⁻¹ * pair (Walls.weight ξ) s := by
  have he := hs.pair_thetaPotential hF (Walls.weight ξ)
  rw [← euler_thetaPotential, mul_assoc, coeff_C_mul] at he
  change torusMean d ((-kappa) • (coeff m (euler (thetaPotential ξ) * F))) = _ at he
  rw [torusMean_smul, smul_eq_mul] at he
  apply (mul_left_cancel₀ (neg_ne_zero.mpr kappa_ne_zero))
  rw [he, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ kappa_ne_zero, one_mul]

/-- The positive variation identity and the scalar mean identity determine the complete
comparison with the change of basis. -/
theorem ChangeOfBasis.compare_of_variation_and_mean {h : Walls d} {u : ℂ}
    {B : Sections d ≃ₗ[ℂ] Sections d} (hB : ChangeOfBasis h completion u B) (hu : u.im < 0)
    (s q : Sections d) (J : Walls d →ₗ[ℂ] Walls d)
    (hder : ∀ ξ m k, HasDerivAt (fun t : ℂ ↦ completion (h + t • ξ) u m k) (J ξ m k) 0)
    (hvar : ∀ ξ, pair (J ξ) s = pair ξ q)
    (hmean : q.1 = s.1 - pair (Walls.weight (completion h u)) s / (kappa * (d.τ - u))) :
    s = B q := by
  obtain ⟨J₀, hd₀, hu₀⟩ := completion_variation h u hu
  have eJ : J = J₀ := by
    ext ξ m k
    exact (hder ξ m k).unique (hd₀ ξ m k)
  have hwt := hB.weight q
  obtain ⟨_, J₁, hd₁, hr⟩ := hB
  have eJ₁ : J₁ = J := by
    ext ξ m k
    exact (hd₁ ξ m k).unique (hder ξ m k)
  subst J₁
  have hpos : s.2 = (B q).2 := positive_eq_of_variation_pair J (eJ ▸ hu₀)
    fun ξ ↦ (hvar ξ).trans ((hr q).2 ξ).symm
  have hp : pair (Walls.weight (completion h u)) s =
      pair (Walls.weight (completion h u)) (B q) := by
    unfold pair
    rw [hpos]
  apply Prod.ext _ hpos
  rw [hp, hwt] at hmean
  rw [(hr q).1]
  change s.1 = q.1 + pair (Walls.weight h) q / (kappa * (d.τ - u))
  rw [hmean, sub_add_cancel]

end EllipticNeighborhoods
