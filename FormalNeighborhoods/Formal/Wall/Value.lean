module

public import FormalNeighborhoods.Theta.Coordinates

/-! Wall functionals and the Gaussian-normalized theta basis. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data} {h k : Walls d} {m : ℕ}

/-- The Gaussian factor normalizing the Fourier mode of a theta section at a wall index. -/
def wallGaussian (d : Data) (m : ℕ) (j : Fin (d.n*m)) : ℂ :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m))

theorem wallValue_sigma (c : Walls d) (i : Fin (d.n*m)) :
    wallValue c m (sigma d m i) = c m i := by
  classical
  rw [sigma, map_smul, wallValue, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [Module.Basis.coord_apply]
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · intro j _ hj
    simp [Module.Basis.coord_apply, hj]
  · simp

/-- A theta functional at positive height is determined by its values on the normalized basis. -/
theorem ext_sigma (hm : 0 < m) (A B : Module.Dual ℂ (ThetaPiece d m))
    (h : ∀ i, A (sigma d m i) = B (sigma d m i)) : A = B := by
  let basis := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0
  apply basis.ext
  intro i
  have he := h i
  change A (wallGaussian d m i • basis i) = B (wallGaussian d m i • basis i) at he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  exact mul_left_cancel₀ (show wallGaussian d m i ≠ 0 from Complex.exp_ne_zero _) he

theorem wallValue_single (hm : 0 < m) (r : Fin (d.n*m) → ℂ) (j : Fin (d.n*m)) :
    wallValue (d := d) (Pi.single m r) m
      (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0 j) = r j / wallGaussian d m j := by
  rw [eq_div_iff (show wallGaussian d m j ≠ 0 from Complex.exp_ne_zero _), mul_comm]
  simpa only [sigma, map_smul, smul_eq_mul, wallGaussian, Pi.single_eq_same] using
    (wallValue_sigma (d := d) (Pi.single m r) j)

theorem wallValue_sameRow (hm : h m = k m) : wallValue h m = wallValue k m := by
  simp only [wallValue, hm]

theorem wallValue_sub (h k : Walls d) (m : ℕ) :
    wallValue (h-k) m = wallValue h m - wallValue k m := by
  simp only [wallValue, Pi.sub_apply, sub_div, sub_smul, Finset.sum_sub_distrib]

theorem wallValue_row_injective (he : wallValue h m = wallValue k m) : h m = k m := by
  funext i
  simpa only [wallValue_sigma] using LinearMap.congr_fun he (sigma d m i)

end FormalNeighborhoods
