module

public import FormalNeighborhoods.Formal.Wall.Stage

/-! # Invariance of the first wall under a periodic coboundary -/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

private theorem poleStandardStep_zero_walls (d : Data) (ss : List ℚ) (a : ℕ) (U : Series) :
    poleStandardStep (0 : Walls d) ss a U = deckNumerator d a U := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [poleStandardStep_cons, ih]
    have hwall : wall (0 : Walls d) s = 0 := by
      ext j z
      simp only [wall, coeff_mk, Walls.entry, map_zero]
      split_ifs <;> simp
    rw [hwall]
    exact zero_flow poleDerivative poleDerivative_zero a _

private theorem standardChart_zero_base_first (d : Data) (μ : ℝ) :
    coeff 1 (standardChart (0 : Walls d) μ).Z = 0 := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ 1
  rw [(standardChart_agree (0 : Walls d) hs).1 1 (by decide)]
  change coeff 1 (poleStandardStep (0 : Walls d) ss 0 Series.base) = 0
  rw [poleStandardStep_zero_walls]
  funext z
  simp [Series.base]

private theorem first_base_wallDegree {d : Data} (h : Walls d) {μ : ℝ} {ss : List ℚ}
    (hs : IsSlopeList d μ 1 ss) (z : ℂ) :
    kappa * coeff 1 (standardChart h μ).Z z = wallDegree h 1 ss z := by
  have hp (j : ℕ) (hj : j < 1) : h j = (0 : Walls d) j := by
    have hh : j = 0 := by omega
    subst j
    funext i
    exact Fin.elim0 (by simpa using i)
  have he := standardChart_wall_update (k := 0) Nat.zero_lt_one hp hs z
  rw [standardChart_zero_base_first] at he
  simp only [Pi.zero_apply, sub_zero, Nat.cast_one, sub_zero, one_div] at he
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [he, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]

/-- The order-one part of the wall row is invariant under a periodic change of the first base jet. -/
theorem first_wall_of_base_coboundary {d : Data} {h h' : Walls d} {μ μ' : ℝ} {a : ℂ → ℂ}
    (ea : Differentiable ℂ a) (pa : Function.Periodic a 1) (he : ∀ z,
      coeff 1 (standardChart h μ).Z z - coeff 1 (standardChart h' μ').Z z =
        a z - d.factor (0,1) z * a (z+d.τ)) : h 1 = h' 1 := by
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ 1
  obtain ⟨ss', hs'⟩ := exists_isSlopeList d μ' 1
  have e (z : ℂ) : wallDegree h 1 ss z - wallDegree h' 1 ss' z =
      (kappa * a z) - d.factor (0,1) z ^ 1 * (kappa * a (z + d.τ)) := by
    rw [← first_base_wallDegree h hs, ← first_base_wallDegree h' hs', ← mul_sub, he, pow_one]
    ring
  have hp (f : ThetaPiece d 1) : wallValue h 1 f = wallValue h' 1 f := by
    have hi := negativeDeck_pairing d 1 (ea.const_mul kappa)
      (fun z ↦ congrArg (kappa * ·) (pa z)) f
    simp_rw [← e, sub_mul] at hi
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_theta_mul _ (wallDegree_differentiable h 1 ss).continuous f)
      (intervalIntegrable_theta_mul _ (wallDegree_differentiable h' 1 ss').continuous f),
      wallDegree_pairing h Nat.zero_lt_one hs, wallDegree_pairing h' Nat.zero_lt_one hs'] at hi
    exact sub_eq_zero.mp hi
  exact wallValue_row_injective (LinearMap.ext hp)

end FormalNeighborhoods
