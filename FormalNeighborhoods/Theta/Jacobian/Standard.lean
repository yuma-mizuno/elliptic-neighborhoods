module

public import FormalNeighborhoods.Theta.Jacobian.Dimension
public import FormalNeighborhoods.Theta.Bracket.Quotient

/-!
# Jacobian cokernels of the standard theta cones

The standard generator and relation weights determine the dimensions of the positive-weight Jacobian cokernels for the Weierstrass, cubic, and quartic presentations.
-/

public section
noncomputable section

namespace FormalNeighborhoods

/-- The weighted dimensions in each of the four standard low-degree presentations. -/
theorem standard_quotient_weight_count (d : Data) {m : ℕ} (hm : 0 < m) {r k : ℕ}
    (w : Fin r → ℕ) (e : Fin k → ℕ)
    (h : (d.n = 1 ∧ List.ofFn w = [1,2,3] ∧ List.ofFn e = [6]) ∨
      (d.n = 2 ∧ List.ofFn w = [1,1,2] ∧ List.ofFn e = [4]) ∨
      (d.n = 3 ∧ List.ofFn w = [1,1,1] ∧ List.ofFn e = [3]) ∨
      (d.n = 4 ∧ List.ofFn w = [1,1,1,1] ∧ List.ofFn e = [2,2])) :
    (∑ j, shiftedThetaDimension d.n m (e j)) - ∑ i, shiftedThetaDimension d.n m (w i) =
      Module.finrank ℂ (PoissonQuotient d m) := by
  have he : (∑ j, shiftedThetaDimension d.n m (e j)) =
      ((List.ofFn e).map (shiftedThetaDimension d.n m)).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hw : (∑ i, shiftedThetaDimension d.n m (w i)) =
      ((List.ofFn w).map (shiftedThetaDimension d.n m)).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  rw [he,hw]
  rcases h with ⟨hn,hw,he⟩ | ⟨hn,hw,he⟩ | ⟨hn,hw,he⟩ | ⟨hn,hw,he⟩
  all_goals
    rw [hw,he]
    by_cases hM : m ≤ 6
    · interval_cases m <;> norm_num [finrank_thetaBracketQuotient, shiftedThetaDimension, hn]
    · have hzero := finrank_poissonQuotient_eq_zero_after_small_heights d (m := m) (by omega)
      simp [hzero, shiftedThetaDimension, hn, show 1 < m by omega, show 2 < m by omega,
        show 3 < m by omega, show 4 < m by omega, show 6 < m by omega]

/-- The Jacobian cokernel for the four standard presentations. -/
theorem ThetaCone.jacobian_cokernel_of_standard_weights {d : Data} {r k : ℕ}
    (D : ThetaCone d r k) (m : ℕ) (hm : 0 < m)
    (h : (d.n = 1 ∧ List.ofFn D.w = [1,2,3] ∧ List.ofFn D.e = [6]) ∨
      (d.n = 2 ∧ List.ofFn D.w = [1,1,2] ∧ List.ofFn D.e = [4]) ∨
      (d.n = 3 ∧ List.ofFn D.w = [1,1,1] ∧ List.ofFn D.e = [3]) ∨
      (d.n = 4 ∧ List.ofFn D.w = [1,1,1,1] ∧ List.ofFn D.e = [2,2])) :
    Nonempty (Module.Dual ℂ (D.JacobianTarget m ⧸ LinearMap.range (D.jacobian m)) ≃ₗ[ℂ]
      PoissonQuotient d m) := by
  have he := (D.jacobianCokernel_finrank hm).trans (standard_quotient_weight_count d hm D.w D.e h)
  exact ⟨LinearEquiv.ofFinrankEq _ _ he⟩

end FormalNeighborhoods
