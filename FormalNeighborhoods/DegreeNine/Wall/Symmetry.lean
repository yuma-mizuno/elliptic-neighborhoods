module

public import FormalNeighborhoods.DegreeNine.Bridge

/-! # Reduction of wall rows from support, period and reflection -/

public section
noncomputable section

namespace DegreeNine

open Function

private theorem g_index_mul_three (τ : ℂ) {m : ℕ} (hm : 0 < m)
    (hper : Periodic (atIndex (walls τ m)) (3 * (m : ℤ))) (p : ℤ) :
    atIndex (g τ m) p = atIndex (walls τ m) (3*p) := by
  let : NeZero m := ⟨hm.ne'⟩
  let j := (ZMod.finEquiv m).symm (p : ZMod m)
  have he : (j.val : ℤ) = p % m := by
    rw [show j.val = (p : ZMod m).val from ZMod.finEquiv_symm_val _, ZMod.val_intCast]
  unfold atIndex
  rw [dite_eq_right hm.ne']
  change atIndex (walls τ m) (3 * (j.val : ℤ)) = _
  rw [he]
  have h := (hper.int_mul (p / m)) (3*(p % m))
  change atIndex (walls τ m) (3 * (p % m) + (p / m) * (3 * (m : ℤ))) = _ at h
  have hsum : 3 * (p % m) + p / m * (3 * (m : ℤ)) = 3*p := by
    rw [show 3 * (p % m) + p / m * (3 * (m : ℤ)) = 3 * (p % m + p / m * m) by ring,
      Int.emod_add_ediv_mul]
  rw [hsum] at h
  exact h.symm

/-- Support, shorter periodicity, and reflection of the full rows imply their reconstruction
from the even reduced components. -/
theorem reduction_of_full_symmetries (τ : ℂ) (m : ℕ)
    (hs : ∀ p : ℤ, ¬(3 : ℤ) ∣ p → atIndex (walls τ m) p = 0)
    (hp : Periodic (atIndex (walls τ m)) (3 * (m : ℤ)))
    (he : Function.Even (atIndex (walls τ m))) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
      atIndex (g τ m) (-p) = atIndex (g τ m) p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [atIndex]
  · constructor
    · by_cases hd : (3 : ℤ) ∣ p
      · rw [ite_eq_left hd, g_index_mul_three τ hm hp, Int.mul_ediv_cancel' hd]
      · rw [ite_eq_right hd, hs p hd]
    · rw [g_index_mul_three τ hm hp, g_index_mul_three τ hm hp, mul_neg]
      exact he (3*p)

end DegreeNine
