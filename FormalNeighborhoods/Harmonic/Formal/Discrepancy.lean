module

public import FormalNeighborhoods.Formal.Composition
public import FormalNeighborhoods.Harmonic.Analysis.Torus

/-! First differences of local series under products and Taylor substitution. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.Series

open PowerSeries Filter TopologicalSpace
open scoped Topology

variable {F G H K : Series} {m : ℕ} {z : ℂ}

/-- Agreement of the evaluated transverse jets below a cutoff at one base point. -/
def AgreeAt (z : ℂ) (m : ℕ) (F G : Series) : Prop :=
  ∀ k < m, coeff k F z = coeff k G z

theorem AgreeAt.mono (h : AgreeAt z m F G) {n : ℕ} (hn : n ≤ m) :
    AgreeAt z n F G := fun k hk ↦ h k (hk.trans_le hn)

theorem AgreeAt.add (h : AgreeAt z m F G) (h' : AgreeAt z m H K) :
    AgreeAt z m (F + H) (G + K) := by
  intro k hk
  simp only [map_add, Pi.add_apply, h k hk, h' k hk]

theorem AgreeAt.sub (h : AgreeAt z m F G) (h' : AgreeAt z m H K) :
    AgreeAt z m (F - H) (G - K) := by
  intro k hk
  simp only [map_sub, Pi.sub_apply, h k hk, h' k hk]

theorem AgreeAt.mul (h : AgreeAt z m F G) (h' : AgreeAt z m H K) :
    AgreeAt z m (F * H) (G * K) := by
  intro k hk
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have e := Finset.mem_antidiagonal.mp ha
  rw [h _ (by omega), h' _ (by omega)]

theorem AgreeAt.pow (h : AgreeAt z m F G) (k : ℕ) :
    AgreeAt z m (F ^ k) (G ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact fun _ _ ↦ rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem AgreeAt.euler (h : AgreeAt z m F G) :
    AgreeAt z m (FormalNeighborhoods.euler F) (FormalNeighborhoods.euler G) := by
  intro k hk
  simp only [coeff_euler, Pi.mul_apply, h k hk]

theorem AgreeAt.nabla {U : Opens ℂ} (d : Data) (hz : z ∈ U)
    (h : ∀ w ∈ U, AgreeAt w m F G) :
    AgreeAt z m (Series.nabla d F) (Series.nabla d G) := by
  intro k hk
  have he : coeff k F =ᶠ[𝓝 z] coeff k G :=
    (U.isOpen.eventually_mem hz).mono fun w hw ↦ h w hw k hk
  simp only [coeff_nabla, normalNabla, TauCeti.wirtingerDeriv_apply, he.fderiv_eq, h z hz k hk]

private theorem left_vanish (h : AgreeAt z m F G) (A : Series) :
    coeff m ((F - G) * A) z = (coeff m F z - coeff m G z) * coeff 0 A z := by
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply, map_sub, Pi.sub_apply]
  rw [Finset.sum_eq_single_of_mem (m, 0) (by simp)]
  intro a ha ne
  have e := Finset.mem_antidiagonal.mp ha
  have hlt : a.1 < m := by
    obtain ⟨i,j⟩ := a
    change (i, j) ≠ (m, 0) at ne
    simp only [ne_eq, Prod.mk.injEq, not_and] at ne
    omega
  rw [h _ hlt, sub_self, zero_mul]

theorem coeff_mul_diff (h : AgreeAt z m F G) (h' : AgreeAt z m H K) :
    coeff m (F * H) z - coeff m (G * K) z =
      (coeff m F z - coeff m G z) * coeff 0 H z +
        coeff 0 G z * (coeff m H z - coeff m K z) := by
  have he : F * H - G * K = (F - G) * H + (H - K) * G := by ring
  rw [← Pi.sub_apply, ← map_sub, he, map_add, Pi.add_apply, left_vanish h, left_vanish h',
    mul_comm _ (coeff 0 G z)]

theorem AgreeAt.pull (hm : 0 < m) (h : AgreeAt z m F G) (h' : AgreeAt z m H K)
    (A : Series) : AgreeAt z m (Series.pull F H A) (Series.pull G K A) := by
  have hh : AgreeAt z m (F - C (coeff 0 F)) (G - C (coeff 0 G)) := by
    apply h.sub
    intro k _
    rw [coeff_C, coeff_C]
    split <;> simp [h 0 hm]
  intro k hk
  simp only [Series.pull, coeff_mk, h 0 hm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [((hh.pow l).mul (h'.pow j)) k hk]

/-- At the first possibly unequal degree, every nonlinear increment cancels.
When the two vertical coordinates also coincide at that degree, the only
contribution comes from the derivative of the constant coefficient. -/
theorem coeff_pull_diff (hm : 0 < m) (h : AgreeAt z m F G)
    (h' : AgreeAt z (m + 1) H K) (hK : coeff 0 K z = 0) (A : Series) :
    coeff m (pull F H A) z - coeff m (pull G K A) z =
      deriv (coeff 0 A) (coeff 0 G z) * (coeff m F z - coeff m G z) := by
  let P := F - C (coeff 0 F)
  let Q := G - C (coeff 0 G)
  have he : AgreeAt z m P Q := by
    apply h.sub
    intro k _
    rw [coeff_C, coeff_C]
    split <;> simp [h 0 hm]
  have hP : coeff 0 P z = 0 := by simp [P]
  have hQ : coeff 0 Q z = 0 := by simp [Q]
  have hH : coeff 0 H z = 0 := (h' 0 (by omega)).trans hK
  have hp (k : ℕ) (hk : k ≠ 1) : coeff m (P ^ k) z = coeff m (Q ^ k) z := by
    match k with
    | 0 => simp
    | 1 => contradiction
    | n + 2 =>
      rw [pow_succ, pow_succ Q, ← sub_eq_zero, coeff_mul_diff (he.pow _) he,
        hP, coeff_zero_eq_constantCoeff_apply (Q ^ (n + 1)), map_pow constantCoeff,
        ← coeff_zero_eq_constantCoeff_apply Q, Pi.pow_apply, hQ]
      simp
  simp only [pull, coeff_mk, h 0 hm, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [Finset.sum_eq_single_of_mem 1 (by simp [hm])]
    · simp [iteratedDeriv_one, coeff_C, hm.ne']
    · intro k _ hk
      rw [pow_zero, pow_zero, mul_one, mul_one, hp k hk, sub_self, mul_zero]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have hz' : coeff 0 (H ^ j) z = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, Pi.pow_apply, hH, zero_pow hj]
    rw [coeff_mul_diff (he.pow k) ((h'.mono (Nat.le_succ m)).pow j), hz',
      h'.pow j m (Nat.lt_succ_self _), sub_self, mul_zero, mul_zero, add_zero, mul_zero]

end FormalNeighborhoods.Series
