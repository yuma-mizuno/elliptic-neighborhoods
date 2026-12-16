module

public import FormalNeighborhoods.Formal.Flow.Substitution

/-!
# Comparing formal charts at their first differing coefficient

The first discrepancy of two formal substitutions is linear in their first differing coordinate coefficients. A common volume condition relates the discrepancies in the base and normal coordinates.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data}

theorem coeff_mul_difference_general {A B C D : Series} {m : ℕ}
    (hA : AgreeBelow m A C) (hB : AgreeBelow m B D) :
    coeff m (A * B) - coeff m (C * D) =
      (coeff m A - coeff m C) * coeff 0 B + (coeff m B - coeff m D) * coeff 0 C := by
  rw [← map_sub, show A * B - C * D = (A-C) * B + (B-D) * C by ring, map_add,
    coeff_mul_at_order ((agreeBelow_sub_zero_iff.mpr hA)),
    coeff_mul_at_order ((agreeBelow_sub_zero_iff.mpr hB)), map_sub, map_sub]

theorem ChartMap.volume_one_logJac {A : ChartMap} (hA : A.IsVolume 1) : A.logJac = A.R := by
  have h := hA.2.2.2
  rwa [ChartMap.act, Series.pull_one, one_mul, one_mul] at h

private theorem dz_shift_zero {Z : Series} {τ : ℂ} (hZ : coeff 0 Z = fun z ↦ z + τ) :
    coeff 0 (dz Z) = 1 := by
  funext z
  rw [coeff_dz, hZ]
  have he : HasDerivAt (fun w : ℂ ↦ w + τ) 1 z := (hasDerivAt_id z).add_const τ
  exact he.deriv

theorem ChartMap.normal_difference_density {A B : ChartMap} {m : ℕ} {τ : ℂ} {r : ℂ → ℂ}
    {u : Series} (hu : coeff 0 u = 1)
    (hZ : AgreeBelow m A.Z B.Z) (hR : AgreeBelow m A.R B.R)
    (eZA : Entire A.Z) (eZB : Entire B.Z) (hZA : coeff 0 A.Z = fun z ↦ z + τ)
    (hRB : coeff 0 B.R = r)
    (hA : A.logJac = u * A.R) (hB : B.logJac = u * B.R) (z : ℂ) :
    (m : ℂ) * (coeff m A.R z - coeff m B.R z) =
      (m : ℂ) * deriv r z * (coeff m A.Z z - coeff m B.Z z) -
        r z * deriv (coeff m A.Z - coeff m B.Z) z := by
  have hE {F G : Series} (h : AgreeBelow m F G) : AgreeBelow m (euler F) (euler G) :=
    fun j hj ↦ by simp only [coeff_euler, h j hj]
  have hD {F G : Series} (h : AgreeBelow m F G) : AgreeBelow m (dz F) (dz G) :=
    fun j hj ↦ by simp only [coeff_dz, h j hj]
  have hCoeff : coeff m (A.logJac - B.logJac) = coeff m A.R - coeff m B.R := by
    rw [hA, hB, map_sub, coeff_mul_difference_general (AgreeBelow.refl m u) hR, hu]
    simp
  have e := congrFun hCoeff z
  simp only [ChartMap.logJac, map_sub] at e
  rw [sub_sub_sub_comm,
    coeff_mul_difference_general (hR.add (hE hR)) (hD hZ),
    coeff_mul_difference_general (hD hR) (hE hZ), dz_shift_zero hZA] at e
  simp only [map_add, coeff_euler, Nat.cast_zero, zero_mul, add_zero, coeff_dz, hRB,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply,
    mul_one, mul_zero] at e
  have hd : deriv (coeff m A.Z - coeff m B.Z) z = deriv (coeff m A.Z) z - deriv (coeff m B.Z) z :=
    deriv_sub (eZA m z).differentiableAt (eZB m z).differentiableAt
  rw [hd]
  linear_combination e

theorem ChartMap.normal_agree_of_base {A B : ChartMap} {m : ℕ} {τ : ℂ} {u : Series}
    (hu : coeff 0 u = 1) (hZ : AgreeBelow m A.Z B.Z) (hR₀ : coeff 0 A.R = coeff 0 B.R)
    (eZA : Entire A.Z) (eZB : Entire B.Z) (hZA : coeff 0 A.Z = fun z ↦ z + τ)
    (hA : A.logJac = u * A.R) (hB : B.logJac = u * B.R) : AgreeBelow m A.R B.R := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj₀
    · exact hR₀
    · funext z
      have he := ChartMap.normal_difference_density hu (hZ.mono (by omega))
        (fun i hi ↦ ih i hi (hi.trans hj)) eZA eZB hZA rfl hA hB z
      simp only [hZ j hj, sub_self, deriv_zero, Pi.zero_apply, mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast hj₀.ne'))

theorem ChartMap.compose_carriesVolume {A B : ChartMap} {u : Series}
    (eZA : Entire A.Z) (eRA : Entire A.R) (eZB : Entire B.Z) (eRB : Entire B.R)
    (hA : A.logJac = u * A.R) (hB : B.logJac = B.R) :
    (A.compose B).logJac = u * (A.compose B).R := by
  rw [A.compose_logJac eZA eRA eZB eRB, hB, hA, ChartMap.compose]
  ring

theorem ChartMap.compose_invariantVolume {A B : ChartMap} {u : Series}
    (eZA : Entire A.Z) (eRA : Entire A.R) (eZB : Entire B.Z) (eRB : Entire B.R)
    (hA : A.IsVolume u) (hB : B.logJac = u * B.R) :
    (A.compose B).logJac = u * (A.compose B).R := by
  rw [A.compose_logJac eZA eRA eZB eRB, hB, A.act_mul hA.1 eRB, mul_right_comm, hA.2.2.2,
    ChartMap.compose]
  ring

theorem Series.pull_difference_top {Z Z' V V' A : Series} {m : ℕ} (hm : 0 < m)
    (hZ : AgreeBelow m Z Z') (hV : AgreeBelow (m+1) V V') (hV₀ : coeff 0 V' = 0) (z : ℂ) :
    coeff m (Series.pull Z V A) z - coeff m (Series.pull Z' V' A) z =
      deriv (coeff 0 A) (coeff 0 Z' z) * (coeff m Z z - coeff m Z' z) := by
  let P := Z - C (coeff 0 Z')
  let Q := Z' - C (coeff 0 Z')
  have he : AgreeBelow m P Q := hZ.sub (AgreeBelow.refl m _)
  have hP : coeff 0 P z = 0 := by
    simp only [P, map_sub, Pi.sub_apply, hZ 0 hm, coeff_zero_C, sub_self]
  have hQ : coeff 0 Q z = 0 := by simp [Q]
  have hVZ : coeff 0 V z = 0 := congrFun ((hV 0 (by omega)).trans hV₀) z
  have hMul {F G H K : Series} (e1 : AgreeBelow m F G) (e2 : AgreeBelow m H K) :
      coeff m (F * H) z - coeff m (G * K) z =
        (coeff m F z - coeff m G z) * coeff 0 H z + (coeff m H z - coeff m K z) * coeff 0 G z := by
    exact congrFun (coeff_mul_difference_general e1 e2) z
  have hp (k : ℕ) (hk : k ≠ 1) : coeff m (P ^ k) z = coeff m (Q ^ k) z := by
    match k with
    | 0 => simp
    | 1 => contradiction
    | n + 2 =>
      rw [pow_succ, pow_succ Q, ← sub_eq_zero, hMul (he.pow _) he,
        hP, coeff_zero_eq_constantCoeff_apply (Q ^ (n + 1)), map_pow constantCoeff,
        ← coeff_zero_eq_constantCoeff_apply Q, Pi.pow_apply, hQ]
      simp
  simp only [pull, coeff_mk, hZ 0 hm, ← Finset.sum_sub_distrib, ← mul_sub]
  change (∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      iteratedDeriv k (coeff j A) (coeff 0 Z' z) / k.factorial *
        (coeff m (P^k * V^j) z - coeff m (Q^k * V'^j) z)) = _
  rw [Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [Finset.sum_eq_single_of_mem 1 (by simp [hm])]
    · simp [iteratedDeriv_one, P, Q, coeff_C, hm.ne']
    · intro k _ hk
      rw [pow_zero, pow_zero, mul_one, mul_one, hp k hk, sub_self, mul_zero]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have hz' : coeff 0 (V ^ j) z = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply, Pi.pow_apply,
        hVZ, zero_pow hj]
    rw [hMul (he.pow k) ((hV.mono (Nat.le_succ m)).pow j), hz',
      (hV.pow j) m (Nat.lt_succ_self _), sub_self, mul_zero, zero_mul, add_zero, mul_zero]

theorem ChartMap.act_difference_chart_top {A B : ChartMap} {F : Series} {m : ℕ} (hm : 0 < m)
    (hZ : AgreeBelow m A.Z B.Z) (hR : AgreeBelow m A.R B.R) (z : ℂ) :
    coeff m (A.act F) z - coeff m (B.act F) z =
      deriv (coeff 0 F) (coeff 0 B.Z z) * (coeff m A.Z z - coeff m B.Z z) :=
  Series.pull_difference_top hm hZ (AgreeBelow.x_mul_series hR) (coeff_zero_X_mul _) z

end FormalNeighborhoods
