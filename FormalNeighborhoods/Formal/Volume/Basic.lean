module

public import FormalNeighborhoods.Cylinder.Defs
public import FormalNeighborhoods.Formal.Chart.Calculus
public import FormalNeighborhoods.Polar.FiniteLift
public import FormalNeighborhoods.Polar.Periodic
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Formal volume in a marked cylinder

Deck-invariant volume coefficients can be normalized in a marked cylinder. The boundary normalization determines the volume uniquely.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries CategoryTheory

private theorem ChartMap.coeff_zero_logJac_of_shift {G : ChartMap} {τ : ℂ}
    (hZ : coeff 0 G.Z = fun z ↦ z + τ) : coeff 0 G.logJac = coeff 0 G.R := by
  ext z
  simp only [ChartMap.logJac, map_sub, Series.coeff_zero_mul, map_add,
    coeff_euler, Nat.cast_zero, zero_mul, mul_zero, add_zero, sub_zero, coeff_dz,
    Pi.mul_apply, hZ]
  have hD : HasDerivAt (fun w : ℂ ↦ w + τ) 1 z := (hasDerivAt_id z).add_const τ
  rw [hD.deriv, mul_one]

theorem coeff_mul_at_order {F H : Series} {m : ℕ} (hF : ∀ j < m, coeff j F = 0) :
    coeff m (F * H) = coeff m F * coeff 0 H := by
  rw [coeff_mul, Finset.sum_eq_single (m, 0)]
  · intro j hj hne
    have hsum := Finset.mem_antidiagonal.mp hj
    have hj₁ : j.1 < m := by
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))
    rw [hF _ hj₁, zero_mul]
  · simp

theorem ChartMap.act_at_order {G : ChartMap} {F : Series} {m : ℕ}
    (hF : ∀ j < m, coeff j F = 0) (z : ℂ) :
    coeff m (G.act F) z = coeff m F (coeff 0 G.Z z) * (coeff 0 G.R z) ^ m := by
  rw [ChartMap.act, Series.coeff_pull_of_vanish (by simp [coeff_zero_X_mul]) m,
    coeff_succ_X_mul]
  intro j hj
  rw [hF j hj]

private theorem Entire.scalar (r : ℂ) : Entire (C fun _ ↦ r) := by
  intro j z
  rw [coeff_C]
  split_ifs <;> exact analyticAt_const

private theorem PeriodicSeries.scalar (r : ℂ) : PeriodicSeries (C fun _ ↦ r) := by
  intro j z
  rw [coeff_C]
  split_ifs <;> rfl

private theorem ChartMap.IsVolume.scale {G : ChartMap} {u : Series} (hu : G.IsVolume u)
    {r : ℂ} (hr : r ≠ 0) : G.IsVolume (C (fun _ ↦ r) * u) := by
  refine ⟨(Entire.scalar r).mul hu.1, (PeriodicSeries.scalar r).mul hu.2.1, ?_, ?_⟩
  · intro z
    rw [coeff_C_mul]
    exact mul_ne_zero hr (hu.2.2.1 z)
  · have hC : G.act (C fun _ ↦ r) = C (fun _ ↦ r) := Series.pull_scalar _ _ _
    rw [G.act_mul (Entire.scalar r) hu.1, hC, mul_assoc,
      hu.2.2.2, ← mul_assoc]

theorem ChartMap.IsVolume.leading_constant {d : Data} {G : ChartMap} {u : Series}
    (hu : G.IsVolume u) (hZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hR : ∀ z, coeff 0 G.R z ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ coeff 0 u = fun _ ↦ r := by
  have hτ (z : ℂ) : coeff 0 u (z + d.τ) = coeff 0 u z := by
    apply mul_right_cancel₀ (hR z)
    have h := congrFun (congrArg (coeff 0) hu.2.2.2) z
    simpa only [Series.coeff_zero_mul, ChartMap.coeff_zero_logJac_of_shift hZ, Pi.mul_apply,
      ChartMap.act, Series.coeff_zero_pull, hZ] using h
  have ht : coeff 0 u ∈ TauCeti.thetaSections 0 d.τ 0 0 := by
    refine TauCeti.mem_thetaSections_iff.mpr ⟨fun z ↦ (hu.1 0 z).differentiableAt,
      fun z ↦ by simpa using hu.2.1 0 z, fun z ↦ ?_⟩
    simpa using hτ z
  obtain ⟨r, hr⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne'
    ⟨0, by simp⟩ ⟨0, by simp⟩).mp ht
  exact ⟨r, (congrFun hr (0 : ℂ)) ▸ hu.2.2.1 0, hr⟩

theorem ChartMap.IsVolume.exists_normalized {d : Data} {G : ChartMap}
    (hZ : coeff 0 G.Z = fun z ↦ z + d.τ) (hR : ∀ z, coeff 0 G.R z ≠ 0)
    (hvol : ∃ v, G.IsVolume v) : ∃ u, G.IsVolume u ∧ coeff 0 u = 1 := by
  obtain ⟨v, hV⟩ := hvol
  obtain ⟨r, hr, hR₀⟩ := hV.leading_constant (d := d) hZ hR
  refine ⟨C (fun _ ↦ r⁻¹) * v, hV.scale (inv_ne_zero hr), ?_⟩
  funext z
  rw [coeff_C_mul, hR₀]
  exact inv_mul_cancel₀ hr

theorem Cylinder.IsMarking.normalized_volume_unique {d : Data} {Y : ℕ ⥤ TauCeti.ComplexAnalyticSpace}
    {P : Cylinder d Y} {c : ℂ → ℂ} (hc : P.IsMarking c)
    {u v : Series} (hu : P.G.IsVolume u) (hv : P.G.IsVolume v)
    (h₀ : coeff 0 u = coeff 0 v) : u = v := by
  let F := u - v
  have hF : Entire F := hu.1.sub hv.1
  have hPeriod : PeriodicSeries F := hu.2.1.sub hv.2.1
  have hEq : P.G.act F * P.G.logJac = F * P.G.R := by
    rw [show P.G.act F = P.G.act u - P.G.act v from P.G.act_sub hu.1 hv.1,
      sub_mul, hu.2.2.2, hv.2.2.2, ← sub_mul]
  suffices h : F = 0 from sub_eq_zero.mp h
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [F, map_sub, h₀, sub_self]
    · have hAct₀ (i : ℕ) (hi : i < j) : coeff i (P.G.act F) = 0 := by
        funext z
        rw [ChartMap.act_at_order (fun k hk ↦ ih k (hk.trans hi)), ih i hi, Pi.zero_apply, zero_mul,
          Pi.zero_apply]
      have hShift (z : ℂ) : (coeff 0 P.G.R z)^j * coeff j F (z + d.τ) = coeff j F z := by
        apply mul_right_cancel₀ (P.leading.2 z)
        have he := congrFun (congrArg (coeff j) hEq) z
        rw [coeff_mul_at_order hAct₀, coeff_mul_at_order ih, ChartMap.coeff_zero_logJac_of_shift P.leading.1,
          Pi.mul_apply, Pi.mul_apply, ChartMap.act_at_order ih, P.leading.1] at he
        simpa only [mul_comm (coeff j F (z + d.τ))] using he
      let f : ℂ → ℂ := fun z ↦ coeff j F z / (c z)^j
      have hC (z : ℂ) : (c z)^j ≠ 0 := pow_ne_zero j (hc.2.2.1 z)
      have hTheta (z : ℂ) : f z = d.factor (0, 1) z ^ j * f (z + d.τ) := by
        have he := congrArg (fun x : ℂ ↦ x^j) (hc.2.2.2 z)
        simp only [mul_pow] at he
        unfold f
        apply mul_left_cancel₀ (hC z)
        rw [mul_div_cancel₀ _ (hC z), ← mul_assoc, mul_comm (c z ^ j), ← he,
          mul_assoc, mul_div_cancel₀ _ (hC (z + d.τ)), hShift]
      have hf := negative_theta_zero (d := d) (f := f) hj
        (fun z ↦ (hF j z).differentiableAt.div ((hc.1 z).pow j) (hC z))
        (fun z ↦ by simp only [f, hPeriod j z, hc.2.1 z]) hTheta
      funext z
      exact (div_eq_zero_iff.mp (congrFun hf z)).resolve_right (hC z)

/-- If an invariant volume exists on the marked cylinder, there is exactly one with leading
coefficient one. -/
theorem Cylinder.IsMarking.existsUnique_normalized_volume {d : Data}
    {Y : ℕ ⥤ TauCeti.ComplexAnalyticSpace} {P : Cylinder d Y} {c : ℂ → ℂ} (hc : P.IsMarking c)
    (hvol : ∃ v, P.G.IsVolume v) :
    ∃ u, ∀ v, P.G.IsVolume v ∧ coeff 0 v = 1 ↔ v = u := by
  obtain ⟨u, hu, h₀⟩ := ChartMap.IsVolume.exists_normalized (d := d) P.leading.1 P.leading.2 hvol
  refine ⟨u, fun v ↦ ⟨fun hv ↦ hc.normalized_volume_unique hv.1 hu (hv.2.trans h₀.symm), ?_⟩⟩
  rintro rfl
  exact ⟨hu, h₀⟩

end FormalNeighborhoods
