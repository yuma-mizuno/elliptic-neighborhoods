module

public import FormalNeighborhoods.DegreeNine.Cusp.Reconstruction
public import TauCeti.Analysis.Complex.Taylor.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Rational Taylor series under normal convergence

Normally convergent families with rational Taylor coefficients retain
rational coefficients if only finitely many summands contribute at each
order. The monomial case applies to the quadratic exponents in the cusp matrix.
-/

public section
noncomputable section
namespace DegreeNine

open Filter Function PowerSeries
open scoped Topology

/-- In a normally convergent sum of analytic functions, a Taylor coefficient
is obtained by summing just the terms with possibly nonzero coefficients. -/
theorem rational_taylorSeries_tsum {ι : Type*} {S : Set ℂ} (hS : IsOpen S) (h0 : 0 ∈ S)
    {F : ι → ℂ → ℂ} {u : ι → ℝ} (hu : Summable u)
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) S) (hb : ∀ i z, z ∈ S → ‖F i z‖ ≤ u i)
    {P : ι → PowerSeries ℚ} (hP : ∀ i, TauCeti.taylorSeries (F i) 0 = PowerSeries.map (algebraMap ℚ ℂ) (P i))
    (s : ℕ → Finset ι) (hs : ∀ n i, i ∉ s n → coeff n (P i) = 0) :
    AnalyticAt ℂ (fun z ↦ ∑' i, F i z) 0 ∧
      TauCeti.taylorSeries (fun z ↦ ∑' i, F i z) 0 =
        PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.mk fun n ↦ ∑ i ∈ s n, coeff n (P i)) := by
  have hUniform := (tendstoUniformlyOn_tsum hu hb).tendstoLocallyUniformlyOn
  have hDiff : ∀ᶠ t : Finset ι in atTop, DifferentiableOn ℂ (fun z ↦ ∑ i ∈ t, F i z) S :=
    Eventually.of_forall fun t ↦ DifferentiableOn.fun_sum fun i _ ↦ (hF i).differentiableOn
  refine ⟨(hUniform.differentiableOn hDiff hS).analyticAt (hS.mem_nhds h0),
    hUniform.taylorSeries_eq_of_eventually_coeff_eq hDiff hS h0 ?_⟩
  intro n
  filter_upwards [eventually_ge_atTop (s n)] with t ht
  have hSum : (fun z ↦ ∑ i ∈ t, F i z) = ∑ i ∈ t, F i := by
    funext z
    exact (Finset.sum_apply z t F).symm
  rw [hSum]
  rw [TauCeti.taylorSeries_sum t (fun i _ ↦ hF i 0 h0), map_sum, coeff_map, coeff_mk, map_sum]
  simp only [hP, coeff_map]
  exact (Finset.sum_subset ht fun i _ hi ↦ by rw [hs n i hi, map_zero]).symm

/-- Applying the normal-sum criterion to monomials gives a rational power
series with a finite coefficient formula. -/
theorem rational_taylorSeries_monomials {ι : Type*} {S : Set ℂ} (hS : IsOpen S) (h0 : 0 ∈ S)
    (e : ι → ℕ) (c : ι → ℚ) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i z, z ∈ S → ‖(c i : ℂ) * z^(e i)‖ ≤ u i)
    (s : ℕ → Finset ι) (hs : ∀ n i, e i = n → i ∈ s n) :
    AnalyticAt ℂ (fun z ↦ ∑' i, (c i : ℂ) * z^(e i)) 0 ∧
      TauCeti.taylorSeries (fun z ↦ ∑' i, (c i : ℂ) * z^(e i)) 0 =
        PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.mk fun n ↦ ∑ i ∈ s n, if n = e i then c i else 0) := by
  let F (i : ι) (z : ℂ) := (c i : ℂ) * z^(e i)
  let P (i : ι) : PowerSeries ℚ := PowerSeries.C (c i) * PowerSeries.X^(e i)
  have hP (i : ι) : TauCeti.taylorSeries (F i) 0 = PowerSeries.map (algebraMap ℚ ℂ) (P i) := by
    change TauCeti.taylorSeries ((fun _ : ℂ ↦ (c i : ℂ)) * (fun z : ℂ ↦ z^(e i))) 0 = _
    rw [TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow _),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow_id]
    simp [P]
  have hcut (n : ℕ) (i : ι) (h : i ∉ s n) : coeff n (P i) = 0 := by
    change coeff n (PowerSeries.C (c i) * PowerSeries.X^(e i)) = 0
    rw [coeff_C_mul_X_pow, ite_eq_right (fun he ↦ h (hs n i he.symm))]
  simpa only [P, coeff_C_mul_X_pow] using rational_taylorSeries_tsum hS h0 hu
    (F := F) (fun _ _ _ ↦ by unfold F; fun_prop) hb hP s hcut

end DegreeNine
