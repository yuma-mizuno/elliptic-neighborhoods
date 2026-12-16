module

public import FormalNeighborhoods.Analytic.Vertical
import TauCeti.RingTheory.PowerSeries.Order

/-! Composition in the analytic local models induces Taylor substitution. -/

public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}


private theorem coeff_subst_mul_pow (P Q R : ℂ⟦X⟧) (hQ : constantCoeff Q = 0)
    (hR : constantCoeff R = 0) (n j : ℕ) :
    coeff n (P.subst Q * R^j) = ∑ k ∈ Finset.range (n+1-j), coeff k P * coeff n (Q^k * R^j) := by
  let S := ∑ k ∈ Finset.range (n+1), C (coeff k P) * Q^k
  have he : JetEq (n+1) (P.subst Q) S := by
    intro i hi
    rw [coeff_subst_eq_sum_range_of_lt P hQ hi]
    simp only [S, map_sum, coeff_C_mul, smul_eq_mul]
  have ord (U : ℂ⟦X⟧) (hu : constantCoeff U = 0) (k : ℕ) : JetEq k (U^k) 0 :=
    fun i hi ↦ (coeff_pow_eq_zero_of_lt hu hi).trans (map_zero _).symm
  rw [(he.mul (.refl _)) n (by omega)]
  simp only [S, Finset.sum_mul, mul_assoc, map_sum, coeff_C_mul]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [jetOrder_mul (ord Q hQ k) (ord R hR j) n (by omega), map_zero, mul_zero]

/-- The transverse jets of an analytic composition are represented by substitution of the
corresponding formal series. -/
theorem represents_comp {g u : Plane → ℂ} (hg : ∀ p, AnalyticAt ℂ g p)
    (hu : ∀ p, AnalyticAt ℂ u p) (eZ : Represents m g Z) (eV : Represents m u V)
    (v₀ : coeff 0 V = 0) (eF : Entire F) (hm : m ≤ n) :
    Represents m (fun p ↦ polynomialAt n F (g p,u p)) (Series.pull Z V F) := by
  intro z i hi
  let G : ℂ → ℂ := fun v ↦ g (z,v)
  let U : ℂ → ℂ := fun v ↦ u (z,v)
  let A (j : ℕ) : ℂ → ℂ := (coeff j F ∘ G) * U ^ j
  have eg : AnalyticAt ℂ G 0 := (hg _).comp (analyticAt_const.prod analyticAt_id)
  have eu : AnalyticAt ℂ U 0 := (hu _).comp (analyticAt_const.prod analyticAt_id)
  have he : (fun v ↦ polynomialAt n F (g (z,v),u (z,v))) =
      ∑ j ∈ Finset.range (n+1), A j := by
    funext v
    simp [A, G, U, polynomialAt, Finset.sum_apply]
  have hQ : constantCoeff (taylorSeries G 0 - C (G 0)) = 0 := by simp
  have hR : constantCoeff (taylorSeries U 0) = 0 := by
    rw [constantCoeff_taylorSeries, show U 0 = coeff 0 V z from eV.zero z, v₀]
    rfl
  have hQ' : JetEq (m+1) (taylorSeries G 0 - C (G 0)) (evaluateSeries z (Z - C (coeff 0 Z))) := by
    rw [map_sub, evaluateSeries_C, ← eZ.zero]
    intro k hk
    rw [map_sub, map_sub, show coeff k (taylorSeries G 0) = _ from eZ z k hk]
  rw [jetAt, he, taylorSeries_sum (f := A) _ (fun j _ ↦ ((eF j _).comp eg).mul (eu.pow j)),
    map_sum, coeff_evaluateSeries, Series.pull, coeff_mk]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_subset_range.mpr (by omega)) ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_sdiff.mp hj).2
    rw [Finset.mem_range] at hj'
    unfold A
    rw [taylorSeries_mul ((eF j _).comp eg) (eu.pow j), taylorSeries_pow eu]
    have hzero : JetEq j (taylorSeries U 0 ^ j) 0 :=
      fun k hk ↦ (coeff_pow_eq_zero_of_lt hR hk).trans (map_zero _).symm
    rw [((JetEq.refl _).mul hzero) i (by omega), mul_zero, map_zero]
  · intro j _
    unfold A
    rw [taylorSeries_mul ((eF j _).comp eg) (eu.pow j), taylorSeries_pow eu,
      taylorSeries_comp (eF j _) eg, coeff_subst_mul_pow _ _ _ hQ hR]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he' := ((hQ'.pow k).mul ((eV z).pow j)) i hi
    rw [← map_pow, ← map_pow, ← map_mul, coeff_evaluateSeries] at he'
    rw [(eF j _).coeff_taylorSeries_eq_iteratedDeriv_div, show G 0 = _ from eZ.zero z]
    rw [show G 0 = _ from eZ.zero z] at he'
    exact congrArg (fun c ↦ iteratedDeriv k (coeff j F) (coeff 0 Z z) / k.factorial * c) he'.symm

end FormalNeighborhoods.Analytic
