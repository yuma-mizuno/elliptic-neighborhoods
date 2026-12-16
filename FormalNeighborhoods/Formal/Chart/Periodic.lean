module

public import FormalNeighborhoods.Formal.Flow.Substitution
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Periodic formal charts

The chart action and composition preserve periodic coefficients when the base coordinate is a periodic perturbation of the identity. Hamiltonian wall charts have this form.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

theorem ChartMap.act_periodic {A : ChartMap} (pZ : PeriodicSeries (A.Z - Series.base))
    (pR : PeriodicSeries A.R) {F : Series} (pF : PeriodicSeries F) : PeriodicSeries (A.act F) := by
  have hZ₀ (z : ℂ) : coeff 0 A.Z (z + 1) = coeff 0 A.Z z + 1 := by
    have h := pZ 0 z
    simp only [map_sub, Pi.sub_apply, Series.base, coeff_zero_C, id_eq] at h
    linear_combination h
  have hZ' : PeriodicSeries (A.Z - C (coeff 0 A.Z)) := by
    intro j z
    by_cases hj : j = 0
    · subst j
      simp only [map_sub, coeff_zero_C, sub_self]
      rfl
    · have h := pZ j z
      simp only [map_sub, Pi.sub_apply, Series.base, coeff_C, hj, ↓reduceIte,
        Pi.zero_apply, sub_zero] at h ⊢
      exact h
  have hDeriv (j k : ℕ) (z : ℂ) :
      iteratedDeriv k (coeff j F) (z + 1) = iteratedDeriv k (coeff j F) z := by
    have h : (fun z : ℂ ↦ coeff j F (z+1)) = coeff j F := funext (pF j)
    have he := congrFun (iteratedDeriv_comp_add_const k (coeff j F) (1 : ℂ)) z
    rw [h] at he
    exact he.symm
  have hP (k j : ℕ) : PeriodicSeries ((A.Z - C (coeff 0 A.Z))^k * (X * A.R)^j) := by
    have hp {U : Series} (hU : PeriodicSeries U) (n : ℕ) : PeriodicSeries (U^n) := by
      induction n with
      | zero => intro j z; rw [pow_zero, coeff_one]; split_ifs <;> rfl
      | succ n ih => rw [pow_succ]; exact ih.mul hU
    exact (hp hZ' k).mul (hp (PeriodicSeries.X.mul pR) j)
  intro m z
  simp only [ChartMap.act, Series.pull, coeff_mk, hZ₀, hDeriv, hP _ _ m z]

theorem ChartMap.compose_periodic {A B : ChartMap} (eZB : Entire B.Z)
    (pZA : PeriodicSeries (A.Z - Series.base)) (pRA : PeriodicSeries A.R)
    (pZB : PeriodicSeries (B.Z - Series.base)) (pRB : PeriodicSeries B.R) :
    PeriodicSeries ((A.compose B).Z - Series.base) ∧ PeriodicSeries (A.compose B).R := by
  have hp := ChartMap.act_periodic pZA pRA pZB
  have hr := ChartMap.act_periodic pZA pRA pRB
  refine ⟨?_, pRA.mul hr⟩
  rw [show (A.compose B).Z - Series.base = A.act (B.Z - Series.base) + (A.Z - Series.base) by
    rw [A.act_sub eZB Entire.base, A.act_base, ChartMap.compose]; abel]
  intro j z
  simp only [map_add, Pi.add_apply, hp j z, pZA j z]

theorem flowChart_leading (H : Series) (hH : coeff 0 H = 0) :
    coeff 0 (flowChart H).Z = id ∧ coeff 0 (flowChart H).R = 1 := by
  have hH₀ : WallConstantTerm.AgreeBelow 1 H 0 :=
    (WallConstantTerm.agreeBelow_one_iff _ _).mpr (hH.trans (map_zero _).symm)
  have hX₀ : WallConstantTerm.AgreeBelow 1 (X : Series) 0 :=
    (WallConstantTerm.agreeBelow_one_iff _ _).mpr (by simp)
  constructor
  · change coeff 0 (flow poleDerivative 0 H Series.base) = id
    rw [WallConstantTerm.coeff_flow_zero, Series.base, coeff_zero_C]
  · change coeff 0 (Series.tail (poleFlow 0 H X)) = 1
    rw [Series.tail, coeff_mk, poleFlow_identity_below 0 Nat.zero_lt_one hH₀ hX₀ 1 (by decide), coeff_one_X]

theorem flowChart_regular {H : Series} (eH : Entire H) (pH : PeriodicSeries H) :
    Entire (flowChart H).Z ∧ Entire (flowChart H).R ∧
      PeriodicSeries ((flowChart H).Z - Series.base) ∧ PeriodicSeries (flowChart H).R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Entire (poleFlow 0 H Series.base)
    exact eH.poleFlow Entire.base 0
  · intro j z
    change AnalyticAt ℂ (coeff j (Series.tail (poleFlow 0 H X))) z
    rw [Series.tail, coeff_mk]
    exact eH.poleFlow Entire.X 0 (j+1) z
  · change PeriodicSeries (poleFlow 0 H Series.base - Series.base)
    exact periodic_poleFlow_base_difference pH
  · intro j
    change Function.Periodic (coeff j (Series.tail (poleFlow 0 H X))) 1
    rw [Series.tail, coeff_mk]
    exact pH.poleFlow PeriodicSeries.X 0 (j+1)

end FormalNeighborhoods
