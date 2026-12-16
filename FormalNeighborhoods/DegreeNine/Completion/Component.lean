module

public import FormalNeighborhoods.Analysis.HolomorphicPart
public import FormalNeighborhoods.DegreeNine.Completion.Primitive
public import FormalNeighborhoods.DegreeNine.Completion.CuspGrowth

/-!
# Scalar laws for the completed wall components

Each scalar completion is analytic in the independent upper and lower
variables, tends locally uniformly to its holomorphic part, and satisfies
the modular transformations and diagonal shadow equation.
-/

public section
noncomputable section

namespace DegreeNine

open FormalNeighborhoods (HasHolomorphicPart)

open Filter Set
open scoped ComplexConjugate BigOperators

/-- Analytic, modular, and differential laws for each completed component. -/
theorem mock_component (m : ℕ) (k : Fin m) :
    HasHolomorphicPart (H m k) (fun τ ↦ g τ m k) ∧
    (∀ τ u : ℂ, 0 < τ.im → u.im < 0 →
      H m k (τ+1) (u+1) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ)^2 / (2*m) - (k.val : ℂ)/2)) *
          H m k τ u) ∧
    (∀ τ u : ℂ, 0 < τ.im → u.im < 0 →
      H m k (-1/τ) (-1/u) =
        Complex.sqrt (-Complex.I*τ)^(3*(m-1)) *
          ((-1 : ℂ)^(m+1)/(Real.sqrt m : ℂ) *
            ∑ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * (-(k.val : ℂ)*j.val/m)) *
              H m j τ u)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖H m k τ (conj τ)‖ ≤ Real.exp (C*τ.im)) ∧
    (∀ τ : ℂ, 0 < τ.im →
      TauCeti.conjWirtingerDeriv (fun z ↦ H m k z (conj z)) τ 1 =
        source m k τ (conj τ) (fun a _ i ↦ H a i τ (conj τ))) := by
  refine ⟨⟨holomorphic m k, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [H_eq, domain] using completed_spec.analytic m k
  · simpa only [H_eq] using completed_spec.limit m k
  · simpa only [H_eq, diagonal] using analytic_diagonal_of_completion completed_spec m k
  · intro τ u hτ hu
    simpa [H_eq, T, phase, Function.Periodic.qParam] using
      congrFun (completed_translate τ u hτ hu m) k
  · intro τ u hτ hu
    simpa only [H_eq, Pi.smul_apply, smul_eq_mul, J, S_apply_exponential,
      Function.Periodic.qParam, Complex.ofReal_one, div_one] using
      congrFun (completed_invert τ u hτ hu m k.pos) k
  · obtain ⟨C, hC, hGrowth⟩ := diagonal_cusp_growth m
    exact ⟨C, hC, by simpa only [H_eq, diagonal] using hGrowth k⟩
  · intro τ hτ
    rw [source_eq]
    simpa only [H_eq, diagonal] using diagonal_anomaly m τ hτ k

end DegreeNine
