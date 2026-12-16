module

public import FormalNeighborhoods.Analysis.LowerHalfPlane
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Holomorphic parts of two-variable functions

A function on the upper half-plane arises as a locally uniform boundary
value of a holomorphic function of two independent variables. Restriction
to the conjugate diagonal gives the associated real analytic function.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open Filter
open scoped ComplexConjugate Topology

/-- The holomorphic part of a two-variable completion, recovered locally
uniformly as the lower variable tends to −i∞. -/
structure HasHolomorphicPart (F : ℂ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im}
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2)
    {p : ℂ × ℂ | 0 < p.1.im ∧ p.2.im < 0}
  limit : ∀ K ⊆ {τ : ℂ | 0 < τ.im}, IsCompact K →
    TendstoUniformlyOn (fun (u : ℂ) τ ↦ F τ u) f (comap Complex.im atBot) K
  diagonal : AnalyticOnNhd ℝ (fun τ ↦ F τ (conj τ)) {τ : ℂ | 0 < τ.im}

/-- The compact-uniform boundary condition gives the value at any fixed point. -/
theorem HasHolomorphicPart.tendsto {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} (h : HasHolomorphicPart F f)
    {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (F τ) (comap Complex.im atBot) (𝓝 (f τ)) :=
  (h.limit {τ} (Set.singleton_subset_iff.mpr hτ) isCompact_singleton).tendsto_at (by simp)

/-- A completion determines its holomorphic part on the upper half-plane.
No values of either boundary function outside the half-plane are prescribed. -/
theorem HasHolomorphicPart.eqOn {F : ℂ → ℂ → ℂ} {f g : ℂ → ℂ}
    (hf : HasHolomorphicPart F f) (hg : HasHolomorphicPart F g) :
    Set.EqOn f g {τ : ℂ | 0 < τ.im} := by
  have := im_atBot_neBot
  exact fun _ hτ ↦ tendsto_nhds_unique (hf.tendsto hτ) (hg.tendsto hτ)

end FormalNeighborhoods
