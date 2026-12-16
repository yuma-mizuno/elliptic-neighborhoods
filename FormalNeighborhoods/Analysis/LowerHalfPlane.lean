module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Primitives on the lower half-plane

The limit as the imaginary part tends to negative infinity fixes the
constant of integration. Equality of derivatives can therefore be used
to compare primitives without choosing a base point.
-/

public section
noncomputable section
namespace FormalNeighborhoods
open Filter
open scoped Topology

theorem im_atBot_neBot : NeBot (comap Complex.im atBot) := by
  apply comap_neBot
  intro t ht
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem ht
  exact ⟨⟨0, y⟩, hy⟩

/-- Two primitives differ by the difference of their limits at the lower end. -/
theorem sub_eq_of_same_deriv {f g : ℂ → ℂ} {a b : ℂ}
    (hf : Tendsto f (comap Complex.im atBot) (𝓝 a))
    (hg : Tendsto g (comap Complex.im atBot) (𝓝 b))
    (hd : ∀ z : ℂ, z.im < 0 → ∃ w, HasDerivAt f w z ∧ HasDerivAt g w z)
    (u : ℂ) (hu : u.im < 0) : f u - g u = a - b := by
  have := im_atBot_neBot
  have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hzero (z : ℂ) (hz : z.im < 0) : HasDerivAt (fun x ↦ f x - g x) 0 z := by
    obtain ⟨w, hw, hw'⟩ := hd z hz
    have h := hw.sub hw'
    rw [sub_self] at h
    exact h
  have he : (fun x ↦ f x - g x) =ᶠ[comap Complex.im atBot] fun _ ↦ f u - g u := by
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with z hz
    exact ho.is_const_of_deriv_eq_zero (convex_halfSpace_im_lt 0).isPreconnected
      (fun x hx ↦ (hzero x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hzero x hx).deriv) hz hu
  exact tendsto_nhds_unique ((tendsto_const_nhds).congr' he.symm) (hf.sub hg)

/-- A primitive on the lower half-plane, normalized by its limit at −i∞.
The parameter τ is in the upper half-plane. Extension by zero fixes all
values outside this domain so that uniqueness holds for total functions. -/
structure IsNormalizedPrimitive (τ : ℂ) (D : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) : Prop where
  outside : ∀ u : ℂ, ¬ (0 < τ.im ∧ u.im < 0) → f u = 0
  deriv : 0 < τ.im → ∀ u : ℂ, u.im < 0 → HasDerivAt f (D u) u
  limit : 0 < τ.im → Tendsto f (comap Complex.im atBot) (𝓝 c)

/-- The value at the lower cusp fixes the additive constant of a primitive. -/
theorem IsNormalizedPrimitive.unique {τ c : ℂ} {D f g : ℂ → ℂ}
    (hf : IsNormalizedPrimitive τ D c f) (hg : IsNormalizedPrimitive τ D c g) : f = g := by
  funext u
  by_cases hu : 0 < τ.im ∧ u.im < 0
  · obtain ⟨hτ,hu⟩ := hu
    exact sub_eq_zero.mp ((FormalNeighborhoods.sub_eq_of_same_deriv (hf.limit hτ) (hg.limit hτ)
      (fun z hz ↦ ⟨_, hf.deriv hτ z hz, hg.deriv hτ z hz⟩) u hu).trans (sub_self _))
  · rw [hf.outside u hu, hg.outside u hu]

end FormalNeighborhoods
