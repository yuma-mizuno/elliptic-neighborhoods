module

import FormalNeighborhoods.Analysis.HolomorphicPart
import FormalNeighborhoods.ModularForms.LaurentExpansion
import FormalNeighborhoods.ModularForms.ShadowDepth

/-!
# Consequences of the analytic hypotheses

These examples use arbitrary functions and periods. In particular, they
require no elliptic curve, wall coefficients or degree-nine formulas.
-/

namespace FormalNeighborhoods.Checks

open TauCeti.UpperHalfPlane

/-- Two completions with the same boundary values and lower-variable
derivative agree on the product of the two half-planes. -/
example {F G : ℂ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : HasHolomorphicPart F f) (hG : HasHolomorphicPart G f)
    {τ u : ℂ} (hτ : 0 < τ.im) (hu : u.im < 0)
    (hd : ∀ z : ℂ, z.im < 0 → ∃ w, HasDerivAt (F τ) w z ∧ HasDerivAt (G τ) w z) :
    F τ u = G τ u :=
  sub_eq_zero.mp ((sub_eq_of_same_deriv (hF.tendsto hτ) (hG.tendsto hτ) hd u hu).trans
    (sub_self _))

/-- The holomorphic part has depth zero and hence satisfies every depth bound. -/
example {F : ℂ → ℂ → ℂ} {f : ℂ → ℂ} (hf : HasHolomorphicPart F f) (d : ℕ) :
    ShadowDepthLE d f :=
  ((shadowDepthLE_zero_iff f).mpr hf.holomorphic).mono (Nat.zero_le d)

/-- Agreement of all Laurent coefficients determines a periodic function
at every point of the upper half-plane. -/
example {h : ℝ} {F G : UpperHalfPlane → ℂ}
    (hF : HasLaurentExpansion h F) (hG : HasLaurentExpansion h G)
    (he : ∀ n : ℤ, (laurentQExpansion h F).coeff n = (laurentQExpansion h G).coeff n) :
    F = G := by
  funext τ
  have hs := hF.hasSum τ
  simp_rw [he] at hs
  exact hs.unique (hG.hasSum τ)

end FormalNeighborhoods.Checks
