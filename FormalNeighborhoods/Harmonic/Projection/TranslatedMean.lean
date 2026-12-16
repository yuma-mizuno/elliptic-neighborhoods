module


public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Translated domains for harmonic means

The torus mean of a lattice-periodic function can be evaluated on any translated fundamental
rectangle. For a first-periodic coefficient the transverse constant term likewise has no
dependence on the horizontal integration origin.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology
/-- The integral of a lattice-periodic function over a translated fundamental rectangle equals its
torus mean. -/
theorem torusMean_eq_translated_rectangle (d : Data) {f : ℂ → ℂ}
    (h₁ : Function.Periodic f 1) (hτ : Function.Periodic f d.τ) (r₀ s₀ : ℝ) :
    torusMean d f = ∫ s in s₀..s₀ + 1, ∫ r in r₀..r₀ + 1, f (r + s * d.τ) := by
  let I (s : ℝ) := ∫ r in r₀..r₀ + 1, f (r + s * d.τ)
  have hp (s : ℝ) : Function.Periodic (fun r : ℝ ↦ f (r + s * d.τ)) 1 := by
    intro r
    change f (((r + 1 : ℝ) : ℂ) + s * d.τ) = _
    push_cast
    rw [add_right_comm, h₁]
  have hI : Function.Periodic I 1 := by
    intro s
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    push_cast
    rw [add_mul, one_mul, ← add_assoc, hτ]
  have e (s : ℝ) : (∫ r in (0 : ℝ)..1, f (r + s * d.τ)) = I s := by
    simpa only [zero_add] using (hp s).intervalIntegral_add_eq 0 r₀
  simp_rw [torusMean, e]
  simpa only [zero_add] using hI.intervalIntegral_add_eq 0 s₀


/-- The constant term of a periodic entire function is unchanged by complex translation
of the horizontal integration segment. -/
theorem transverseCT_eq_integral_add {F : Series} (hF : Entire F) (hper : PeriodicSeries F)
    (m : ℕ) (z : ℂ) :
    transverseCT m F = ∫ r in (0 : ℝ)..1, coeff m F (r + z) := by
  let f := coeff m F
  have hf : Differentiable ℂ f := fun w ↦ (hF m w).differentiableAt
  obtain ⟨G, hG⟩ := hf.isExactOn_univ
  have hprim (w : ℂ) : HasDerivAt G (f w) w := hG w (mem_univ w)
  let D := fun w : ℂ ↦ G (w + 1) - G w
  have hd (w : ℂ) : HasDerivAt D 0 w := by
    have hg : HasDerivAt (fun v : ℂ ↦ G (v + 1)) (f (w + 1)) w := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hprim (w + 1)).comp w ((hasDerivAt_id w).add_const 1)
    have h := hg.fun_sub (hprim w)
    rw [show f (w + 1) = f w from hper m w, sub_self] at h
    exact h
  have hi (w : ℂ) : (∫ r in (0 : ℝ)..1, f ((r : ℂ) + w)) = D w := by
    have hc : ContinuousOn (fun t : ℝ ↦ f (w + t • (1 : ℂ))) (Icc 0 1) :=
      (hf.continuous.comp (by fun_prop)).continuousOn
    have hh := intervalIntegral.integral_unitInterval_deriv_eq_sub (z₀ := w) (z₁ := (1 : ℂ))
      hc (fun t _ ↦ hprim _)
    simp only [one_smul, Complex.real_smul, mul_one] at hh
    change _ = G (w + 1) - G w
    rw [← hh]
    exact intervalIntegral.integral_congr fun t _ ↦ congrArg f (add_comm _ _)
  have he := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt)
    (fun w ↦ (hd w).deriv) 0 z
  exact (by simpa only [transverseCT, add_zero, f] using hi 0 :
    transverseCT m F = D 0).trans (he.trans (hi z).symm)


end FormalNeighborhoods
