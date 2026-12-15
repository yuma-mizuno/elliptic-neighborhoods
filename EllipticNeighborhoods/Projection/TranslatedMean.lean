module

public import EllipticNeighborhoods.Projection.HarmonicPeriod
public import EllipticNeighborhoods.Projection.WallResidue
import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology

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

/-- Integrating a horizontal coefficient pairing across one vertical period gives the torus
mean of the function represented by those coefficients. -/
theorem integral_transverseCT_eq_torusMean (d : Data) (m : ℕ) (b : ℝ)
    {F : ℝ → Series} {f : ℂ → ℂ}
    (hcoeff : ∀ s r : ℝ, coeff m (F s) (r : ℂ) = f (r + s * d.τ))
    (h₁ : Function.Periodic f 1) (hτ : Function.Periodic f d.τ) :
    (∫ s in b - 1..b, transverseCT m (F s)) = torusMean d f := by
  have h (s : ℝ) : transverseCT m (F s) = ∫ r in (0 : ℝ)..1, f (r + s * d.τ) :=
    intervalIntegral.integral_congr fun r _ ↦ hcoeff s r
  simp_rw [h]
  simpa only [zero_add, sub_add_cancel] using
    (torusMean_eq_translated_rectangle d h₁ hτ 0 (b - 1)).symm

end EllipticNeighborhoods
