module

public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-! The holomorphic normal frame v on the cover, not the unitary frame w. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open TauCeti
open scoped ComplexConjugate

/-- D on a coefficient multiplying v^m. The frame v is holomorphic. -/
@[expose] def normalD (τ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(τ - conj τ) * conjWirtingerDeriv f z 1

theorem period_ne_conj {τ : ℂ} (hτ : 0 < τ.im) : τ ≠ conj τ := by
  intro e
  have h := congrArg Complex.im e
  rw [Complex.conj_im] at h
  exact (ne_of_gt hτ).elim (eq_zero_of_neg_eq h.symm)

/-- Local regularity of the leading coefficient in the kernel equation. -/
theorem normalD_eq_zero_iff {τ z : ℂ} (hτ : 0 < τ.im) {f : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    normalD τ f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [normalD, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (sub_ne_zero.mpr (period_ne_conj hτ)))]
  exact (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf).symm

theorem normalD_mul (τ : ℂ) {z : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    normalD τ (fun y ↦ f y * g y) z = f z * normalD τ g z + g z * normalD τ f z := by
  unfold normalD
  rw [conjWirtingerDeriv_fun_mul hf hg]
  change -(τ - conj τ) * (f z * conjWirtingerDeriv g z 1 + g z * conjWirtingerDeriv f z 1) = _
  rw [mul_add, mul_left_comm _ (f z), mul_left_comm _ (g z)]

end EllipticNeighborhoods
