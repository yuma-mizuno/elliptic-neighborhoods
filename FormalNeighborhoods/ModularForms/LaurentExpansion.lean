module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Laurent expansions of periodic holomorphic functions

A pole at the cusp contributes only finitely many negative powers.
Holomorphy in the half-plane gives convergence on the full punctured
unit disc, so the series recovers the function at every point.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open UpperHalfPlane Filter Function TauCeti.UpperHalfPlane
open scoped Manifold Topology

/-- Analytic hypotheses and convergence of the Laurent expansion at infinity.
The period and the function are arbitrary. No order or coefficients are supplied. -/
structure HasLaurentExpansion (h : ℝ) (F : UpperHalfPlane → ℂ) : Prop where
  width_pos : 0 < h
  holomorphic : MDiff F
  periodic : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) h
  meromorphic : MeromorphicAt (UpperHalfPlane.cuspFunction h F) 0

/-- Meromorphy at the cusp and holomorphy in the half-plane give convergence
of the Laurent expansion at every point of the half-plane. -/
theorem HasLaurentExpansion.hasSum {h : ℝ} {f : ℍ → ℂ}
    (he : HasLaurentExpansion h f) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (laurentQExpansion h f).coeff n *
      Function.Periodic.qParam h (τ : ℂ)^n) (f τ) := by
  obtain ⟨hh,hfhol,hfper,hf⟩ := he
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  let g (t : ℍ) := Function.Periodic.qParam h (t : ℂ)^k * f t
  have hgper : Periodic (g ∘ UpperHalfPlane.ofComplex) h :=
    periodic_qParam_pow_mul_comp_ofComplex hfper k
  have hghol : MDiff g :=
    ((Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).pow k).mul hfhol
  have hgan : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h g) 0 :=
    analyticAt_cuspFunction_qParam_pow_mul hf hk
  have hgbdd : IsBoundedAtImInfty g := by
    refine ((hgan.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hh)).isBigO_one ℝ).congr_left
      fun t ↦ ?_
    exact eq_cuspFunction t hh.ne' hgper
  have hsum := UpperHalfPlane.hasSum_qExpansion hh hgper hghol hgbdd τ
  have hq : Function.Periodic.qParam h (τ : ℂ) ≠ 0 := Periodic.qParam_ne_zero _
  have hsum' : HasSum
      (fun n : ℕ ↦ (laurentQExpansion h f).coeff ((n : ℤ) - k) *
        Function.Periodic.qParam h (τ : ℂ)^((n : ℤ) - k)) (f τ) := by
    convert hsum.mul_left (Function.Periodic.qParam h (τ : ℂ)^k)⁻¹ using 1
    · funext n
      rw [laurentQExpansion_coeff_natCast_sub hh hf hk, zpow_sub₀ hq, zpow_natCast]
      simp only [g, smul_eq_mul]
      field_simp
      rw [zpow_natCast]
    · change f τ = (Function.Periodic.qParam h (τ : ℂ)^k)⁻¹ *
        (Function.Periodic.qParam h (τ : ℂ)^k * f τ)
      rw [inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
  have hinj : Injective fun n : ℕ ↦ (n : ℤ) - k := fun a b hab ↦ by simpa using hab
  refine (hinj.hasSum_iff fun n hn ↦ ?_).mp hsum'
  have hn' : n < -k := by
    by_contra! hle
    exact hn ⟨(n+k).toNat, by simp only; omega⟩
  rw [laurentQExpansion_coeff_eq_zero_of_lt_neg hk hn', zero_mul]

end FormalNeighborhoods
