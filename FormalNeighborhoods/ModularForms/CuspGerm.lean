module

public import FormalNeighborhoods.Analysis.LaurentSystem
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

/-! # Laurent expansions of meromorphic cusp germs -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open Filter Function Matrix TauCeti.meromorphicGerms
open scoped Topology
open UpperHalfPlane TauCeti.UpperHalfPlane

/-- The Laurent series of the meromorphic cusp germ equals the Laurent
(q)-expansion of the original function at the same width. -/
theorem laurentQExpansion_eq_cusp_germ {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hf : MeromorphicAt (UpperHalfPlane.cuspFunction h f) 0) :
    laurentQExpansion h f = laurentSeries 0 (mk _ hf) := by
  obtain ⟨k, hk⟩ := exists_neg_le_meromorphicOrderAt_cuspFunction h f
  let g : ℍ → ℂ := fun τ ↦ Function.Periodic.qParam h (τ : ℂ)^k * f τ
  have hg := analyticAt_cuspFunction_qParam_pow_mul hf hk
  have hrep : ((mk _ hf : TauCeti.meromorphicGerms ℂ 0) : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      (fun z : ℂ ↦ ((z - 0)^k)⁻¹ * UpperHalfPlane.cuspFunction h g z) := by
    rw [TauCeti.meromorphicGerms.coe_mk, Germ.coe_eq]
    filter_upwards [cuspFunction_qParam_pow_mul_eventuallyEq hh k f, self_mem_nhdsWithin]
      with z hz hz0
    rw [sub_zero, hz, inv_mul_cancel_left₀ (pow_ne_zero k hz0)]
  have hTaylor : UpperHalfPlane.qExpansion h g = TauCeti.taylorSeries (UpperHalfPlane.cuspFunction h g) 0 := by
    apply PowerSeries.ext
    intro n
    rw [UpperHalfPlane.qExpansion_coeff, hg.coeff_taylorSeries_eq_iteratedDeriv_div]
    rw [div_eq_mul_inv, mul_comm]
  rw [laurentQExpansion_eq hh hf hk, laurentSeries_eq hg hrep]
  change _ * ((UpperHalfPlane.qExpansion h g : PowerSeries ℂ) : LaurentSeries ℂ) = _
  rw [hTaylor]

/-- A rational solution of the formal system gives the Laurent expansions of the components
of the upper half-plane function at the specified cusp width. -/
theorem rational_laurent_cusp_solution {n : Type*} [Fintype n] [DecidableEq n]
    {h : ℝ} (hh : 0 < h) {f : ℍ → n → ℂ} {A : ℂ → Matrix n n ℂ} {r : ℂ → n → ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) 0) (hD : (A 0).det ≠ 0)
    (hr : ∀ i, MeromorphicAt (fun t ↦ r t i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), A t *ᵥ (fun i ↦ UpperHalfPlane.cuspFunction h (fun τ ↦ f τ i) t) = r t)
    (P : Matrix n n (LaurentSeries ℚ)) (s : n → LaurentSeries ℚ) (hP : P.det ≠ 0)
    (hAP : ∀ i j, laurentSeries 0 (mk (fun t ↦ A t i j) (hA i j).meromorphicAt) =
      rationalLaurent (P i j))
    (hrs : ∀ i, laurentSeries 0 (mk (fun t ↦ r t i) (hr i)) = rationalLaurent (s i)) :
    ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction h (fun τ ↦ f τ i)) 0 ∧
      laurentQExpansion h (fun τ ↦ f τ i) = rationalLaurent ((P⁻¹ *ᵥ s) i) := by
  obtain ⟨hx, hX⟩ := rational_laurent_solution hA hD hr he P s hP hAP hrs
  intro i
  exact ⟨hx i, (laurentQExpansion_eq_cusp_germ hh (hx i)).trans (hX i)⟩

end FormalNeighborhoods
