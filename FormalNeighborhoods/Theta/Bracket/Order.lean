module

public import FormalNeighborhoods.Theta.Bracket.Basic
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Leading order of the theta bracket

The local coefficient is the difference of the two pole orders weighted by the
heights, times the two nonzero leading coefficients.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open Filter
open scoped Topology

private theorem deriv_zpow_factor (r : ℤ) (u : ℂ → ℂ) {x z : ℂ} (hz : z - x ≠ 0)
    (ha : DifferentiableAt ℂ u z) :
    deriv (fun w ↦ (w-x)^r * u w) z =
      (z-x)^(r-1) * ((r : ℂ) * u z + (z-x) * deriv u z) := by
  have hr : HasDerivAt (fun w : ℂ ↦ (w-x)^r)
      ((r : ℂ) * (z-x)^(r-1)) z := by
    have hs : HasDerivAt (fun w : ℂ ↦ w-x) 1 z := (hasDerivAt_id z).sub_const x
    simpa only [Function.comp_def, mul_one] using
      (hasDerivAt_zpow r (z-x) (Or.inl hz)).comp z hs
  rw [(hr.fun_mul ha.hasDerivAt).deriv]
  have h : (z-x)^(r-1) * (z-x) = (z-x)^r := by
    rw [← zpow_add_one₀ hz, sub_add_cancel]
  linear_combination -(deriv u z) * h

theorem thetaBracket_order {x : ℂ} {f g : ℂ → ℂ} (a b : ℕ)
    (hf : MeromorphicAt f x) (hg : MeromorphicAt g x) {r s : ℤ}
    (hor : meromorphicOrderAt f x = r) (hos : meromorphicOrderAt g x = s)
    (h : (b : ℤ) * r ≠ (a : ℤ) * s) :
    meromorphicOrderAt (thetaBracket a b f g) x = ↑(r+s-1) := by
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hm : MeromorphicAt (thetaBracket a b f g) x := by
    unfold thetaBracket
    exact ((((MeromorphicAt.const (b : ℂ) x).mul hg).mul hf.deriv).sub
      (((MeromorphicAt.const (a : ℂ) x).mul hf).mul hg.deriv)).div
      (MeromorphicAt.const _ _)
  obtain ⟨u, hu, hun, heU⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hor
  obtain ⟨v, hv, hvn, heV⟩ := (meromorphicOrderAt_eq_int_iff hg).mp hos
  let w (z : ℂ) :=
    ((b * (r : ℂ) - a * (s : ℂ)) * u z * v z +
      (z-x) * (b * v z * deriv u z - a * u z * deriv v z)) / kappa
  refine (meromorphicOrderAt_eq_int_iff hm).mpr
    ⟨w, ?_, ?_, ?_⟩
  · dsimp only [w]
    have hdu := hu.deriv
    have hdv := hv.deriv
    fun_prop
  · have hn : (b : ℂ) * r - a * (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    simp only [w, sub_self, zero_mul, add_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hn hun) hvn) hk
  · have heU' : f =ᶠ[𝓝[≠] x] fun z ↦ (z-x)^r * u z := by
      simpa only [Filter.EventuallyEq, smul_eq_mul] using heU
    have heV' : g =ᶠ[𝓝[≠] x] fun z ↦ (z-x)^s * v z := by
      simpa only [Filter.EventuallyEq, smul_eq_mul] using heV
    filter_upwards [heU', heV', heU'.nhdsNE_deriv, heV'.nhdsNE_deriv,
      hu.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hv.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with
      z hU hV hdu hdv hAu hAv hz
    have hn : z - x ≠ 0 := sub_ne_zero.mpr hz
    have hleft : (z-x)^s * (z-x)^(r-1) = (z-x)^(r+s-1) := by
      rw [← zpow_add₀ hn]
      congr 1
      omega
    have hright : (z-x)^r * (z-x)^(s-1) = (z-x)^(r+s-1) := by
      rw [← zpow_add₀ hn]
      congr 1
      omega
    simp only [thetaBracket, hU, hV, hdu, hdv, deriv_zpow_factor _ _ hn hAu.differentiableAt,
      deriv_zpow_factor _ _ hn hAv.differentiableAt, smul_eq_mul, w]
    linear_combination
      ((b : ℂ) * v z * ((r : ℂ) * u z + (z-x) * deriv u z) / kappa) * hleft -
      ((a : ℂ) * u z * ((s : ℂ) * v z + (z-x) * deriv v z) / kappa) * hright

end FormalNeighborhoods
