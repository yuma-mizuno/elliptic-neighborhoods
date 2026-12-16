module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An identity theorem on the product of the upper and lower half-planes. -/

public section

namespace FormalNeighborhoods

open Filter Set
open scoped ComplexConjugate Topology

local notation "halfPlanes" =>
  Set.ofPred (fun p : ℂ × ℂ ↦ 0 < Complex.im (Prod.fst p) ∧ Complex.im (Prod.snd p) < 0)

private theorem eqOn_of_real_interval {f g : ℂ → ℂ} {U : Set ℂ} {x : ℝ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U)
    (hx : (x : ℂ) ∈ U) (he : ∀ᶠ t : ℝ in 𝓝 x, f t = g t) : EqOn f g U := by
  apply hf.eqOn_of_preconnected_of_frequently_eq hg hU hx
  have ht : Tendsto (fun u : ℝ ↦ (u : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  by_contra! h
  have hbad := ht.eventually h
  have hgood := he.filter_mono (nhdsWithin_le_nhds (s := ({x} : Set ℝ)ᶜ))
  obtain ⟨_, hf⟩ := ((hbad.and hgood).mono fun _ h ↦ h.1 h.2).exists
  exact hf

private def polarized (x y : ℂ) : ℂ × ℂ := (x+Complex.I*y, x-Complex.I*y)

private theorem polarized_mem (x y : ℂ) :
    polarized x y ∈ halfPlanes ↔ -y.re < x.im ∧ x.im < y.re := by
  change _ < _ ∧ _ < _ ↔ _
  simp only [polarized, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

private theorem analytic_polarized_left (x y : ℂ) :
    AnalyticAt ℂ (fun u ↦ polarized u y) x := by
  exact (analyticAt_id.add analyticAt_const).prod (analyticAt_id.sub analyticAt_const)

private theorem analytic_polarized_right (x y : ℂ) :
    AnalyticAt ℂ (polarized x) y := by
  have h : AnalyticAt ℂ (fun t : ℂ ↦ Complex.I*t) y := analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.add h).prod (analyticAt_const.sub h)

/-- A holomorphic function on the two half-planes is determined on the conjugate diagonal. -/
theorem eqOn_of_conjugate_diagonal {f g : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f halfPlanes) (hg : AnalyticOnNhd ℂ g halfPlanes)
    (he : ∀ τ : ℂ, 0 < τ.im → f (τ,conj τ) = g (τ,conj τ)) : EqOn f g halfPlanes := by
  have hreal (x : ℝ) (y : ℂ) (hy : 0 < y.re) : f (polarized x y) = g (polarized x y) := by
    let V := {y : ℂ | 0 < y.re}
    have hv (t : ℂ) (ht : t ∈ V) : polarized (x : ℂ) t ∈ halfPlanes := by
      change 0 < t.re at ht
      exact (polarized_mem _ _).mpr ⟨by simpa using ht, by simpa using ht⟩
    have H := eqOn_of_real_interval (x := 1) (U := V) (f := fun t ↦ f (polarized x t))
      (g := fun t ↦ g (polarized x t))
      (fun z hz ↦ (hf _ (hv z hz)).comp (analytic_polarized_right _ z))
      (fun z hz ↦ (hg _ (hv z hz)).comp (analytic_polarized_right _ z))
      (convex_halfSpace_re_gt 0).isPreconnected (by simp [V])
    apply H _ hy
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have him : 0 < ((x : ℂ) + Complex.I * (t : ℂ)).im := by simp [Complex.mul_im, ht]
    have h := he _ him
    simpa [polarized, map_mul, Complex.conj_I, sub_eq_add_neg] using h
  intro p hp
  let x := (p.1+p.2)/2
  let y := (p.1-p.2)/(2*Complex.I)
  have heq : polarized x y = p := by
    apply Prod.ext <;> dsimp only [polarized, x, y] <;> field_simp [Complex.I_ne_zero] <;> ring
  have hℓ := (polarized_mem x y).mp (heq ▸ hp)
  have hy : 0 < y.re := by linarith [hℓ.1,hℓ.2]
  let U := {x : ℂ | -y.re < x.im} ∩ {x : ℂ | x.im < y.re}
  have hv (t : ℂ) (ht : t ∈ U) : polarized t y ∈ halfPlanes := (polarized_mem _ _).mpr ht
  have H := eqOn_of_real_interval (x := 0) (U := U) (f := fun t ↦ f (polarized t y))
    (g := fun t ↦ g (polarized t y))
    (fun z hz ↦ (hf _ (hv z hz)).comp (f := fun t ↦ polarized t y) (analytic_polarized_left z y))
    (fun z hz ↦ (hg _ (hv z hz)).comp (f := fun t ↦ polarized t y) (analytic_polarized_left z y))
    ((convex_halfSpace_im_gt (-y.re)).inter (convex_halfSpace_im_lt y.re)).isPreconnected
    (by simp [U, hy])
    (Eventually.of_forall fun t : ℝ ↦ hreal t y hy)
  exact heq ▸ H hℓ

end FormalNeighborhoods
