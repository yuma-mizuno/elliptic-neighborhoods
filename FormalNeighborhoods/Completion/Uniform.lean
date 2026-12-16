module

public import FormalNeighborhoods.Completion.Solution
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform control of the primitive, including arbitrarily large horizontal shifts. -/

public section
noncomputable section
namespace FormalNeighborhoods
open Filter
open scoped Topology

theorem uniform_primitive_limit {P : Type} {K : Set P} {F f : P → ℂ → ℂ} {g : P → ℂ}
    (hd : ∀ p ∈ K, ∀ z : ℂ, z.im < 0 → HasDerivAt (F p) (f p z) z)
    (ht : ∀ p ∈ K, Tendsto (F p) (comap Complex.im atBot) (𝓝 (g p)))
    {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ᶠ z in comap Complex.im atBot, ∀ p ∈ K,
      ‖f p z‖ ≤ C / ((-z.im) * Real.sqrt (-z.im))) :
    TendstoUniformlyOn (fun u p ↦ F p u) g (comap Complex.im atBot) K := by
  obtain ⟨s, hs, hsub⟩ := mem_comap.mp htail
  obtain ⟨r, hr⟩ := mem_atBot_sets.mp hs
  let B := max 1 (-r)
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨a, ha, he⟩ := ((eventually_ge_atTop B).and
    ((Real.tendsto_sqrt_atTop.const_div_atTop (12 * C)).eventually (gt_mem_nhds hε))).exists
  have ha' := hB.trans_le ha
  have := im_atBot_neBot
  filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-a))] with u hu
  intro p hp
  have bound (b : ℝ) (hb : B ≤ b) (v w : ℂ) (hv : v.im ≤ -b) (hw : w.im ≤ -b) :
      dist (F p v) (F p w) ≤ C / (b * Real.sqrt b) * dist v w := by
    have hb' := hB.trans_le hb
    have hder (z : ℂ) (hz : z.im ≤ -b) := hd p hp z (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_halfSpace_im_le (-b)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hder z hz).differentiableAt) ?_ hw hv
    intro z hz
    change z.im ≤ -b at hz
    rw [(hder z hz).deriv]
    have hzb : b ≤ -z.im := by linarith
    have hr' : -r ≤ b := (le_max_right _ _).trans hb
    have h₁ : ‖f p z‖ ≤ C / ((-z.im) * Real.sqrt (-z.im)) :=
      hsub (hr z.im (by linarith)) p hp
    exact h₁.trans (div_le_div_of_nonneg_left hC (by positivity)
      (mul_le_mul hzb (Real.sqrt_le_sqrt hzb) (Real.sqrt_nonneg _) (hb'.le.trans hzb)))
  refine lt_of_le_of_lt (le_of_tendsto ((ht p hp).dist (tendsto_const_nhds (x := F p u))) ?_) he
  filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-a))] with v hv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist v u / a) (by norm_num : (1 : ℝ) < 4)
  exact primitive_diameter hB hC bound n ha v u hv hu ((div_lt_iff₀ ha').mp hn).le

end FormalNeighborhoods
