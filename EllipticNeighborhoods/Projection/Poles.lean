module

public import EllipticNeighborhoods.Projection
public import EllipticNeighborhoods.Geometry.ChartPullback
import Mathlib.Analysis.Normed.Module.Connected

/-! Pole bounds and local numerators of meromorphic functions along the boundary. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti PowerSeries
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

theorem eventually_chart_range_iff (i : Patch S) {z : ℂ} (hz : z ∈ i.U) :
    ∀ᶠ q in 𝓝 (z, 0), i.e.symm q ∈ Set.range S.ι ↔ q.2 = 0 := by
  obtain ⟨V, hV, he⟩ := S.ι.isEmbedding.isInducing.isOpen_iff.mp i.image.isOpen
  have hc : ContinuousAt (i.e.symm : Plane → S.M) (z, 0) :=
    i.e.symm.continuousAt (i.axis_mem_target hz)
  have hzV : i.e.symm (z, 0) ∈ V := by
    rw [i.inverse_axis hz]
    exact (Set.ext_iff.mp he _).mpr (i.mapsTo hz)
  filter_upwards [i.e.open_target.mem_nhds (i.axis_mem_target hz),
    hc.eventually (hV.mem_nhds hzV),
    continuous_fst.continuousAt.eventually (i.U.isOpen.mem_nhds hz)] with q hq hqV hqU
  constructor
  · rintro ⟨x, hx⟩
    have hxV : x ∈ i.image := (Set.ext_iff.mp he x).mp (show S.ι x ∈ V by rw [hx]; exact hqV)
    obtain ⟨w, hw, rfl⟩ := hxV
    have e := (i.axis w hw).symm.trans ((congrArg i.e hx).trans (i.e.right_inv hq))
    exact (congrArg Prod.snd e).symm
  · intro h0
    have hq' : q = (q.1, 0) := Prod.ext rfl h0
    rw [hq', i.inverse_axis hqU]
    exact ⟨_, rfl⟩

private theorem eventuallyEq_off_chart (i : Patch S) {z : ℂ} (hz : z ∈ i.U)
    {f g : S.M → ℂ} (h : (f : Off S) = (g : Off S)) :
    ∀ᶠ q in 𝓝 (z, (0 : ℂ)), q.2 ≠ 0 → f (i.e.symm q) = g (i.e.symm q) := by
  have hc : Tendsto (i.e.symm : Plane → S.M) (𝓝 (z, 0)) (𝓝 (S.ι (d.proj z))) := by
    rw [← i.inverse_axis hz]
    exact (i.e.symm.continuousAt (i.axis_mem_target hz)).tendsto
  have ho : Tendsto (i.e.symm : Plane → S.M) (𝓝 (z, 0))
      (𝓝ˢ (Set.range S.ι)) := hc.mono_right (nhds_le_nhdsSet (Set.mem_range_self _))
  have hr : ∀ᶠ q in 𝓝 (z, (0 : ℂ)),
      i.e.symm q ∉ Set.range S.ι → f (i.e.symm q) = g (i.e.symm q) := by
    have he := Filter.Germ.coe_eq.mp h
    change ∀ᶠ y in 𝓝ˢ (Set.range S.ι) ⊓ 𝓟 (Set.range S.ι)ᶜ, f y = g y at he
    rw [Filter.eventually_inf_principal] at he
    exact ho.eventually he
  filter_upwards [hr, eventually_chart_range_iff i hz] with q hq he h0
  exact hq (h0 ∘ he.mp)

theorem analytic_eventuallyEq_of_off_axis {z : ℂ} {u v : Plane → ℂ}
    (hu : AnalyticAt ℂ u (z, 0)) (hv : AnalyticAt ℂ v (z, 0))
    (h : ∀ᶠ q in 𝓝 (z, 0), q.2 ≠ 0 → u q = v q) :
    u =ᶠ[𝓝 (z, 0)] v := by
  filter_upwards [hu.eventually_analyticAt, hv.eventually_analyticAt, h.eventually_nhds] with
    q huq hvq he
  by_cases h0 : q.2 = 0
  · have hc : Tendsto (fun w : ℂ ↦ (q.1, w)) (𝓝[≠] q.2) (𝓝 q) := by
      have hcont : Continuous (fun w : ℂ ↦ (q.1, w)) := continuous_const.prodMk continuous_id
      have hh := hcont.tendsto q.2
      exact hh.mono_left nhdsWithin_le_nhds
    have he' : (fun w : ℂ ↦ u (q.1, w)) =ᶠ[𝓝[≠] q.2] (fun w ↦ v (q.1, w)) := by
      filter_upwards [hc.eventually he, self_mem_nhdsWithin] with w hw hn
      exact hw (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, h0] using hn)
    exact tendsto_nhds_unique_of_eventuallyEq
      (huq.continuousAt.tendsto.comp hc) (hvq.continuousAt.tendsto.comp hc) he'
  · exact he.self_of_nhds h0

theorem numerator_unique {i : Patch S} {m : ℕ} {a : Am S m}
    {u v : Plane → ℂ} (hu : Numerator i a u) (hv : Numerator i a v)
    {z : ℂ} (hz : z ∈ i.U) :
    u =ᶠ[𝓝 (z, 0)] v := by
  obtain ⟨f, hf, hfu, eu⟩ := hu
  obtain ⟨g, hg, hgv, ev⟩ := hv
  apply analytic_eventuallyEq_of_off_axis (hfu _ ⟨hz, rfl⟩) (hgv _ ⟨hz, rfl⟩)
  filter_upwards [eu z hz, ev z hz, eventuallyEq_off_chart i hz (hf.trans hg.symm)] with
    q hq hq' he h0
  rw [← hq h0, ← hq' h0, he h0]

theorem poles_mono {m n : ℕ} (hmn : m ≤ n) : poles S m ≤ poles S n := by
  rintro a ⟨f, hf, hc⟩
  refine ⟨f, hf, fun i ↦ ?_⟩
  obtain ⟨u, hu, he⟩ := hc i
  refine ⟨fun q ↦ q.2 ^ (n - m) * u q, fun q hq ↦
    (analyticAt_snd.pow (n - m)).mul (hu q hq), fun z hz ↦ ?_⟩
  filter_upwards [he z hz] with q hq ht
  rw [← hq ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmn]

theorem divide_normal {i : Patch S} {u : Plane → ℂ}
    (hu : AnalyticOnNhd ℂ u (axis i.U)) (h0 : ∀ z ∈ i.U, u (z, 0) = 0) :
    ∃ v : Plane → ℂ, AnalyticOnNhd ℂ v (axis i.U) ∧
      ∀ p : Plane, p.2 ≠ 0 → p.2 * v p = u p := by
  let v : Plane → ℂ := fun p ↦
    if p.2 = 0 then deriv (fun t ↦ u (p.1, t)) 0 else u p / p.2
  refine ⟨v, ?_, fun p hp ↦ ?_⟩
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    change t = 0 at ht
    subst t
    obtain ⟨b, hb, he⟩ := (hu (z, 0) ⟨hz, rfl⟩).exists_eventuallyEq_sub_smul
      ((i.U.isOpen.eventually_mem hz).mono h0)
    have he' : ∀ᶠ p in 𝓝 (z, 0), u p = p.2 * b p := by
      simpa only [sub_zero, smul_eq_mul] using he
    refine hb.congr ?_
    filter_upwards [hb.eventually_analyticAt, he'.eventually_nhds] with p hbp hEq
    by_cases h : p.2 = 0
    · have hp : (p.1, (0 : ℂ)) = p := Prod.ext rfl h.symm
      have hh : Tendsto (fun w : ℂ ↦ (p.1, w)) (𝓝 0) (𝓝 p) := by
        rw [← hp]
        exact (continuous_const.prodMk continuous_id).continuousAt.tendsto
      have hg : (fun t ↦ u (p.1, t)) =ᶠ[𝓝 0] (fun t ↦ t * b (p.1, t)) :=
        hh.eventually hEq
      have hb₀ : AnalyticAt ℂ (fun t ↦ b (p.1, t)) 0 :=
        (hp.symm ▸ hbp : AnalyticAt ℂ b (p.1, 0)).curry_right
      have hd : deriv (fun t ↦ t * b (p.1, t)) 0 = b (p.1, 0) := by
        simpa using ((hasDerivAt_id (0 : ℂ)).fun_mul hb₀.differentiableAt.hasDerivAt).deriv
      simp only [v, ite_eq_left h, hg.deriv_eq, hd]
      exact congrArg b hp.symm
    · rw [show v p = u p / p.2 by simp [v, h], hEq.self_of_nhds, mul_div_cancel_left₀ _ h]
  · rw [show v p = u p / p.2 by simp [v, hp], mul_div_cancel₀ _ hp]

theorem Clears.of_zero_boundary {i : Patch S} {m : ℕ} {f : S.M → ℂ} {u : Plane → ℂ}
    (hu : Clears i (m + 1) f u) (h0 : ∀ z ∈ i.U, u (z, 0) = 0) :
    ∃ v : Plane → ℂ, Clears i m f v := by
  obtain ⟨v, hv, he⟩ := divide_normal hu.1 h0
  refine ⟨v, hv, fun z hz ↦ ?_⟩
  filter_upwards [hu.2 z hz] with p hp hp0
  have h := (hp hp0).trans (he p hp0).symm
  rw [pow_succ', mul_assoc] at h
  exact mul_left_cancel₀ hp0 h

/-- The kernel of the top boundary numerator is the space with a smaller pole
bound. The numerator may be computed from any representatives of the germ. -/
theorem leading_kernel {m : ℕ} (a : Am S (m + 1)) :
    a.val ∈ poles S m ↔
      ∀ (i : Patch S) u, Numerator i a u → ∀ z ∈ i.U, u (z, 0) = 0 := by
  constructor
  · rintro ⟨f, hf, he⟩ i u hu z hz
    obtain ⟨v, hv, hv'⟩ := he i
    have hnum : Numerator i a (fun p ↦ p.2 * v p) := by
      refine ⟨f, hf, fun p hp ↦ analyticAt_snd.mul (hv p hp), fun w hw ↦ ?_⟩
      filter_upwards [hv' w hw] with q hq h0
      rw [pow_succ', mul_assoc, hq h0]
    have heq := (numerator_unique hu hnum hz).eq_of_nhds
    simpa using heq
  · intro h
    obtain ⟨f, hf, hf'⟩ := a.property
    refine ⟨f, hf, fun i ↦ ?_⟩
    obtain ⟨u, hu⟩ := hf' i
    exact hu.of_zero_boundary (h i u ⟨f, hf, hu⟩)

private theorem eventuallyEq_zero_of_all_jet_coeff {i : Patch S} {u : Plane → ℂ}
    (hu : AnalyticOnNhd ℂ u (axis i.U)) {z : ℂ} (hz : z ∈ i.U)
    (h : ∀ j w, w ∈ i.U → coeff j (Series.jet u) w = 0) : u =ᶠ[𝓝 (z, 0)] 0 := by
  have ho : ∀ᶠ q in 𝓝 (z, (0 : ℂ)), AnalyticAt ℂ u q ∧ q.1 ∈ i.U :=
    (hu _ ⟨hz, rfl⟩).eventually_analyticAt.and <|
      continuous_fst.continuousAt.eventually (i.U.isOpen.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp ho
  filter_upwards [Metric.ball_mem_nhds (z, (0 : ℂ)) hr] with q hq
  have hq' := hq
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq'
  have hzw (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) r) : (q.1, t) ∈ Metric.ball (z, (0 : ℂ)) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hq'.1, ht⟩
  have ha : AnalyticOnNhd ℂ (fun t ↦ u (q.1, t)) (Metric.ball (0 : ℂ) r) :=
    fun t ht ↦ (hball _ (hzw t ht)).1.curry_right
  have h0 := Metric.mem_ball_self hr (x := (0 : ℂ))
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), u (q.1, t) = 0 := by
    rw [← analyticOrderAt_eq_top, ← top_le_iff]
    apply ENat.forall_natCast_le_iff_le.mp
    intro n _
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha _ h0)).mpr
    intro j _
    have hj := h j q.1 (hball _ hq).2
    rw [Series.jet, coeff_mk, div_eq_zero_iff] at hj
    exact hj.resolve_right (by positivity)
  have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_ball h0 hnear
  exact hzero hq'.2

/-- A germ with zero numerator jets in every patch is zero on a punctured
neighborhood of the boundary. -/
theorem eq_zero_of_all_numerator_coeff {m : ℕ} (a : Am S m)
    (h : ∀ (i : Patch S) u, Numerator i a u →
      ∀ j z, z ∈ i.U → coeff j (Series.jet u) z = 0) : a = 0 := by
  obtain ⟨f, hf, hf'⟩ := a.property
  apply Subtype.ext
  change a.val = (0 : Off S)
  rw [← hf, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
  change ∀ᶠ y in 𝓝ˢ (Set.range S.ι) ⊓ 𝓟 (Set.range S.ι)ᶜ, f y = 0
  rw [eventually_inf_principal]
  apply le_principal_iff.mp
  apply nhdsSet_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := (show Function.Surjective d.proj from Quotient.mk_surjective) x
  obtain ⟨i, hz⟩ := patch_cover S z
  obtain ⟨u, hu⟩ := hf' i
  have hc : Tendsto (i.e : S.M → Plane) (𝓝 (S.ι (d.proj z))) (𝓝 (z, (0 : ℂ))) := by
    rw [← i.axis z hz]
    exact (i.e.continuousAt (i.src z hz)).tendsto
  rw [le_principal_iff]
  filter_upwards [hc.eventually (eventuallyEq_zero_of_all_jet_coeff hu.1 hz (h i u ⟨f, hf, hu⟩)),
      hc.eventually (hu.2 z hz), hc.eventually (eventually_chart_range_iff i hz),
      i.e.open_source.mem_nhds (i.src z hz)] with y hzero he haxis hy
  intro hy'
  have ht : (i.e y).2 ≠ 0 := fun h0 ↦ hy' (by simpa only [i.e.left_inv hy] using haxis.mpr h0)
  have hmul := he ht
  rw [i.e.left_inv hy, show u (i.e y) = 0 from hzero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ ht)

end EllipticNeighborhoods
