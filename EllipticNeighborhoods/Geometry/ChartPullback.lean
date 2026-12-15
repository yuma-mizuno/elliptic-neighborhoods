module

public import EllipticNeighborhoods.Geometry.ChartSeries
public import EllipticNeighborhoods.Formal.Composition
public import EllipticNeighborhoods.Geometry.Sections
public import EllipticNeighborhoods.Walls.Standard
public import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
public import TauCeti.Analysis.Analytic.IteratedDeriv

/-! Change of local analytic coordinates on completed boundary sections. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti TauCeti.holomorphicStructureSheaf PowerSeries
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

theorem change_analytic_near (i j : Patch S) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    ∀ᶠ q in 𝓝 (z, 0), ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω (change i j) q :=
  (change_analytic i j l z hi hj).eventually_analyticAt.mono fun _ hq ↦
    contMDiffAt_iff_contDiffAt.mpr hq.contDiffAt

theorem change_inverse_near (i j : Patch S) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    ∀ᶠ q in 𝓝 (z, 0), j.e.symm (change i j q) = i.e.symm q := by
  have hc : ContinuousAt (i.e.symm : Plane → S.M) (z, 0) :=
    i.e.symm.continuousAt (i.axis_mem_target hi)
  have hs : i.e.symm (z, 0) ∈ j.e.source := by
    rw [i.inverse_axis hi, ← d.proj_shift l z]
    exact j.src _ hj
  filter_upwards [hc.eventually (j.e.open_source.mem_nhds hs)] with q hq
  exact j.e.left_inv hq

/-- Pullback along the coordinate transition between two lifts of a boundary point. -/
def chartTransitionStalk (i j : Patch S) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    ModelStalk Plane (d.shift l z, 0) →+* ModelStalk Plane (z, 0) :=
  (stalkPullback (change_analytic_near i j l hi hj)).comp
    (RingEquiv.cast (R := fun q ↦ ↥(ModelStalk Plane q))
      (change_axis i j l z hi hj).symm).toRingHom

theorem toFilterGerm_chartTransitionStalk (i j : Patch S) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U)
    (a : ModelStalk Plane (d.shift l z, 0)) {f : Plane → ℂ}
    (hf : toFilterGerm 𝓘(ℂ, Plane) Plane (d.shift l z, 0) (𝓝 (d.shift l z, 0)) le_rfl a = ↑f) :
    toFilterGerm 𝓘(ℂ, Plane) Plane (z, 0) (𝓝 (z, 0)) le_rfl
      (chartTransitionStalk i j l hi hj a) = ↑(f ∘ change i j) := by
  unfold chartTransitionStalk
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, toFilterGerm_stalkPullback,
    toFilterGerm_ringEquivCast (change_axis i j l z hi hj).symm hf, Filter.Germ.coe_compTendsto]

theorem chart_transition_stalk (i j : Patch S) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) (a : Stalk S (d.proj z)) :
    chartTransitionStalk i j l hi hj
      (j.stalkEquiv hj (RingEquiv.cast (R := Stalk S) (d.proj_shift l z).symm a)) =
      i.stalkEquiv hi a := by
  obtain ⟨f, -, hf⟩ := exists_toFilterGerm_eq (S.ι (d.proj z)) a
  apply toFilterGerm_nhds_injective (z, (0 : ℂ))
  have hs : underlying S (d.proj (d.shift l z))
      (RingEquiv.cast (R := Stalk S) (d.proj_shift l z).symm a) = ↑f := by
    exact toFilterGerm_ringEquivCast (congrArg (fun x ↦ S.ι x) (d.proj_shift l z).symm) (hf _ le_rfl)
  rw [toFilterGerm_chartTransitionStalk _ _ _ _ _ _
      (j.toFilterGerm_stalkEquiv hj _ hs), i.toFilterGerm_stalkEquiv hi a (hf _ le_rfl)]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [change_inverse_near i j l hi hj] with q hq
  exact congrArg f hq

theorem coeff_jet_of_normal_polynomial {f : Plane → ℂ} {z : ℂ} {j m : ℕ} (hj : j < m)
    {a : ℕ → ℂ → ℂ} {b : Plane → ℂ} (hb : AnalyticAt ℂ b (z, 0))
    (h : ∀ᶠ q in 𝓝 (z, 0), f q = ∑ n ∈ Finset.range m, a n q.1 * q.2 ^ n + q.2 ^ m * b q) :
    coeff j (Series.jet f) z = a j z := by
  have hc : Tendsto (fun v : ℂ ↦ (z, v)) (𝓝 0) (𝓝 (z, 0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hq : (fun v ↦ f (z, v)) =ᶠ[𝓝 0]
      (fun v ↦ ∑ n ∈ Finset.range m, a n z * v ^ n + v ^ m * b (z, v)) := hc.eventually h
  have hpoly n : AnalyticAt ℂ (fun v : ℂ ↦ a n z * v ^ n) 0 :=
    analyticAt_const.mul (analyticAt_id.pow n)
  have hsum : AnalyticAt ℂ (fun v : ℂ ↦ ∑ n ∈ Finset.range m, a n z * v ^ n) 0 :=
    Finset.analyticAt_fun_sum _ fun n _ ↦ hpoly n
  have hrem : AnalyticAt ℂ (fun v : ℂ ↦ v ^ m * b (z, v)) 0 :=
    (analyticAt_id.pow m).mul hb.curry_right
  have hrem' : iteratedDeriv j (fun v : ℂ ↦ v ^ m * b (z, v)) 0 = 0 := by
    simpa only [sub_zero, smul_eq_mul] using
      hb.curry_right.contDiffAt.iteratedDeriv_pow_sub_smul_eq_zero (k := j) (n := m) hj
  rw [Series.jet, coeff_mk, hq.iteratedDeriv_eq j,
    iteratedDeriv_fun_add hsum.contDiffAt hrem.contDiffAt, hrem', add_zero,
    iteratedDeriv_fun_sum (fun n _ ↦ (hpoly n).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero, Nat.cast_ite,
    Nat.cast_zero, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hj)]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem chartStalkJetEquiv_coeff_jet (i : Patch S) {z : ℂ} (hz : z ∈ i.U)
    (s : Stalk S (d.proj z)) {f : S.M → ℂ} (hs : underlying S (d.proj z) s = ↑f)
    {g : Plane → ℂ} (hg : AnalyticAt ℂ g (z, 0))
    (he : (fun q ↦ f (i.e.symm q)) =ᶠ[𝓝 (z, 0)] g)
    {j m : ℕ} (hj : j < m) :
    eval 𝓘(ℂ) ℂ z (truncatedCoeff hj (chartStalkJetEquiv i hz m (Ideal.Quotient.mk _ s))) =
      coeff j (Series.jet g) z := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_normal_polynomial hg m
  rw [chartStalkJetEquiv_of_polynomial i hz s hs ha hb (he.trans h),
    truncatedCoeff_model_polynomial, eval_modelGerm]
  exact (coeff_jet_of_normal_polynomial hj hb h).symm

theorem Patch.cutCoeff_eq_jet (i : Patch S) {W : Opens d.E} (hiW : i.image ≤ W)
    (F : Formal S W) {z : ℂ} (hz : z ∈ i.U) {j m : ℕ} (hj : j < m)
    (a : Stalk S (d.proj z)) {f : S.M → ℂ} (ha : underlying S (d.proj z) a = ↑f)
    (hcut : cut S (d.proj z) m (F.val ⟨d.proj z, hiW (i.mapsTo hz)⟩) =
      Ideal.Quotient.mk _ a) :
    i.cutCoeff (restrict hiW F) hj z hz = coeff j (Series.jet (f ∘ i.e.symm)) z := by
  have hg : AnalyticAt ℂ (f ∘ i.e.symm) (z, 0) := by
    have hh : ∃ a : ModelStalk Plane (z, 0),
        toFilterGerm 𝓘(ℂ, Plane) Plane (z, 0) (𝓝 (z, 0)) le_rfl a = ↑(f ∘ i.e.symm) :=
      ⟨_, i.toFilterGerm_stalkEquiv hz a ha⟩
    exact (contMDiffAt_iff_contDiffAt.mp
      ((exists_toFilterGerm_nhds_eq_iff.mp hh).self_of_nhds)).analyticAt
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  rw [cut_restrict hiW F ⟨d.proj z, i.mapsTo hz⟩ m, hcut]
  exact chartStalkJetEquiv_coeff_jet i hz a ha hg (EventuallyEq.rfl) hj

/-- Ambient representatives of analytic chart coefficients, used for substitution. -/
def Patch.readChart (i : Patch S) (F : Formal S i.image) : Series :=
  PowerSeries.mk fun j ↦ extendCoeff (coeff j (i.readChartSeries F).val)

theorem Patch.coeff_readChart_at_cut (i : Patch S) (F : Formal S i.image)
    {j m : ℕ} (hj : j < m) {z : ℂ} (hz : z ∈ i.U) :
    coeff j (i.readChart F) z = i.cutCoeff F hj z hz := by
  rw [Patch.readChart, coeff_mk, extendCoeff_on _ hz]
  exact i.coeff_readChartSeries_at_cut F hj ⟨z, hz⟩

/-- Local surface representatives give the same coefficient jets as pulling the
target-chart representative back across the analytic coordinate transition. -/
theorem chart_transition_jet (i j : Patch S) {W : Opens d.E} (hiW : i.image ≤ W)
    (hjW : j.image ≤ W) (F : Formal S W) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) (m : ℕ) :
    ∃ g : Plane → ℂ, AnalyticAt ℂ g (d.shift l z, 0) ∧
      ∀ k < m,
        coeff k (i.readChart (restrict hiW F)) z = coeff k (Series.jet (g ∘ change i j)) z ∧
        coeff k (j.readChart (restrict hjW F)) =ᶠ[𝓝 (d.shift l z)] coeff k (Series.jet g) := by
  have hzW := hiW (i.mapsTo hi)
  obtain ⟨U, hU, incl, f, hf⟩ := F.property m ⟨d.proj z, hzW⟩
  obtain ⟨a, ha, he⟩ := hf ⟨d.proj z, hU⟩
  have cutI : cut S (d.proj z) m (F.val ⟨d.proj z, hzW⟩) =
      Ideal.Quotient.mk _ a := he
  have liftJ : d.proj (d.shift l z) ∈ U := by rwa [d.proj_shift]
  obtain ⟨b, hb, hjcut⟩ := hf ⟨d.proj (d.shift l z), liftJ⟩
  let g : Plane → ℂ := f ∘ j.e.symm
  have hg : AnalyticAt ℂ g (d.shift l z, 0) := by
    have hh := j.toFilterGerm_stalkEquiv hj b hb
    exact (contMDiffAt_iff_contDiffAt.mp
      ((exists_toFilterGerm_nhds_eq_iff.mp ⟨_, hh⟩).self_of_nhds)).analyticAt
  refine ⟨g, hg, fun k hk ↦ ⟨?_, ?_⟩⟩
  · rw [i.coeff_readChart_at_cut _ hk hi, i.cutCoeff_eq_jet hiW F hi hk a ha cutI,
      Series.jet, Series.jet, coeff_mk, coeff_mk]
    have h : (f ∘ i.e.symm : Plane → ℂ) =ᶠ[𝓝 (z, 0)] g ∘ change i j :=
      (change_inverse_near i j l hi hj).mono fun q hq ↦ (congrArg f hq).symm
    have hc : Tendsto (fun v : ℂ ↦ (z, v)) (𝓝 0) (𝓝 (z, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have h' : (fun v ↦ (f ∘ i.e.symm) (z, v)) =ᶠ[𝓝 0]
        (fun v ↦ (g ∘ change i j) (z, v)) := hc.eventually h
    rw [h'.iteratedDeriv_eq k]
  · filter_upwards [j.U.isOpen.mem_nhds hj,
      d.proj_localDiffeomorph.contMDiff.continuous.continuousAt.eventually (U.isOpen.mem_nhds liftJ)]
      with w hw hwU
    obtain ⟨s, hs, hcut⟩ := hf ⟨d.proj w, hwU⟩
    rw [j.coeff_readChart_at_cut _ hk hw]
    exact j.cutCoeff_eq_jet hjW F hw hk s hs hcut

private def curveSeries (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

private theorem curveSeries_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    curveSeries (f + g) = curveSeries f + curveSeries g := by
  ext n
  simp only [curveSeries, coeff_mk, map_add, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem curveSeries_zero : curveSeries 0 = 0 := by
  ext n
  simp [curveSeries]

private theorem curveSeries_const (c : ℂ) : curveSeries (fun _ ↦ c) = C c := by
  ext n
  cases n
  · simp [curveSeries]
  · simp [curveSeries, iteratedDeriv_succ']

private theorem curveSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    curveSeries (f * g) = curveSeries f * curveSeries g := by
  ext n
  simp only [curveSeries, coeff_mk, coeff_mul]
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : (n.choose j : ℂ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  rw [← he]
  have hchoose : (n.choose j : ℂ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hj'
  field_simp

private theorem curveSeries_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    curveSeries (f ^ n) = curveSeries f ^ n := by
  induction n with
  | zero =>
      change curveSeries (fun _ ↦ 1) = 1
      rw [curveSeries_const, map_one]
  | succ n ih =>
      rw [pow_succ, pow_succ, curveSeries_mul (hf.pow n) hf, ih]

private theorem curveSeries_sum {α : Type*} (s : Finset α) (f : α → ℂ → ℂ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    curveSeries (∑ a ∈ s, f a) = ∑ a ∈ s, curveSeries (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curveSeries_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      rw [curveSeries_add (hf a (Finset.mem_insert_self _ _)) (Finset.analyticAt_sum _ h), ih h]

private theorem coeff_curveSeries (f : ℂ → ℂ) (n : ℕ) :
    coeff n (curveSeries f) = iteratedDeriv n f 0 / n.factorial :=
  coeff_mk n _

private theorem curveSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    curveSeries f = curveSeries g := by
  ext n
  rw [coeff_curveSeries, coeff_curveSeries, h.iteratedDeriv_eq]

private theorem curveSeries_order_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (n : ℕ) : EqBelow n (curveSeries (f ^ n)) 0 := by
  rw [curveSeries_pow hf]
  have h : EqBelow 1 (curveSeries f) 0 := (eqBelow_one_iff _ _).mpr (by
    simp [curveSeries, h0])
  induction n with
  | zero => exact eqBelow_zero _ _
  | succ n ih =>
      rw [pow_succ]
      exact order_mul ih h

private theorem scalar_curve_expansion {a u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (ha : AnalyticAt ℂ a (u 0)) (m : ℕ) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ t in 𝓝 0,
      a (u t) = ∑ k ∈ Finset.range m, (iteratedDeriv k a (u 0) / k.factorial) * (u t - u 0) ^ k +
        (u t - u 0) ^ m * r t := by
  have ha' : AnalyticAt ℂ (fun w : ℂ ↦ a (u 0 + w)) 0 := by
    exact ha.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _)
  obtain ⟨r, hr, h⟩ := ha'.exists_eventuallyEq_sum_add_pow_mul m
  have hd : AnalyticAt ℂ (fun t ↦ u t - u 0) 0 := hu.fun_sub analyticAt_const
  have htd : Tendsto (fun t ↦ u t - u 0) (𝓝 0) (𝓝 0) := by
    simpa only [sub_self] using hd.continuousAt.tendsto
  refine ⟨fun t ↦ r (u t - u 0), hr.comp_of_eq hd (sub_self _), ?_⟩
  filter_upwards [htd.eventually h] with t ht
  simp only [add_sub_cancel, iteratedDeriv_comp_const_add, add_zero, smul_eq_mul] at ht
  rw [ht]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem coeff_curve_term {a u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) (ha : AnalyticAt ℂ a (u 0))
    {n j : ℕ} (hj : j ≤ n) :
    coeff n (curveSeries (fun t ↦ a (u t) * v t ^ j)) =
      ∑ k ∈ Finset.range (n + 1 - j), iteratedDeriv k a (u 0) / k.factorial *
        coeff n ((curveSeries u - C (u 0)) ^ k * curveSeries v ^ j) := by
  let Δ : ℂ → ℂ := fun t ↦ u t - u 0
  let m := n + 1 - j
  let f : ℕ → ℂ → ℂ := fun k t ↦ (iteratedDeriv k a (u 0) / k.factorial) * Δ t ^ k
  have hΔ : AnalyticAt ℂ Δ 0 := hu.fun_sub analyticAt_const
  have hf (k : ℕ) : AnalyticAt ℂ (f k) 0 := analyticAt_const.mul (hΔ.pow k)
  have hs : AnalyticAt ℂ (∑ k ∈ Finset.range m, f k) 0 :=
    Finset.analyticAt_sum _ fun k _ ↦ hf k
  obtain ⟨r, hr, he⟩ := scalar_curve_expansion hu ha m
  have hh : (fun t ↦ a (u t) * v t ^ j) =ᶠ[𝓝 0]
      ((∑ k ∈ Finset.range m, f k) + Δ ^ m * r) * v ^ j := by
    filter_upwards [he] with t ht
    simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Finset.sum_apply]
    exact congrArg (fun w ↦ w * v t ^ j) ht
  have hrem : EqBelow (n + 1) (curveSeries (Δ ^ m * r) * curveSeries (v ^ j)) 0 := by
    have hΔpow := curveSeries_order_pow hΔ (sub_self _) m
    have hΔr : EqBelow m (curveSeries (Δ ^ m * r)) 0 := by
      rw [curveSeries_mul (hΔ.pow m) hr]
      simpa only [zero_mul] using hΔpow.mul (EqBelow.refl (curveSeries r))
    have hvpow := curveSeries_order_pow hv hv0 j
    have hn : m + j = n + 1 := by dsimp [m]; omega
    rw [← hn]
    exact order_mul hΔr hvpow
  rw [curveSeries_congr hh, curveSeries_mul (hs.add ((hΔ.pow m).mul hr)) (hv.pow j),
    curveSeries_add hs ((hΔ.pow m).mul hr), add_mul, map_add, hrem n (Nat.lt_succ_self _),
    map_zero, add_zero, curveSeries_sum _ _ (fun k _ ↦ hf k), Finset.sum_mul, map_sum,
    curveSeries_pow hv]
  have hΔs : curveSeries Δ = curveSeries u - C (u 0) := by
    have h' : (Δ + fun _ ↦ u 0) = u := by funext t; simp [Δ]
    have h : curveSeries u = curveSeries Δ + C (u 0) :=
      calc
        curveSeries u = curveSeries (Δ + fun _ ↦ u 0) := congrArg curveSeries h'.symm
        _ = curveSeries Δ + curveSeries (fun _ ↦ u 0) := curveSeries_add hΔ analyticAt_const
        _ = _ := congrArg (curveSeries Δ + ·) (curveSeries_const (u 0))
    exact eq_sub_of_add_eq h.symm
  refine Finset.sum_congr (show Finset.range m = Finset.range (n + 1 - j) from rfl) ?_
  intro k _
  let c : ℂ := iteratedDeriv k a (u 0) / k.factorial
  have hfk : curveSeries (f k) = C c * (curveSeries u - C (u 0)) ^ k := by
    calc
      curveSeries (f k) = curveSeries ((fun _ : ℂ ↦ c) * Δ ^ k) := rfl
      _ = curveSeries (fun _ : ℂ ↦ c) * curveSeries (Δ ^ k) :=
        curveSeries_mul analyticAt_const (hΔ.pow k)
      _ = _ := by rw [curveSeries_const c, curveSeries_pow hΔ k, hΔs]
  rw [hfk, mul_assoc, coeff_C_mul]

private def atBase (z : ℂ) : Series →+* ℂ⟦X⟧ :=
  PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z)

private theorem coeff_atBase (z : ℂ) (F : Series) (m : ℕ) :
    coeff m (atBase z F) = coeff m F z := by
  rw [atBase, PowerSeries.coeff_map]
  rfl

private theorem atBase_jet (z : ℂ) (f : Plane → ℂ) :
    atBase z (Series.jet f) = curveSeries (fun t ↦ f (z, t)) := by
  ext n
  rw [coeff_atBase, Series.jet, coeff_mk, coeff_curveSeries]

/-- In the normal direction, the jet of the composite of two analytic maps equals
Taylor substitution using the jets of the coordinate functions. -/
theorem jet_comp_alongTransition {g : Plane → ℂ} {H : Plane → Plane} {z x : ℂ}
    (hg : AnalyticAt ℂ g (x, 0)) (hH : AnalyticAt ℂ H (z, 0)) (h0 : H (z, 0) = (x, 0)) :
    Series.sameAt z (Series.jet (g ∘ H)) (alongTransition H (Series.jet g)) := by
  intro n
  let u := fun t : ℂ ↦ (H (z, t)).1
  let v := fun t : ℂ ↦ (H (z, t)).2
  have hu : AnalyticAt ℂ u 0 := (analyticAt_fst.comp hH).curry_right
  have hv : AnalyticAt ℂ v 0 := (analyticAt_snd.comp hH).curry_right
  have hu0 : u 0 = x := congrArg Prod.fst h0
  have hv0 : v 0 = 0 := congrArg Prod.snd h0
  obtain ⟨a, b, ha, hb, he⟩ := exists_normal_polynomial hg (n + 1)
  have hb' : AnalyticAt ℂ (fun t ↦ b (u t, v t)) 0 :=
    hb.comp_of_eq (hu.prod hv) (Prod.ext hu0 hv0)
  have ht : Tendsto (fun t ↦ H (z, t)) (𝓝 0) (𝓝 (x, 0)) := by
    rw [← h0]
    exact hH.curry_right.continuousAt.tendsto
  let p : ℕ → ℂ → ℂ := fun j t ↦ a j (u t) * v t ^ j
  let r : ℂ → ℂ := fun t ↦ b (u t, v t)
  have hp (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : AnalyticAt ℂ (p j) 0 :=
    ((ha j (Finset.mem_range.mp hj)).comp_of_eq hu hu0).mul (hv.pow j)
  have hsum : (fun t ↦ g (H (z, t))) =ᶠ[𝓝 0]
      (∑ j ∈ Finset.range (n + 1), p j) + v ^ (n + 1) * r := by
    filter_upwards [ht.eventually he] with t he'
    simpa only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply] using he'
  have hr : EqBelow (n + 1) (curveSeries (v ^ (n + 1) * r)) 0 := by
    rw [curveSeries_mul (hv.pow _) hb']
    simpa only [zero_mul] using
      (curveSeries_order_pow hv hv0 (n + 1)).mul (EqBelow.refl (curveSeries r))
  have haEq (j : ℕ) (hj : j < n + 1) : coeff j (Series.jet g) =ᶠ[𝓝 x] a j := by
    have hc : Tendsto (fun w : ℂ ↦ (w, (0 : ℂ))) (𝓝 x) (𝓝 (x, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [hc.eventually hb.eventually_analyticAt, hc.eventually he.eventually_nhds]
      with w hb' he'
    exact coeff_jet_of_normal_polynomial hj hb' he'
  let Z := Series.jet (fun q ↦ (H q).1)
  let V := Series.jet (fun q ↦ (H q).2)
  have hZ : coeff 0 Z z = x := by simpa [Z, Series.jet, iteratedDeriv_zero] using hu0
  rw [← coeff_atBase, atBase_jet]
  change coeff n (curveSeries (fun t ↦ g (H (z, t)))) = _
  rw [curveSeries_congr hsum,
    curveSeries_add (Finset.analyticAt_sum _ hp) ((hv.pow _).mul hb'),
    map_add, hr n (Nat.lt_succ_self _), map_zero, add_zero, curveSeries_sum _ _ hp, map_sum]
  change _ = coeff n (Series.pull Z V (Series.jet g)) z
  simp only [Series.pull, coeff_mk, hZ]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.mp hj
  rw [coeff_curve_term hu hv hv0 (hu0 ▸ ha j hj') (Nat.lt_succ_iff.mp hj')]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoef := (haEq j hj').iteratedDeriv_eq k
  rw [hu0, ← hcoef]
  congr 1
  have hC : atBase z (C (coeff 0 Z)) = C x := by
    change PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) (C (coeff 0 Z)) = _
    rw [map_C]
    exact congrArg C hZ
  conv_rhs => rw [← coeff_atBase, map_mul, map_pow, map_pow, map_sub, hC]
  rw [atBase_jet, atBase_jet]

/-- Two patch expansions of the same completed section transform by analytic Taylor
substitution across their coordinate transition. -/
theorem chart_transition (i j : Patch S) {W : Opens d.E} (hiW : i.image ≤ W)
    (hjW : j.image ≤ W) (F : Formal S W) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    Series.sameAt z (i.readChart (restrict hiW F))
      (alongTransition (change i j) (j.readChart (restrict hjW F))) := by
  intro m
  obtain ⟨g, hg, h⟩ := chart_transition_jet i j hiW hjW F l hi hj (m + 1)
  rw [(h m (Nat.lt_succ_self _)).1,
    jet_comp_alongTransition hg (change_analytic i j l z hi hj) (change_axis i j l z hi hj) m]
  apply Series.coeff_pull_congr
  intro k hk
  have h0 : coeff 0 (Series.jet (fun q ↦ (change i j q).1)) z = d.shift l z := by
    simp only [Series.jet, coeff_mk, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact congrArg Prod.fst (change_axis i j l z hi hj)
  rw [h0]
  exact (h k (Nat.lt_succ_iff.mpr hk)).2.symm

theorem Patch.readChart_rep {i : Patch S} {f : Plane → ℂ} {F : Formal S i.image}
    (hf : AnalyticOnNhd ℂ f (EllipticNeighborhoods.axis i.U)) (hF : Represents i i.mapsTo f F) :
    Series.sameOn i.U (i.readChart F) (Series.jet f) := by
  intro z hz m
  rw [i.coeff_readChart_at_cut F (Nat.lt_succ_self m) hz]
  obtain ⟨a, ha, he⟩ := hF z hz
  have hcut : cut S (d.proj z) (m + 1) (F.val ⟨d.proj z, i.mapsTo hz⟩) =
      Ideal.Quotient.mk _ a := by
    rw [he, cut, AdicCompletion.evalₐ_of]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  rw [hcut]
  apply chartStalkJetEquiv_coeff_jet i hz a ha (hf _ ⟨hz, rfl⟩) ?_ (Nat.lt_succ_self m)
  filter_upwards [i.e.open_target.mem_nhds (i.axis_mem_target hz)] with q hq
  exact congrArg f (i.e.right_inv hq)

theorem Series.jet_fst : Series.jet Prod.fst = Series.base := by
  ext m z
  simp only [Series.jet, coeff_mk, Series.base, coeff_C]
  cases m <;> simp [iteratedDeriv_succ']

theorem Series.jet_snd : Series.jet Prod.snd = X := by
  ext m z
  simp only [Series.jet, coeff_mk, coeff_X]
  rw [iteratedDeriv_fun_id_zero]
  split <;> simp_all

theorem Patch.readChart_base {i : Patch S} {F : Formal S i.image}
    (hF : Represents i i.mapsTo Prod.fst F) :
    Series.sameOn i.U (i.readChart F) Series.base := by
  rw [← Series.jet_fst]
  exact i.readChart_rep (fun _ _ ↦ analyticAt_fst) hF

theorem Patch.readChart_normal {i : Patch S} {F : Formal S i.image}
    (hF : Represents i i.mapsTo Prod.snd F) :
    Series.sameOn i.U (i.readChart F) X := by
  rw [← Series.jet_snd]
  exact i.readChart_rep (fun _ _ ↦ analyticAt_snd) hF

theorem coeff_zero_phi_represent {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
    (hp : IsHarmonic g Ω p) {i : g.Chart} {f : Plane → ℂ} {F : Formal g.S i.image}
    (hF : Represents i i.mapsTo f F) {z : ℂ} (hz : z ∈ i.U) :
    coeff 0 (readLocal (p.φ i.image F)) z = f (z, 0) := by
  obtain ⟨a, ha, he⟩ := hF z hz
  rw [coeff_readLocal_of_mem _ (i.mapsTo hz)]
  rw [(hp.iso i.image).boundary F ⟨z, i.mapsTo hz⟩ a (by
    rw [he, cut, AdicCompletion.evalₐ_of])]
  rw [eval_eq_of_toFilterGerm_eq ha, Function.comp_apply, i.axis z hz]

private theorem extendCoeff_add {U : Opens ℂ} (f g : U → ℂ) :
    extendCoeff (f + g) = extendCoeff f + extendCoeff g := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [extendCoeff, hz]

private theorem extendCoeff_mul {U : Opens ℂ} (f g : U → ℂ) :
    extendCoeff (f * g) = extendCoeff f * extendCoeff g := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [extendCoeff, hz]

private theorem extendCoeff_sum {ι : Type*} {U : Opens ℂ} (s : Finset ι) (f : ι → U → ℂ) :
    extendCoeff (∑ j ∈ s, f j) = ∑ j ∈ s, extendCoeff (f j) := by
  classical
  funext z
  by_cases hz : z ∈ U <;> simp [extendCoeff, hz, Finset.sum_apply]

theorem Patch.readChart_add (i : Patch S) (F G : Formal S i.image) :
    i.readChart (F + G) = i.readChart F + i.readChart G := by
  ext m z
  simp only [Patch.readChart, coeff_mk, map_add, i.readChartSeries_add, extendCoeff_add]

theorem Patch.readChart_mul (i : Patch S) (F G : Formal S i.image) :
    i.readChart (F * G) = i.readChart F * i.readChart G := by
  ext m z
  simp only [Patch.readChart, coeff_mk, i.readChartSeries_mul, coeff_mul, extendCoeff_sum,
    extendCoeff_mul]

theorem Patch.analyticAt_readChart (i : Patch S) (F : Formal S i.image)
    {z : ℂ} (hz : z ∈ i.U) (m : ℕ) :
    AnalyticAt ℂ (coeff m (i.readChart F)) z := by
  simpa only [Patch.readChart, coeff_mk] using (i.readChartSeries F).property m ⟨z, hz⟩

theorem Patch.readChart_algebraMap (i : Patch S) (c : ℂ) :
    Series.sameOn i.U (i.readChart (algebraMap ℂ (Formal S i.image) c)) (C (fun _ ↦ c)) := by
  intro z hz m
  rw [Patch.readChart, coeff_mk, extendCoeff_on _ hz, i.readChartSeries_algebraMap]
  simp only [PowerSeries.algebraMap_apply, coeff_C]
  split <;> rfl

private theorem extendCoeff_analyticAt {U : Opens ℂ} {a : ℂ → ℂ} {z : ℂ} (hz : z ∈ U)
    (ha : AnalyticAt ℂ a z) : AnalyticAt ℂ (extendCoeff (fun w : U ↦ a w)) z :=
  ha.congr <| (U.isOpen.eventually_mem hz).mono fun _ hw ↦
    (extendCoeff_on (fun w : U ↦ a w) hw).symm

private def Patch.constSeriesSection (i : Patch S) (a : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a i.U) : Formal S i.image :=
  (completedChartEquiv i).symm ⟨C (fun w ↦ a w), fun j z ↦ by
    rw [coeff_C]
    split
    · exact extendCoeff_analyticAt z.property (ha z z.property)
    · exact extendCoeff_analyticAt z.property analyticAt_const⟩

private theorem Patch.readChartSeries_constSeriesSection (i : Patch S) (a : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a i.U) :
    (i.readChartSeries (i.constSeriesSection a ha)).val = C (fun w : i.U ↦ a w) :=
  congrArg Subtype.val ((completedChartEquiv i).apply_symm_apply _)

private theorem Patch.readChartAlgHom_injective (i : Patch S) :
    Function.Injective i.readChartAlgHom := by
  intro F G h
  exact i.readChartSeries_injective (Subtype.ext h)

private theorem Patch.readChartAlgHom_base {i : Patch S} {F : Formal S i.image}
    (hF : Represents i i.mapsTo Prod.fst F) :
    i.readChartAlgHom F = C (fun w : i.U ↦ (w : ℂ)) := by
  ext j w
  change coeff j (i.readChartSeries F).val w = _
  have h := i.readChart_base hF w w.property j
  rw [Patch.readChart, coeff_mk, extendCoeff_on _ w.property] at h
  rw [h, Series.base, coeff_C, coeff_C]
  split <;> rfl

private theorem Patch.readChartAlgHom_normal {i : Patch S} {F : Formal S i.image}
    (hF : Represents i i.mapsTo Prod.snd F) :
    i.readChartAlgHom F = X := by
  ext j w
  change coeff j (i.readChartSeries F).val w = _
  have h := i.readChart_normal hF w w.property j
  rw [Patch.readChart, coeff_mk, extendCoeff_on _ w.property] at h
  rw [h, coeff_X, coeff_X]
  split <;> rfl

private theorem base_dividedDifference {U : Opens ℂ} {a : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ a U) {z : ℂ} (hz : z ∈ U) :
    ∃ b : ℂ → ℂ, AnalyticOnNhd ℂ b U ∧ ∀ w, a w = a z + (w - z) * b w := by
  have ha' : AnalyticAt ℂ (fun w : ℂ ↦ a (z + w)) 0 :=
    (ha z hz).comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero z)
  obtain ⟨b, hb, he⟩ := ha'.exists_eq_sum_add_pow_mul 1
  let r : ℂ → ℂ := fun w ↦ b (w - z)
  have hr (w : ℂ) : a w = a z + (w - z) * r w := by
    simpa [r, add_sub_cancel, add_comm z, smul_eq_mul] using he (w - z)
  refine ⟨r, fun w hw ↦ ?_, hr⟩
  by_cases hwz : w = z
  · subst w
    exact hb.comp_of_eq (analyticAt_id.fun_sub analyticAt_const) (sub_self z)
  · have hh : AnalyticAt ℂ (fun t ↦ (a t - a z) / (t - z)) w :=
      ((ha w hw).fun_sub analyticAt_const).div (analyticAt_id.fun_sub analyticAt_const)
        (sub_ne_zero.mpr hwz)
    refine hh.congr ?_
    filter_upwards [eventually_ne_nhds hwz] with t ht
    rw [hr t, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

private theorem Patch.constSeriesSection_split (i : Patch S) {Z : Formal S i.image}
    (hZ : Represents i i.mapsTo Prod.fst Z) (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a i.U)
    {z : ℂ} (hz : z ∈ i.U) :
    ∃ (b : ℂ → ℂ) (hb : AnalyticOnNhd ℂ b i.U),
      i.constSeriesSection a ha = algebraMap ℂ (Formal S i.image) (a z) +
        (Z - algebraMap ℂ (Formal S i.image) z) * i.constSeriesSection b hb := by
  obtain ⟨b, hb, he⟩ := base_dividedDifference ha hz
  refine ⟨b, hb, i.readChartAlgHom_injective ?_⟩
  simp only [map_add, map_sub, map_mul, AlgHom.commutes,
    i.readChartAlgHom_base hZ, PowerSeries.algebraMap_apply]
  change (i.readChartSeries (i.constSeriesSection a ha)).val =
    C _ + (C _ - C _) * (i.readChartSeries (i.constSeriesSection b hb)).val
  rw [i.readChartSeries_constSeriesSection, i.readChartSeries_constSeriesSection, ← map_sub, ← map_mul, ← map_add]
  congr 1
  funext w
  exact he w

private theorem Patch.chartSection_split (i : Patch S) {T : Formal S i.image}
    (hT : Represents i i.mapsTo Prod.snd T) (F : Formal S i.image) :
      ∃ (a : ℂ → ℂ) (ha : AnalyticOnNhd ℂ a i.U) (G : Formal S i.image),
        F = i.constSeriesSection a ha + T * G := by
  let A := i.readChartSeries F
  let P : ChartSeries i.U :=
    ⟨PowerSeries.mk fun j ↦ coeff (j + 1) A.val, fun j z ↦ by
      rw [coeff_mk]
      exact A.property (j + 1) z⟩
  let G := (completedChartEquiv i).symm P
  have hG : i.readChartAlgHom G = P.val :=
    congrArg Subtype.val ((completedChartEquiv i).apply_symm_apply _)
  have ha : AnalyticOnNhd ℂ (coeff 0 (i.readChart F)) i.U :=
    fun _ hz ↦ i.analyticAt_readChart F hz 0
  refine ⟨_, ha, G, i.readChartAlgHom_injective ?_⟩
  rw [map_add, map_mul, i.readChartAlgHom_normal hT, hG]
  change A.val = (i.readChartSeries (i.constSeriesSection _ ha)).val + X * P.val
  rw [i.readChartSeries_constSeriesSection]
  have h0 : (fun w : i.U ↦ coeff 0 (i.readChart F) w) = coeff 0 A.val := by
    funext w
    rw [Patch.readChart, coeff_mk, extendCoeff_on _ w.property]
  rw [h0]
  ext j w
  simp only [map_add, coeff_C]
  cases j with
  | zero => simp
  | succ n =>
      have h := coeff_X_pow_mul P.val 1 n
      rw [pow_one] at h
      simp [h, P]

private theorem eqBelow_mul_shift {a f g : ℂ⟦X⟧} {m : ℕ}
    (ha : coeff 0 a = 0) (h : EqBelow m f g) : EqBelow (m + 1) (a * f) (a * g) := by
  have ha' : EqBelow 1 a 0 := (eqBelow_one_iff _ _).mpr (by simpa using ha)
  have h' : EqBelow m (f - g) 0 := by
    intro j hj
    rw [map_sub, map_zero, h j hj, sub_self]
  intro j hj
  have hh := order_mul ha' h' j (by omega)
  rwa [mul_sub, map_sub, map_zero, sub_eq_zero] at hh

private theorem chart_hom_ext (i : Patch S) {Z T : Formal S i.image}
    (hZ : Represents i i.mapsTo Prod.fst Z) (hT : Represents i i.mapsTo Prod.snd T)
    (f g : Formal S i.image →+* ℂ⟦X⟧) (c : ℂ) (hc : c ∈ i.U)
    (hscalar : ∀ a : ℂ, f (algebraMap ℂ (Formal S i.image) a) =
      g (algebraMap ℂ (Formal S i.image) a))
    (hb : f Z = g Z) (ht : f T = g T)
    (hb0 : coeff 0 (f (Z - algebraMap ℂ (Formal S i.image) c)) = 0)
    (ht0 : coeff 0 (f T) = 0) : f = g := by
  have hb' : f (Z - algebraMap ℂ (Formal S i.image) c) =
      g (Z - algebraMap ℂ (Formal S i.image) c) := by rw [map_sub, map_sub, hb, hscalar]
  have hbase (m : ℕ) : ∀ a ha, EqBelow m (f (i.constSeriesSection a ha)) (g (i.constSeriesSection a ha)) := by
    induction m with
    | zero => intro a ha; exact eqBelow_zero _ _
    | succ m ih =>
        intro a ha
        obtain ⟨b, hb, he⟩ := i.constSeriesSection_split hZ a ha hc
        rw [he, map_add, map_add, map_mul, map_mul, ← hb', ← hscalar]
        exact (EqBelow.refl _).add (eqBelow_mul_shift hb0 (ih b hb))
  have hall (m : ℕ) : ∀ F, EqBelow m (f F) (g F) := by
    induction m with
    | zero => intro F; exact eqBelow_zero _ _
    | succ m ih =>
        intro F
        obtain ⟨a, ha, G, he⟩ := i.chartSection_split hT F
        rw [he, map_add, map_add, map_mul, map_mul, ← ht]
        exact (hbase (m + 1) a ha).add (eqBelow_mul_shift ht0 (ih G))
  ext F m
  exact hall (m + 1) F m (Nat.lt_succ_self m)

private theorem chartPull_scalar (i : Patch S) {P Q : Series} {z : ℂ} (hz : z ∈ i.U)
    (hP : coeff 0 P z = z) (c : ℂ) :
    atBase z (Series.pull P Q (i.readChart (algebraMap ℂ (Formal S i.image) c))) =
      C c := by
  have h := i.readChart_algebraMap c
  ext m
  rw [coeff_atBase, ← show atBase z (C (fun _ ↦ c)) = C c from by
    change PowerSeries.map (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) z) (C (fun _ ↦ c)) = _
    rw [map_C]
    rfl, coeff_atBase, ← Series.pull_scalar P Q c]
  apply Series.coeff_pull_congr
  intro j _
  rw [hP]
  exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦ h w hw j

private def chartPullMap (i : Patch S) (P Q : Series) (z : ℂ) (hz : z ∈ i.U)
    (hP : coeff 0 P z = z) (hQ : coeff 0 Q z = 0) : Formal S i.image →+* ℂ⟦X⟧ where
  toFun F := atBase z (Series.pull P Q (i.readChart F))
  map_zero' := by simpa using chartPull_scalar i hz hP (Q := Q) 0
  map_one' := by simpa using chartPull_scalar i hz hP (Q := Q) 1
  map_add' F G := by
    rw [i.readChart_add, ← map_add]
    apply PowerSeries.ext
    intro m
    rw [coeff_atBase]
    exact Series.pull_add_at (z := z) (fun j ↦ by rw [hP]; exact i.analyticAt_readChart F hz j)
      (fun j ↦ by rw [hP]; exact i.analyticAt_readChart G hz j) m
  map_mul' F G := by
    rw [i.readChart_mul, ← map_mul]
    apply PowerSeries.ext
    intro m
    rw [coeff_atBase]
    exact Series.pull_mul_at (Z := P) hQ (fun j ↦ by rw [hP]; exact i.analyticAt_readChart F hz j)
      (fun j ↦ by rw [hP]; exact i.analyticAt_readChart G hz j) m

/-- In a chart an algebra homomorphism furnished by a harmonic candidate is the Taylor
substitution determined by the images of the two coordinate sections. -/
theorem pull_ext {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
    (hp : IsHarmonic g Ω p) (i : g.Chart) {Z T : Formal g.S i.image}
    (hZ : Represents i i.mapsTo Prod.fst Z) (hT : Represents i i.mapsTo Prod.snd T)
    (F : Formal g.S i.image) :
    Series.sameOn i.U (readLocal (p.φ i.image F))
      (Series.pull (readLocal (p.φ i.image Z)) (readLocal (p.φ i.image T)) (i.readChart F)) := by
  intro z hz m
  let w : lifts d i.image := ⟨z, i.mapsTo hz⟩
  let P := readLocal (p.φ i.image Z)
  let Q := readLocal (p.φ i.image T)
  have hP : coeff 0 P z = z := coeff_zero_phi_represent hp hZ hz
  have hQ : coeff 0 Q z = 0 := coeff_zero_phi_represent hp hT hz
  let e := PowerSeries.map (Pi.evalRingHom (fun _ : lifts d i.image ↦ ℂ) w)
  let f := e.comp (p.φ i.image).toRingHom
  let q := chartPullMap i P Q z hz hP hQ
  have hf (G : Formal g.S i.image) (j : ℕ) :
      coeff j (f G) = coeff j (readLocal (p.φ i.image G)) z := by
    rw [coeff_readLocal_of_mem _ w.property]
    change coeff j (e (p.φ i.image G)) = _
    dsimp only [e]
    rw [coeff_map]
    rfl
  have hq (G : Formal g.S i.image) (j : ℕ) :
      coeff j (q G) = coeff j (Series.pull P Q (i.readChart G)) z :=
    coeff_atBase _ _ _
  have hs (c : ℂ) : f (algebraMap ℂ (Formal g.S i.image) c) = C c := by
    change e ((p.φ i.image) (algebraMap ℂ (Formal g.S i.image) c)) = _
    dsimp only [e]
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply, map_C]
    rfl
  have hb : f Z = q Z := by
    ext j
    rw [hf, hq]
    calc
      coeff j P z = coeff j (Series.pull P Q Series.base) z :=
        congrFun (congrArg (coeff j) (Series.pull_base_eq P Q).symm) z
      _ = _ := by
        apply Series.coeff_pull_congr
        intro k _
        rw [hP]
        exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦ (i.readChart_base hZ w hw k).symm
  have ht : f T = q T := by
    ext j
    rw [hf, hq, ← Series.pull_X_at hQ j]
    apply Series.coeff_pull_congr
    intro k _
    rw [hP]
    exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦ (i.readChart_normal hT w hw k).symm
  have he := chart_hom_ext i hZ hT f q z hz
    (fun c ↦ (hs c).trans (chartPull_scalar i hz hP (Q := Q) c).symm) hb ht
    (by rw [map_sub, hs, map_sub, hf, coeff_zero_C, hP, sub_self])
    (by rw [hf, hQ])
  rw [← hf, ← hq, he]

private theorem coeff_pow_leading (Q : Series) (z : ℂ) (hQ : coeff 0 Q z = 0) (m : ℕ) :
    coeff m (Q ^ m) z = (coeff 1 Q z) ^ m := by
  have h0 : constantCoeff (atBase z Q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_atBase, hQ]
  let R : ℂ⟦X⟧ := PowerSeries.mk fun j ↦ coeff (j + 1) (atBase z Q)
  have he : atBase z Q = X * R := by
    simpa only [h0, map_zero, add_zero] using eq_X_mul_shift_add_const (atBase z Q)
  have h := coeff_X_pow_mul (R ^ m) m 0
  rw [zero_add] at h
  rw [← coeff_atBase, map_pow, he, mul_pow, h, coeff_zero_eq_constantCoeff, map_pow,
    ← coeff_zero_eq_constantCoeff, coeff_mk, coeff_atBase]

/-- The first surviving coefficient transforms by the corresponding power of
the normal coordinate's linear coefficient. -/
theorem leading_image {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
    (hp : IsHarmonic g Ω p) (i : g.Chart) {Z T : Formal g.S i.image}
    (hZ : Represents i i.mapsTo Prod.fst Z) (hT : Represents i i.mapsTo Prod.snd T)
    (F : Formal g.S i.image) (m : ℕ) (hF : ∀ x : i.image, cut g.S x m (F.val x) = 0)
    {z : ℂ} (hz : z ∈ i.U) :
    coeff m (readLocal (p.φ i.image F)) z =
      coeff m (i.readChart F) z * (coeff 1 (readLocal (p.φ i.image T)) z) ^ m := by
  rw [pull_ext hp i hZ hT F z hz m]
  let P := readLocal (p.φ i.image Z)
  let Q := readLocal (p.φ i.image T)
  have hP : coeff 0 P z = z := coeff_zero_phi_represent hp hZ hz
  have hQ : coeff 0 Q z = 0 := coeff_zero_phi_represent hp hT hz
  have hcut : ∀ x : i.image, cut g.S x m (F.val x) = cut g.S x m ((0 : Formal g.S i.image).val x) := by
    intro x
    simpa [cut] using hF x
  have hvan j (hj : j < m) : coeff j (i.readChart F) = 0 := by
    have h := (i.cut_eq_iff_readChartSeries (F := F) (G := 0) m).mp hcut j hj
    simp only [Patch.readChart, coeff_mk, h]
    have h0 : (i.readChartSeries (0 : Formal g.S i.image)).val = 0 := map_zero i.readChartAlgHom
    classical
    funext w
    simp [h0, extendCoeff]
  change coeff m (Series.pull P Q (i.readChart F)) z =
    coeff m (i.readChart F) z * (coeff 1 Q z) ^ m
  simp only [Series.pull, coeff_mk]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp [hP, coeff_pow_leading Q z hQ m]
  · intro j hj hjm
    have hj' : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
    simp [hvan j hj']

end EllipticNeighborhoods
