module

public import EllipticNeighborhoods.Geometry.Marking

/-! Gluing all the prescribed representatives on a common neighborhood. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

theorem Data.exists_shift_of_proj_eq {z w : ℂ} (h : d.proj z = d.proj w) :
    ∃ l, d.shift l z = w := by
  obtain ⟨⟨t, ht⟩, he⟩ := Quotient.exact h.symm
  obtain ⟨b, a, rfl⟩ := PeriodPair.mem_lattice.mp ht
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at he
  change (b : ℂ) * d.τ + a + z = w at he
  refine ⟨(a, b), ?_⟩
  simp only [Data.shift, ← he]
  ac_rfl

theorem Patch.axis_target (i : Patch S) {z : ℂ} (hz : z ∈ i.U) : (z, 0) ∈ i.e.target :=
  i.axis z hz ▸ i.e.map_source (i.src z hz)

theorem Patch.on_axis (i : Patch S) {x : d.E} (hx : x ∈ i.image) :
    S.ι x ∈ i.e.source ∧ i.e (S.ι x) ∈ EllipticNeighborhoods.axis i.U := by
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨i.src z hz, by rw [i.axis z hz]; exact ⟨hz, rfl⟩⟩

private theorem linear_jac (A B : Plane →L[ℂ] Plane) :
    let det := fun L : Plane →L[ℂ] Plane ↦
      (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1
    det (B.comp A) = det A * det B := by
  have e (x : Plane) : B x = x.1 • B (1, 0) + x.2 • B (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [e (A (1, 0)), e (A (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem change_jac_comp (i j k : Patch S) {y : S.M}
    (hi : y ∈ i.e.source) (hj : y ∈ j.e.source) (hk : y ∈ k.e.source) :
    jac (change i k) (i.e y) = jac (change i j) (i.e y) * jac (change j k) (j.e y) := by
  have ha := (𝓘(ℂ, Plane)).analyticAt_extendCoordChange i.chart j.chart hi hj
  have hb : AnalyticAt ℂ (change j k) (change i j (i.e y)) := by
    change AnalyticAt ℂ (change j k) (j.e (i.e.symm (i.e y)))
    rw [i.e.left_inv hi]
    exact (𝓘(ℂ, Plane)).analyticAt_extendCoordChange j.chart k.chart hj hk
  have eq : change i k =ᶠ[𝓝 (i.e y)] change j k ∘ change i j := by
    have hc : Tendsto i.e.symm (𝓝 (i.e y)) (𝓝 y) := by
      simpa only [i.e.left_inv hi] using (i.e.symm.continuousAt (i.e.map_source hi)).tendsto
    filter_upwards [hc.eventually (j.e.open_source.eventually_mem hj)] with p hp
    change k.e (i.e.symm p) = k.e (j.e.symm (j.e (i.e.symm p)))
    rw [j.e.left_inv hp]
  have e : change i j (i.e y) = j.e y := congrArg j.e (i.e.left_inv hi)
  have he := eq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hb.differentiableAt ha.differentiableAt, e] at he
  unfold jac
  rw [he]
  exact linear_jac _ _

/-- Conditions on an ambient point in the domain of a particular chart. -/
private def Good (ρ : Volume S) (i : Patch S) (y : S.M) : Prop :=
  y ∈ i.e.source ∧ AnalyticAt ℂ (rep (ρ i).val) (i.e y) ∧ rep (ρ i).val (i.e y) ≠ 0 ∧
    ((i.e y).2 = 0 ↔ y ∈ Set.range S.ι)

theorem rep_eq_residue {U : Opens ℂ} (f : O U) {z : ℂ} (hz : z ∈ U) :
    rep f (z, 0) = residue f z hz := by
  have he := (TauCeti.holomorphicGerms.exists_ofFun_eq f).choose_spec
  obtain ⟨hf, e⟩ := he
  exact (TauCeti.holomorphicGerms.eval_ofFun (z, 0)
    (show (z, 0) ∈ axis U from ⟨hz, rfl⟩) _ hf).symm.trans
      (congrArg (TauCeti.holomorphicGerms.eval _ _) e)

theorem residue_ne_zero {U : Opens ℂ} (f : (O U)ˣ) {z : ℂ} (hz : z ∈ U) :
    residue f.val z hz ≠ 0 :=
  (f.isUnit.map (TauCeti.holomorphicGerms.eval (z, 0)
    (show (z, 0) ∈ axis U from ⟨hz, rfl⟩))).ne_zero

private theorem good_nhds (ρ : Volume S) (i : Patch S) {x : d.E} (hx : x ∈ i.image) :
    ∀ᶠ y in 𝓝 (S.ι x), Good ρ i y := by
  obtain ⟨z, hz, rfl⟩ := hx
  have he := i.src z hz
  have hc := (i.e.continuousAt he).tendsto
  rw [i.axis z hz] at hc
  have ha := analyticOnNhd_rep (ρ i).val (z, 0) ⟨hz, rfl⟩
  have hn : rep (ρ i).val (z, 0) ≠ 0 := by
    rw [rep_eq_residue _ hz]
    exact residue_ne_zero _ hz
  obtain ⟨V, hV, eV⟩ := S.ι.isEmbedding.isInducing.isOpen_iff.mp i.image.isOpen
  have hv : S.ι (d.proj z) ∈ V := show d.proj z ∈ S.ι ⁻¹' V by
    rw [eV]; exact i.mapsTo hz
  filter_upwards [i.e.open_source.eventually_mem he, hc.eventually ha.eventually_analyticAt,
    hc.eventually (ha.continuousAt.eventually_ne hn), hV.eventually_mem hv,
    (continuous_fst.continuousAt.tendsto.comp hc).eventually (i.U.isOpen.eventually_mem hz)]
    with y hy h₁ h₂ h₃ h₄
  refine ⟨hy, h₁, h₂, ?_, ?_⟩
  · intro ht
    have e : i.e y = ((i.e y).1, 0) := Prod.ext rfl ht
    exact ⟨d.proj (i.e y).1, i.e.injOn (i.src _ h₄) hy ((i.axis _ h₄).trans e.symm)⟩
  · rintro ⟨w, rfl⟩
    exact (i.on_axis (x := w) (by change w ∈ (i.image : Set d.E); rw [← eV]; exact h₃)).2.2

private def Agree (ρ : Volume S) (i j : Patch S) (y : S.M) : Prop :=
  (i.e y).2 * rep (ρ j).val (j.e y) * jac (change i j) (i.e y) =
    (j.e y).2 * rep (ρ i).val (i.e y)

private theorem agree_nhds {ρ : Volume S} (h : Glues S ρ) (i j : Patch S)
    {x : d.E} (hi : x ∈ i.image) (hj : x ∈ j.image) :
    ∀ᶠ y in 𝓝 (S.ι x), Agree ρ i j y := by
  obtain ⟨z, hz, rfl⟩ := hi
  obtain ⟨w, hw, he⟩ := hj
  obtain ⟨l, rfl⟩ := Data.exists_shift_of_proj_eq he.symm
  have hc := (i.e.continuousAt (i.src z hz)).tendsto
  rw [i.axis z hz] at hc
  filter_upwards [hc.eventually (h i j l z hz hw), i.e.eventually_left_inverse (i.src z hz)]
    with y hy ey
  have e : change i j (i.e y) = j.e y := congrArg j.e ey
  rw [e] at hy
  exact hy

private theorem agree_via {ρ : Volume S} {i j k : Patch S} {y : S.M}
    (hi : Good ρ i y) (hj : Good ρ j y) (hk : Good ρ k y)
    (hik : Agree ρ i k y) (hjk : Agree ρ j k y) : Agree ρ i j y := by
  unfold Agree at *
  by_cases hy : y ∈ Set.range S.ι
  · rw [hi.2.2.2.mpr hy, hj.2.2.2.mpr hy, zero_mul, zero_mul, zero_mul]
  have hn := mt hk.2.2.2.mp hy
  rw [change_jac_comp i j k hi.1 hj.1 hk.1] at hik
  apply mul_left_cancel₀ hn
  calc
    _ = (i.e y).2 * ((k.e y).2 * rep (ρ j).val (j.e y)) * jac (change i j) (i.e y) := by ring
    _ = (j.e y).2 * ((i.e y).2 * rep (ρ k).val (k.e y) *
        (jac (change i j) (i.e y) * jac (change j k) (j.e y))) := by rw [← hjk]; ring
    _ = _ := by rw [hik]; ring

/-- Finitely many closed neighborhoods suffice as reference charts. Only the
restriction of each closed set to the embedded curve has to lie in the patch. -/
private theorem closed_references (S : Surface d) :
    ∃ (t : Finset d.E) (K : d.E → Set S.M) (b : d.E → Patch S),
      (∀ a, IsClosed (K a)) ∧ (∀ a x, S.ι x ∈ K a → x ∈ (b a).image) ∧
      ∀ x, ∃ a ∈ t, K a ∈ 𝓝 (S.ι x) := by
  have := ChartedSpace.locallyCompactSpace Plane S.M
  have loc (x : d.E) : ∃ K : Set S.M, ∃ i : Patch S, K ∈ 𝓝 (S.ι x) ∧ IsClosed K ∧
      ∀ y, S.ι y ∈ K → y ∈ i.image := by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := patch_cover S z
    obtain ⟨V, hV, eV⟩ := S.ι.isEmbedding.isInducing.isOpen_iff.mp i.image.isOpen
    have e (y : d.E) : S.ι y ∈ V ↔ y ∈ i.image := Set.ext_iff.mp eV y
    obtain ⟨K, hK, hc, hsub⟩ := exists_mem_nhds_isClosed_subset
      (hV.mem_nhds ((e (d.proj z)).mpr (i.mapsTo hi)))
    exact ⟨K, i, hK, hc, fun y hy ↦ (e y).mp (hsub hy)⟩
  choose K b hK hc hsub using loc
  have cov : Set.univ ⊆ ⋃ a, S.ι ⁻¹' interior (K a) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hK x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun a ↦ isOpen_interior.preimage S.ι.isEmbedding.continuous) cov
  refine ⟨t, K, b, hc, hsub, fun x ↦ ?_⟩
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨a, ha, mem_interior_iff_mem_nhds.mp hx⟩

theorem Glues.onNeighborhood {ρ : Volume S} (h : Glues S ρ) : OnNeighborhood S ρ := by
  obtain ⟨t, K, b, hc, hsub, cov⟩ := closed_references S
  let P := fun i y ↦ Good ρ i y ∧ (∃ a ∈ t, y ∈ K a) ∧
    ∀ a ∈ t, y ∈ K a → Good ρ (b a) y ∧ Agree ρ i (b a) y
  have hp (i : Patch S) {x : d.E} (hx : x ∈ i.image) : ∀ᶠ y in 𝓝 (S.ι x), P i y := by
    obtain ⟨a, ha, hK⟩ := cov x
    refine (good_nhds ρ i hx).and (Eventually.and ?_ ((eventually_all_finset t).mpr ?_))
    · filter_upwards [hK] with y hy
      exact ⟨a, ha, hy⟩
    · intro c _
      by_cases hy : S.ι x ∈ K c
      · have hb := hsub c x hy
        exact ((good_nhds ρ (b c) hb).and (agree_nhds h i (b c) hx hb)).mono fun _ he _ ↦ he
      · filter_upwards [(hc c).isOpen_compl.eventually_mem hy] with y hcy hy'
        exact (hcy hy').elim
  let V := fun i : Patch S ↦ (⟨interior {p | p ∈ i.e.target ∧ P i (i.e.symm p)},
    isOpen_interior⟩ : Opens Plane)
  have incl (i : Patch S) : axis i.U ⊆ V i := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    change w = 0 at hw
    subst w
    have ht := i.axis_target hz
    have hcont := (i.e.symm.continuousAt ht).tendsto
    rw [i.inverse_axis hz] at hcont
    exact mem_interior_iff_mem_nhds.mpr
      ((i.e.open_target.eventually_mem ht).and (hcont.eventually (hp i (i.mapsTo hz))))
  have mem (i : Patch S) {p : Plane} (hm : p ∈ V i) :
      p ∈ i.e.target ∧ P i (i.e.symm p) := interior_subset hm
  have good (i : Patch S) {p : Plane} (hm : p ∈ V i) :
      AnalyticAt ℂ (rep (ρ i).val) p ∧ rep (ρ i).val p ≠ 0 ∧
      (p.2 = 0 ↔ i.e.symm p ∈ Set.range S.ι) := by
    obtain ⟨ht, hg, _⟩ := mem i hm
    simpa only [i.e.right_inv ht] using hg.2
  refine ⟨V, fun i ↦ ⟨incl i, fun _ hm ↦ (mem i hm).1,
    fun _ hm ↦ (good i hm).1, fun _ hm ↦ (good i hm).2⟩, ?_, ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨i, hi⟩ := patch_cover S z
    exact ⟨i, i.src z hi, incl i (i.on_axis (i.mapsTo hi)).2⟩
  · intro i j p hi hj hq
    have pi := mem i hi
    have pj := (mem j hq).2
    change P j (j.e.symm (j.e (i.e.symm p))) at pj
    rw [j.e.left_inv hj] at pj
    obtain ⟨a, ha, hy⟩ := pi.2.2.1
    obtain ⟨hk, hik⟩ := pi.2.2.2 a ha hy
    have H := agree_via pi.2.1 pj.1 hk hik (pj.2.2 a ha hy).2
    unfold Agree at H
    rw [i.e.right_inv pi.1] at H
    exact H

theorem OnNeighborhood.glues {ρ : Volume S} (h : OnNeighborhood S ρ) : Glues S ρ := by
  obtain ⟨V, hV, _, hgl⟩ := h
  intro i j l z hi hj
  have hj' := j.src _ hj
  rw [d.proj_shift] at hj'
  have he := (i.e.symm.continuousAt (i.axis_target hi)).tendsto
  rw [i.inverse_axis hi] at he
  have hf := (change_analytic i j l z hi hj).continuousAt.tendsto
  rw [change_axis i j l z hi hj] at hf
  filter_upwards [(V i).isOpen.eventually_mem ((hV i).1 (show (z, 0) ∈ axis i.U from ⟨hi, rfl⟩)),
    he.eventually (j.e.open_source.eventually_mem hj'),
    hf.eventually ((V j).isOpen.eventually_mem ((hV j).1
      (show (d.shift l z, 0) ∈ axis j.U from ⟨hj, rfl⟩)))] with p hp hs hq
  exact hgl i j p hp hs hq

theorem glues_iff_onNeighborhood (S : Surface d) (ρ : Volume S) :
    Glues S ρ ↔ OnNeighborhood S ρ := ⟨Glues.onNeighborhood, OnNeighborhood.glues⟩

theorem germComparison (S : Surface d) : GermComparison S := by
  refine ⟨patch_cover S, glues_iff_onNeighborhood S, fun b ↦ ?_⟩
  simp only [← glues_iff_onNeighborhood]
  exact marking_iff b

end EllipticNeighborhoods
