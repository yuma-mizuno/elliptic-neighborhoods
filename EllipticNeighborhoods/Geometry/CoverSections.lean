module

public import EllipticNeighborhoods.Geometry.ChartPullback

/-! Reading and gluing completed sections on the cylinder cover. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti TauCeti.holomorphicStructureSheaf PowerSeries
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d}

private theorem modelGerm_congr {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (he : f =ᶠ[𝓝 z] g) :
    modelGerm hf = modelGerm hg := by
  apply toFilterGerm_nhds_injective z
  rw [toFilterGerm_modelGerm, toFilterGerm_modelGerm, Filter.Germ.coe_eq]
  exact he

def truncatedFunction (L : Series) (m : ℕ) : Plane → ℂ :=
  fun q ↦ ∑ j ∈ Finset.range m, coeff j L q.1 * q.2 ^ j

private theorem analyticAt_truncatedFunction {L : Series} {z : ℂ} (m : ℕ)
    (hL : ∀ j < m, AnalyticAt ℂ (coeff j L) z) :
    AnalyticAt ℂ (truncatedFunction L m) (z, 0) := by
  exact Finset.analyticAt_fun_sum _ fun j hj ↦
    ((hL j (Finset.mem_range.mp hj)).comp_of_eq analyticAt_fst rfl).mul (analyticAt_snd.pow j)

private theorem analyticOnNhd_truncatedFunction {i : Patch S} {L : Series}
    (hL : Series.hol i.U L) (m : ℕ) : AnalyticOnNhd ℂ (truncatedFunction L m) (axis i.U) := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  change t = 0 at ht
  subst t
  exact analyticAt_truncatedFunction m fun j _ ↦ (hL j).analyticAt (i.U.isOpen.mem_nhds hz)

def Patch.seriesOn (i : Patch S) (L : Series) (hL : Series.hol i.U L) : ChartSeries i.U :=
  ⟨PowerSeries.mk fun j (z : i.U) ↦ coeff j L z, fun j z ↦ by
      rw [coeff_mk]
      have h := (hL j).analyticAt (i.U.isOpen.mem_nhds z.property)
      exact h.congr ((i.U.isOpen.eventually_mem z.property).mono fun _ hw ↦
        (extendCoeff_on (fun w : i.U ↦ coeff j L w) hw).symm)⟩

/-- Regard a holomorphic coefficient series as a completed section on a patch. -/
def Patch.formalOfSeries (i : Patch S) (L : Series) (hL : Series.hol i.U L) : Formal S i.image :=
  (completedChartEquiv i).symm (i.seriesOn L hL)

theorem Patch.readChart_formalOfSeries (i : Patch S) (L : Series) (hL : Series.hol i.U L) :
    Series.sameOn i.U (i.readChart (i.formalOfSeries L hL)) L := by
  intro z hz j
  unfold Patch.readChart
  rw [coeff_mk, extendCoeff_on _ hz]
  change coeff j ((completedChartEquiv i) ((completedChartEquiv i).symm (i.seriesOn L hL))).val ⟨z, hz⟩ = _
  rw [Equiv.apply_symm_apply, Patch.seriesOn, coeff_mk]

private theorem chartStalkJetEquiv_truncatedFunction (i : Patch S) {z : ℂ} (hz : z ∈ i.U)
    (L : Series) {m : ℕ} (hL : ∀ j < m, AnalyticAt ℂ (coeff j L) z)
    (a : Stalk S (d.proj z))
    (ha : underlying S (d.proj z) a = ↑(truncatedFunction L m ∘ i.e)) :
    chartStalkJetEquiv i hz m (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (∑ j ∈ (Finset.range m).attach,
        Polynomial.monomial j.val (modelGerm (hL j.val (Finset.mem_range.mp j.property)))) := by
  apply chartStalkJetEquiv_of_polynomial i hz a ha hL (b := 0) analyticAt_const
  filter_upwards [i.e.open_target.mem_nhds (i.axis_mem_target hz)] with q hq
  change truncatedFunction L m (i.e (i.e.symm q)) = truncatedFunction L m q + q.2 ^ m * 0
  rw [i.e.right_inv hq, mul_zero, add_zero]

theorem Patch.formalOfSeries_rep (i : Patch S) {L : Series} (hL : Series.hol i.U L)
    {z : ℂ} (hz : z ∈ i.U) (m : ℕ) :
    ∃ a : Stalk S (d.proj z), underlying S (d.proj z) a = ↑(truncatedFunction L m ∘ i.e) ∧
      cut S (d.proj z) m ((i.formalOfSeries L hL).val ⟨d.proj z, i.mapsTo hz⟩) =
        Ideal.Quotient.mk _ a := by
  obtain ⟨a, ha⟩ := i.stalk_exists (analyticOnNhd_truncatedFunction hL m) hz
  refine ⟨a, ha, ?_⟩
  have hh (j : ℕ) : AnalyticAt ℂ (coeff j L) z := (hL j).analyticAt (i.U.isOpen.mem_nhds hz)
  have he := chartStalkJetEquiv_truncatedFunction i hz L (fun j _ ↦ hh j) a ha
  change cut S (d.proj z) m ((i.formalOfSeries L hL).val (i.liftEquiv ⟨z,hz⟩)) = _
  unfold Patch.formalOfSeries
  erw [Patch.cut_completedChartEquiv_symm i (i.seriesOn L hL) m ⟨z, hz⟩]
  apply (chartStalkJetEquiv i hz m).injective
  rw [RingEquiv.apply_symm_apply, he]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply modelGerm_congr
  rw [Patch.seriesOn, coeff_mk]
  exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦ extendCoeff_on
    (fun w : i.U ↦ coeff j.val L w) hw

/-- A polynomial representative of each cut is equivalent to equality with the
analytic coefficient series of a section on the patch. -/
theorem reads_iff_readChart (i : Patch S) (F : ∀ z, Tower S (d.proj z))
    (G : Formal S i.image) (hG : ∀ z (hz : z ∈ i.U), F z = G.val ⟨d.proj z, i.mapsTo hz⟩)
    (L : Series) (hL : Series.hol i.U L) :
    Reads i F L ↔ Series.sameOn i.U (i.readChart G) L := by
  constructor
  · intro h z hz j
    obtain ⟨a, ha, hc⟩ := h z hz (j + 1)
    rw [hG z hz] at hc
    rw [i.coeff_readChart_at_cut G (Nat.lt_succ_self j) hz]
    unfold Patch.cutCoeff Patch.cutCoeffGerm
    have hL' := fun k ↦ (hL k).analyticAt (i.U.isOpen.mem_nhds hz)
    rw [hc, chartStalkJetEquiv_truncatedFunction i hz L (fun k _ ↦ hL' k) a ha,
      truncatedCoeff_model_polynomial (Nat.lt_succ_self j) (fun k _ ↦ hL' k),
      eval_modelGerm]
  · intro h
    have he : G = i.formalOfSeries L hL := by
      apply i.readChartSeries_injective
      apply Subtype.ext
      ext k z
      have h' := (h z z.property k).trans
        ((i.readChart_formalOfSeries L hL) z z.property k).symm
      simpa only [Patch.readChart, coeff_mk, extendCoeff_on _ z.property] using h'
    intro z hz m
    rw [hG z hz, he]
    exact i.formalOfSeries_rep hL hz m

theorem coverFormal_mem {Cyl : CylinderCover S} {F : ∀ z, Tower S (d.proj z)}
    (hF : CoverSection Cyl F) (i : Patch S)
    (G : ∀ x : i.image, Tower S x)
    (hG : ∀ z : i.U, G (i.liftEquiv z) = F z) : (completeLaw S).pred G := by
  intro m x
  obtain ⟨z, rfl⟩ := i.liftEquiv.surjective x
  obtain ⟨f, hf⟩ := hF.2 m z
  have h := hf.and (i.U.isOpen.mem_nhds z.property)
  obtain ⟨U, hU, hOpen, hz⟩ := eventually_nhds_iff.mp h
  let V : Opens d.E :=
    ⟨d.proj '' U, (show IsOpenMap d.proj from isOpenMap_quotient_mk'_add) _ hOpen⟩
  have hV : V ≤ i.image := by
    rintro x ⟨w, hw, rfl⟩
    exact i.mapsTo (hU w hw).2
  refine ⟨V, ⟨z, hz, rfl⟩, CategoryTheory.homOfLE hV, f, ?_⟩
  rintro ⟨x, w, hw, rfl⟩
  have hw' := (hU w hw).2
  obtain ⟨s, hs, hcut⟩ := (hU w hw).1
  refine ⟨s, hs, ?_⟩
  change cut S (d.proj w) m (G (i.liftEquiv ⟨w, hw'⟩)) = _
  rw [hG, hcut]

/-- Local descent of a covered section to a patch on which the uniformizing lift is fixed. -/
def Patch.coverFormal (i : Patch S) {Cyl : CylinderCover S} {F : ∀ z, Tower S (d.proj z)}
    (hF : CoverSection Cyl F) : Formal S i.image := by
  let G := fun z : i.U ↦ F z
  let P := fun x : i.image ↦ Tower S x
  let G' := Equiv.piCongrLeft P i.liftEquiv G
  refine ⟨G', coverFormal_mem hF i G' ?_⟩
  exact Equiv.piCongrLeft_apply_apply P i.liftEquiv G

theorem Patch.coverFormal_apply (i : Patch S) {Cyl : CylinderCover S}
    {F : ∀ z, Tower S (d.proj z)} (hF : CoverSection Cyl F) {z : ℂ} (hz : z ∈ i.U) :
    (i.coverFormal hF).val ⟨d.proj z, i.mapsTo hz⟩ = F z := by
  change (i.coverFormal hF).val (i.liftEquiv ⟨z, hz⟩) = F z
  exact Equiv.piCongrLeft_apply_apply (fun x : i.image ↦ Tower S x) i.liftEquiv
    (fun z : i.U ↦ F z) ⟨z, hz⟩

theorem reads_iff_coverFormal (i : Patch S) {Cyl : CylinderCover S}
    {F : ∀ z, Tower S (d.proj z)} (hF : CoverSection Cyl F) (L : Series) (hL : Series.hol i.U L) :
    Reads i F L ↔ Series.sameOn i.U (i.readChart (i.coverFormal hF)) L :=
  reads_iff_readChart i F (i.coverFormal hF) (fun _ hz ↦ (i.coverFormal_apply hF hz).symm) L hL

def Patch.narrow (i : Patch S) {U : Opens ℂ} (h : U ≤ i.U) : Patch S where
  U := U
  e := i.e
  chart := i.chart
  src z hz := i.src z (h hz)
  axis z hz := i.axis z (h hz)

theorem Patch.narrow_image_le (i : Patch S) {U : Opens ℂ} (h : U ≤ i.U) :
    (i.narrow h).image ≤ i.image := by
  rintro x ⟨z, hz, rfl⟩
  exact i.mapsTo (h hz)

theorem Patch.readChart_narrow (i : Patch S) {U : Opens ℂ} (h : U ≤ i.U) (F : Formal S i.image) :
    Series.sameOn U ((i.narrow h).readChart (restrict (i.narrow_image_le h) F)) (i.readChart F) := by
  intro z hz m
  rw [(i.narrow h).coeff_readChart_at_cut _ (Nat.lt_succ_self m) hz,
    i.coeff_readChart_at_cut F (Nat.lt_succ_self m) (h hz)]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  have he := cut_restrict (i.narrow_image_le h) F ⟨d.proj z, (i.narrow h).mapsTo hz⟩ (m + 1)
  rw [he]
  rfl

private theorem restrict_self {W : Opens d.E} (F : Formal S W) : restrict le_rfl F = F := by
  apply Subtype.ext
  rfl

private theorem compare_formalOfSeries (i j : Patch S) {L_i L_j : Series}
    (h_i : Series.hol i.U L_i) (h_j : Series.hol j.U L_j) (l : ℤ × ℤ)
    (h : ∀ z ∈ i.U, d.shift l z ∈ j.U →
      Series.sameAt z L_i (alongTransition (change i j) L_j))
    {z : ℂ} (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U) :
    HEq ((i.formalOfSeries L_i h_i).val ⟨d.proj z, i.mapsTo hz⟩)
      ((j.formalOfSeries L_j h_j).val ⟨d.proj (d.shift l z), j.mapsTo hw⟩) := by
  let U : Opens ℂ := ⟨i.U ∩ d.shift l ⁻¹' j.U,
    i.U.isOpen.inter (j.U.isOpen.preimage (by unfold Data.shift; fun_prop))⟩
  have hU : U ≤ i.U := fun _ hz ↦ hz.1
  let k := i.narrow hU
  have hk : k.image ≤ i.image := i.narrow_image_le hU
  have hj : k.image ≤ j.image := by
    rintro y ⟨w, hw, rfl⟩
    rw [← d.proj_shift l w]
    exact j.mapsTo hw.2
  let F := i.formalOfSeries L_i h_i
  let G := j.formalOfSeries L_j h_j
  have he : restrict hk F = restrict hj G := by
    apply k.readChartSeries_injective
    apply Subtype.ext
    ext m x
    have hG := chart_transition k j hj le_rfl G l x.property x.property.2 m
    rw [restrict_self] at hG
    have hF := i.readChart_narrow hU F x x.property m
    have hF' := (i.readChart_formalOfSeries L_i h_i x x.property.1 m)
    have hm := h x x.property.1 x.property.2 m
    have he : coeff m (alongTransition (change k j) (j.readChart G)) x =
        coeff m (alongTransition (change i j) L_j) x := by
      change coeff m (alongTransition (change i j) (j.readChart G)) x = _
      apply Series.coeff_pull_congr
      intro r _
      have h0 : coeff 0 (Series.jet (fun q ↦ (change i j q).1)) x = d.shift l x := by
        simp only [Series.jet, coeff_mk, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        exact congrArg Prod.fst (change_axis i j l x x.property.1 x.property.2)
      rw [h0]
      exact (j.U.isOpen.eventually_mem x.property.2).mono fun w hw ↦
        j.readChart_formalOfSeries L_j h_j w hw r
    have hEq := hF.trans (hF'.trans (hm.trans (he.symm.trans hG.symm)))
    simpa only [Patch.readChart, coeff_mk, extendCoeff_on _ x.property] using hEq
  have hEq := congrArg (fun A : Formal S k.image ↦ A.val ⟨d.proj z, k.mapsTo ⟨hz, hw⟩⟩) he
  change HEq (F.val ⟨d.proj z, i.mapsTo hz⟩)
    (G.val ⟨d.proj (d.shift l z), j.mapsTo hw⟩)
  change F.val (⟨d.proj z, i.mapsTo hz⟩ : i.image) =
    G.val (⟨d.proj z, hj (k.mapsTo ⟨hz, hw⟩)⟩ : j.image) at hEq
  exact hEq.heq.trans (by
    have hs : (⟨d.proj z, hj (k.mapsTo ⟨hz, hw⟩)⟩ : j.image) =
        ⟨d.proj (d.shift l z), j.mapsTo hw⟩ := Subtype.ext (d.proj_shift l z).symm
    have hdep (x y : j.image) (e : x = y) : HEq (G.val x) (G.val y) := by
      subst y
      rfl
    exact hdep _ _ hs)

theorem coverSection_unique_of_reads {Cyl : CylinderCover S}
    {F G : ∀ z, Tower S (d.proj z)} (hF : CoverSection Cyl F) (hG : CoverSection Cyl G)
    {L : Patch S → Series} (hL : ∀ i, Series.hol i.U (L i))
    (hFr : ∀ i, Reads i F (L i)) (hGr : ∀ i, Reads i G (L i)) : F = G := by
  funext z
  obtain ⟨i, hz⟩ := patch_cover S z
  have hFi := (reads_iff_coverFormal i hF (L i) (hL i)).mp (hFr i)
  have hGi := (reads_iff_coverFormal i hG (L i) (hL i)).mp (hGr i)
  have he : i.coverFormal hF = i.coverFormal hG := by
    apply i.readChartSeries_injective
    apply Subtype.ext
    ext m x
    have h := (hFi x x.property m).trans (hGi x x.property m).symm
    simpa only [Patch.readChart, coeff_mk, extendCoeff_on _ x.property] using h
  rw [← i.coverFormal_apply hF hz, ← i.coverFormal_apply hG hz, he]

/-- Analytic power series that agree by coordinate substitution over every cylinder
overlap define a unique completed section of the pulled-back sheaf. -/
theorem coverSection_of_analytic_series (Cyl : CylinderCover S)
    (L : Patch S → Series) (hL : ∀ i, Series.hol i.U (L i))
    (hCompat : ∀ (i j : Patch S) (z w : ℂ), z ∈ i.U → w ∈ j.U →
      Cyl.lift z = Cyl.lift w → Series.sameAt z (L i) (alongTransition (change i j) (L j))) :
    ∃! F : ∀ z, Tower S (d.proj z), CoverSection Cyl F ∧ ∀ i, Reads i F (L i) := by
  classical
  let i₀ : ℂ → Patch S := fun z ↦ (patch_cover S z).choose
  have hi₀ (z : ℂ) : z ∈ (i₀ z).U := (patch_cover S z).choose_spec
  let F : ∀ z, Tower S (d.proj z) := fun z ↦
    ((i₀ z).formalOfSeries (L (i₀ z)) (hL (i₀ z))).val ⟨d.proj z, (i₀ z).mapsTo (hi₀ z)⟩
  have hshift (a : ℤ) (z : ℂ) : d.shift (a, 0) z = z + a := by
    simp [Data.shift]
  have hcompat (i j : Patch S) (a : ℤ) (z : ℂ) (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U) :
      Series.sameAt z (L i) (alongTransition (change i j) (L j)) :=
    hCompat i j z _ hz hw ((Cyl.fiber z _).mpr ⟨a, hshift a z⟩)
  have hcompare (i : Patch S) (z : ℂ) (hz : z ∈ i.U) :
      F z = (i.formalOfSeries (L i) (hL i)).val ⟨d.proj z, i.mapsTo hz⟩ := by
    have he : d.shift (0, 0) z = z := by simp [hshift]
    have hz' : d.shift (0, 0) z ∈ i.U := by rwa [he]
    have h := compare_formalOfSeries (i₀ z) i (hL (i₀ z)) (hL i) (0, 0)
      (hcompat (i₀ z) i 0) (hi₀ z) hz'
    have hx : (⟨d.proj (d.shift (0, 0) z), i.mapsTo hz'⟩ : i.image) =
        ⟨d.proj z, i.mapsTo hz⟩ := Subtype.ext (congrArg d.proj he)
    exact eq_of_heq (h.trans (by
      have hdep (x y : i.image) (e : x = y) :
          HEq ((i.formalOfSeries (L i) (hL i)).val x)
            ((i.formalOfSeries (L i) (hL i)).val y) := by subst y; rfl
      exact hdep _ _ hx))
  have hRead (i : Patch S) : Reads i F (L i) := fun z hz m ↦ by
    rw [hcompare i z hz]
    exact i.formalOfSeries_rep (hL i) hz m
  have hF : CoverSection Cyl F := by
    constructor
    · intro z w hzw
      obtain ⟨a, ha⟩ := (Cyl.fiber z w).mp hzw
      have hw : w = d.shift (a, 0) z := ha.trans (hshift a z).symm
      have h : HEq (F z) (F (d.shift (a, 0) z)) :=
        compare_formalOfSeries (i₀ z) (i₀ (d.shift (a, 0) z)) (hL (i₀ z))
        (hL (i₀ (d.shift (a, 0) z))) (a, 0)
        (hcompat (i₀ z) (i₀ (d.shift (a, 0) z)) a) (hi₀ z) (hi₀ (d.shift (a, 0) z))
      have hdep (u v : ℂ) (e : u = v) : HEq (F u) (F v) := by subst v; rfl
      exact h.trans (hdep _ _ hw.symm)
    · intro m z
      refine ⟨truncatedFunction (L (i₀ z)) m ∘ (i₀ z).e, ?_⟩
      exact ((i₀ z).U.isOpen.eventually_mem (hi₀ z)).mono fun w hw ↦ hRead (i₀ z) w hw m
  exact ⟨F, ⟨hF, hRead⟩, fun _ hG ↦ coverSection_unique_of_reads hG.1 hF hL hG.2 hRead⟩

/-- Reading a section on two patches over the same point of the cylinder gives
expansions related by the corresponding analytic coordinate transition. -/
theorem reads_transition {Cyl : CylinderCover S} {F : ∀ z, Tower S (d.proj z)}
    (hF : CoverSection Cyl F) (i j : Patch S) {L_i L_j : Series}
    (hi : Series.hol i.U L_i) (hj : Series.hol j.U L_j)
    (hri : Reads i F L_i) (hrj : Reads j F L_j) (a : ℤ)
    {z : ℂ} (hz : z ∈ i.U) (hw : d.shift (a, 0) z ∈ j.U) :
    Series.sameAt z L_i (alongTransition (change i j) L_j) := by
  let l : ℤ × ℤ := (a, 0)
  let U : Opens ℂ := ⟨i.U ∩ d.shift l ⁻¹' j.U,
    i.U.isOpen.inter (j.U.isOpen.preimage (by unfold Data.shift; fun_prop))⟩
  have hU : U ≤ i.U := fun _ hz ↦ hz.1
  let k := i.narrow hU
  have hk : k.image ≤ i.image := i.narrow_image_le hU
  have hj' : k.image ≤ j.image := by
    rintro y ⟨q, hq, rfl⟩
    rw [← d.proj_shift l q]
    exact j.mapsTo hq.2
  let G_i := i.coverFormal hF
  let G_j := j.coverFormal hF
  have he : restrict hk G_i = restrict hj' G_j := by
    apply Subtype.ext
    funext y
    obtain ⟨y, q, hq, rfl⟩ := y
    have h₁ := i.coverFormal_apply hF hq.1
    have h₂ := j.coverFormal_apply hF hq.2
    have hcover := hF.1 q (d.shift l q) ((Cyl.fiber q _).mpr ⟨a, by simp [l, Data.shift]⟩)
    have he := h₁.heq.trans (hcover.trans h₂.symm.heq)
    exact eq_of_heq (he.trans (by
      have hs : (⟨d.proj (d.shift l q), j.mapsTo hq.2⟩ : j.image) =
          ⟨d.proj q, hj' (k.mapsTo hq)⟩ := Subtype.ext (d.proj_shift l q)
      have hdep (x y : j.image) (hxy : x = y) : HEq (G_j.val x) (G_j.val y) := by
        subst y
        rfl
      exact hdep _ _ hs))
  have hiEq := (reads_iff_coverFormal i hF L_i hi).mp hri
  have hjEq := (reads_iff_coverFormal j hF L_j hj).mp hrj
  intro m
  have h₁ := i.readChart_narrow hU G_i z ⟨hz, hw⟩ m
  have h₂ := chart_transition k j hj' le_rfl G_j l ⟨hz, hw⟩ hw m
  rw [← he, restrict_self] at h₂
  have h₃ : coeff m (alongTransition (change i j) (j.readChart G_j)) z =
      coeff m (alongTransition (change i j) L_j) z := by
    apply Series.coeff_pull_congr
    intro r _
    have h0 : coeff 0 (Series.jet (fun q ↦ (change i j q).1)) z = d.shift l z := by
      simp only [Series.jet, coeff_mk, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact congrArg Prod.fst (change_axis i j l z hz hw)
    rw [h0]
    exact (j.U.isOpen.eventually_mem hw).mono fun u hu ↦ hjEq u hu r
  exact (hiEq z hz m).symm.trans (h₁.symm.trans (h₂.trans h₃))

end EllipticNeighborhoods
