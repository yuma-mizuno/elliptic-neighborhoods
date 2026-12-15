module

public import EllipticNeighborhoods.Geometry.KernelInverse
public import EllipticNeighborhoods.Geometry.CoverSections

/-! The kernel isomorphism and descent of the logarithmic form. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series TauCeti.holomorphicStructureSheaf TopologicalSpace
open scoped Topology ContDiff Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {A : Global d}

namespace HarmonicChartData

variable (c : HarmonicChartData g Ω A) {W : Opens d.E}

private theorem pull_zero_below (i : g.Chart) {U : Opens ℂ} (hU : U ≤ i.U)
    (F : Series) (m : ℕ) :
    (∀ j < m, Set.EqOn (coeff j (pull (c.Z i) (c.T i) F)) 0 U) ↔
      (∀ j < m, Set.EqOn (coeff j F) 0 U) := by
  have coeff_eq (j : ℕ) (h : ∀ k < j, Set.EqOn (coeff k F) 0 U) (z : ℂ) (hz : z ∈ U) :
      coeff j (pull (c.Z i) (c.T i) F) z = coeff j F z * conormal g i z ^ j := by
    rw [coeff_pull_of_vanish (c.normal_zero i z (hU hz)), c.base i z (hU hz),
      c.normal_one i z (hU hz)]
    intro k hk
    rw [c.base i z (hU hz)]
    exact (U.isOpen.eventually_mem hz).mono fun w hw ↦ h k hk hw
  constructor
  · intro h j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro z hz
      have hh := h j hj hz
      rw [coeff_eq j (fun k hk ↦ ih k hk (hk.trans hj)) z hz] at hh
      exact (mul_eq_zero.mp hh).resolve_right
        (pow_ne_zero _ (conormal_eq g i (hU hz) ▸ conormal_ne_zero g i (hU hz)))
  · intro h j hj z hz
    rw [coeff_eq j (fun k hk ↦ h k (hk.trans hj)) z hz, h j hj hz]
    exact zero_mul _

private theorem cutCoeff_zero (i : g.Chart) (m j : ℕ) (hj : j < m) (z : ℂ) (hz : z ∈ i.U) :
    i.cutCoeff 0 hj z hz = 0 := by
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  change eval 𝓘(ℂ) ℂ z (truncatedCoeff hj
    (chartStalkJetEquiv i hz m (cut g.S (d.proj z) m 0))) = 0
  simp only [map_zero]

theorem candidate_filtered (m : ℕ) (F : Formal g.S W) :
    (∀ x : W, cut g.S x m (F.val x) = 0) ↔ ∀ k < m, coeff k (c.candidate.φ W F) = 0 := by
  have chart_cuts (i : g.Chart) :
      (∀ j < m, Set.EqOn (coeff j (chartSource i F)) 0 (i.overOpen W).U) ↔
        (∀ x : (i.overOpen W).image, cut g.S x m ((restrict (i.overOpen_le W) F).val x) = 0) := by
    constructor
    · intro h x
      have he := (i.overOpen W).cut_eq_of_coeff_eq m
        (F := restrict (i.overOpen_le W) F) (G := 0) (fun j hj z hz ↦ by
          rw [← Patch.coeff_readChart_at_cut _ _ hj hz, cutCoeff_zero]
          exact h j hj hz) x
      change _ = cut g.S x m 0 at he
      simpa only [map_zero] using he
    · intro h j hj z hz
      rw [chartSource, Patch.coeff_readChart_at_cut _ _ hj hz]
      unfold Patch.cutCoeff Patch.cutCoeffGerm
      rw [h ⟨d.proj z, (i.overOpen W).mapsTo hz⟩]
      simp only [map_zero, Pi.zero_apply]
  have chart_eq (i : g.Chart) :
      (∀ j < m, Set.EqOn (coeff j (c.chartImage i F)) 0 (i.overOpen W).U) ↔
        (∀ x : (i.overOpen W).image, cut g.S x m ((restrict (i.overOpen_le W) F).val x) = 0) :=
    (c.pull_zero_below i inf_le_left _ _).trans (chart_cuts i)
  constructor
  · intro h j hj
    funext z
    obtain ⟨i, hi⟩ := patch_cover g.S (z : ℂ)
    rw [show coeff j (c.candidate.φ W F) z = _ from c.coeff_image_chart i F z hi j]
    exact ((chart_eq i).mpr (fun x ↦ h ⟨x, i.overOpen_le W x.property⟩)) j hj ⟨hi, z.property⟩
  · intro h x
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, rfl⟩ := (show Function.Surjective d.proj from Quotient.mk_surjective) x
    obtain ⟨i, hi⟩ := patch_cover g.S z
    exact (chart_eq i).mp (fun j hj z hz ↦ by
      rw [← c.candidate_read_chart i F z hz j, coeff_readLocal_of_mem _ hz.2, h j hj]
      rfl) ⟨d.proj z, (i.overOpen W).mapsTo ⟨hi, hx⟩⟩

theorem candidate_injective : Function.Injective (c.candidate.φ W) := by
  intro F G he
  apply sub_eq_zero.mp
  apply formal_ext_cut
  intro x m
  have h := (c.candidate_filtered m (F-G)).mpr fun j _ ↦ by
    rw [map_sub, he, sub_self, map_zero]
  change _ = cut g.S x m 0
  rw [map_zero]
  exact h x

private theorem cutCoeff_eval (i : g.Chart) {z : ℂ} (hz : z ∈ i.U)
    (F : Formal g.S i.image) (a : Stalk g.S (d.proj z))
    (h : cut g.S (d.proj z) 1 (F.val ⟨d.proj z, i.mapsTo hz⟩) = Ideal.Quotient.mk _ a) :
    i.cutCoeff F (Nat.zero_lt_succ 0) z hz = eval 𝓘(ℂ, Plane) g.S.M (g.S.ι (d.proj z)) a := by
  let e := chartStalkJetEquiv i hz 1
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk _ a))
  have he := congrArg e.symm hq
  rw [RingEquiv.symm_apply_apply, chartStalkJetEquiv_symm_mk] at he
  have hh : i.jetEval hz q - a ∈ boundaryIdeal g.S (d.proj z) := by
    simpa only [pow_one] using (Ideal.Quotient.eq.mp he)
  have heval (b : Stalk g.S (d.proj z)) :
      eval 𝓘(ℂ) ℂ z (TauCeti.holomorphicStructureSheaf.restrictHyperplane z 0 (i.stalkEquiv hz b)) =
        eval 𝓘(ℂ, Plane) g.S.M (g.S.ι (d.proj z)) b := by
    rw [i.restrictHyperplane_stalkEquiv hz, eval_stalkPrecomp, eval_stalkPrecomp]
  have hi : TauCeti.holomorphicStructureSheaf.restrictHyperplane z 0
      (i.stalkEquiv hz (i.jetEval hz q)) =
    TauCeti.holomorphicStructureSheaf.restrictHyperplane z 0 (i.stalkEquiv hz a) := by
    have hh' : TauCeti.holomorphicStructureSheaf.restrictHyperplane z 0
        (i.stalkEquiv hz (i.jetEval hz q - a)) = 0 := by
      rw [i.restrictHyperplane_stalkEquiv hz]
      rw [show (stalkPrecomp 𝓘(ℂ) d.E g.S.ι g.S.ι.contMDiff (d.proj z))
        (i.jetEval hz q - a) = 0 from hh, map_zero]
    rw [map_sub, map_sub, sub_eq_zero] at hh'
    exact hh'
  have hj : i.stalkEquiv hz (i.jetEval hz q) = modelJetEval z q :=
    (i.stalkEquiv hz).apply_symm_apply _
  rw [hj, modelJetEval_restrict] at hi
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  rw [h, ← hq, truncatedCoeff_mk, hi, heval]

theorem candidate_boundary (F : Formal g.S W) (z : lifts d W) (a : Stalk g.S (d.proj z))
    (h : cut g.S (d.proj z) 1 (F.val ⟨d.proj z, z.property⟩) = Ideal.Quotient.mk _ a) :
    coeff 0 (c.candidate.φ W F) z = eval 𝓘(ℂ, Plane) g.S.M (g.S.ι (d.proj z)) a := by
  obtain ⟨i, hi⟩ := patch_cover g.S (z : ℂ)
  have hzi : z.val ∈ (i.overOpen W).U := ⟨hi, z.property⟩
  change coeff 0 (c.image F) z = _
  rw [c.coeff_image_chart i F z hi, chartImage, coeff_zero_pull, c.base i z hi, chartSource,
    Patch.coeff_readChart_at_cut _ _ (Nat.zero_lt_succ 0) hzi]
  exact cutCoeff_eval (i.overOpen W) hzi _ a h

private theorem chartSource_on_image (i : g.Chart) (F : Formal g.S i.image) :
    sameOn i.U (chartSource i F) (i.readChart F) := by
  intro z hz m
  have hi : z ∈ (i.overOpen i.image).U := ⟨hz, i.mapsTo hz⟩
  rw [chartSource, Patch.coeff_readChart_at_cut _ _ (Nat.lt_succ_self m) hi,
    Patch.coeff_readChart_at_cut _ _ (Nat.lt_succ_self m) hz]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  rfl

theorem readRepresentatives (i : g.Chart) (F : Formal g.S i.image) (L : Series)
    (hL : sameOn i.U (i.readChart F) L) :
    sameOn i.U (c.candidate.read F) (pull (c.Z i) (c.T i) L) := by
  intro z hz m
  have hi : z ∈ (i.overOpen i.image).U := ⟨hz, i.mapsTo hz⟩
  rw [Candidate.read, c.candidate_read_chart i F z hi m, chartImage]
  apply coeff_pull_congr
  intro j _
  rw [c.base i z hz]
  exact (i.U.isOpen.eventually_mem hz).mono fun w hw ↦
    (chartSource_on_image i F w hw j).trans (hL w hw j)

private theorem local_preimage (i : g.Chart) (F : Local d W) (hK : InKernel A F) :
    ∃ G : Formal g.S (i.overOpen W).image,
      sameOn (lifts d (i.overOpen W).image) (c.candidate.read G) (readLocal F) := by
  let p := i.overOpen W
  have hF := ((mem_range_readSection_iff F).mp hK.1).1
  have hDF := ((mem_range_readSection_iff F).mp hK.1).2
  obtain ⟨L, hL, he⟩ := c.exists_preimage p (U := p.U) le_rfl (readLocal F)
    (fun j ↦ (hF j).mono inf_le_right) (fun z hz ↦ hK.2 z hz.2)
  let G := p.formalOfSeries L (fun j ↦ (hL j).differentiableOn)
  have hr := c.readRepresentatives p G L (p.readChart_formalOfSeries L _)
  have ho : sameOn p.U (c.candidate.read G) (readLocal F) := by
    intro z hz m
    exact (hr z hz m).trans (he z hz m)
  refine ⟨G, ?_⟩
  intro z hz m
  obtain ⟨w, hw, hwz⟩ := hz
  obtain ⟨l, rfl⟩ := d.exists_shift_of_proj_eq hwz
  let wz : lifts d p.image := ⟨w, p.mapsTo hw⟩
  let wf : lifts d W := ⟨w, hw.2⟩
  have hdG := c.image_deck G m l wz
  have hdF := hDF m l wf
  have hv := ho w hw m
  change coeff m (readLocal (c.image G)) w = _ at hv
  rw [coeff_readLocal_of_mem _ wz.property, coeff_readLocal_of_mem _ wf.property] at hv
  change coeff m (readLocal (c.image G)) (d.shift l w) = _
  rw [coeff_readLocal_of_mem _ (shift_mem_lifts l wz),
    coeff_readLocal_of_mem _ (shift_mem_lifts l wf)]
  have hn : d.factor l w ≠ 0 := by
    simp [Data.factor, TauCeti.thetaFactor_def]
  apply mul_left_cancel₀ (pow_ne_zero m hn)
  exact hdG.trans (hv.trans hdF.symm)

theorem candidate_surjective_kernel (F : Local d W) (h : InKernel A F) :
    ∃ G : Formal g.S W, c.candidate.φ W G = F := by
  classical
  choose Gi hGi using fun i : g.Chart ↦ c.local_preimage i F h
  let V := fun i : g.Chart ↦ (i.overOpen W).image
  have hi (i : g.Chart) : V i ≤ W := i.overOpen_le W
  have cov (x : W) : ∃ i : g.Chart, x.val ∈ V i := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, rfl⟩ := (show Function.Surjective d.proj from Quotient.mk_surjective) x
    obtain ⟨i, hz⟩ := patch_cover g.S z
    exact ⟨i, (i.overOpen W).mapsTo ⟨hz, hx⟩⟩
  have comp (i j : g.Chart) : restrict (U := V i ⊓ V j) inf_le_left (Gi i) =
      restrict inf_le_right (Gi j) := by
    apply c.candidate_injective
    ext m z
    have h₁ := c.compatible _ _ inf_le_left (Gi i) z z.property m
    have h₂ := c.compatible _ _ inf_le_right (Gi j) z z.property m
    rw [coeff_readLocal_of_mem _ z.property] at h₁ h₂
    exact h₁.trans ((hGi i z z.property.1 m).trans ((hGi j z z.property.2 m).symm.trans h₂.symm))
  let G' : ∀ x : W, Tower g.S x := fun x ↦ (Gi (cov x).choose).val ⟨x, (cov x).choose_spec⟩
  have eqOn (i : g.Chart) (x : V i) : G' ⟨x, hi i x.property⟩ = (Gi i).val x := by
    let xW : W := ⟨x, hi i x.property⟩
    let j := (cov xW).choose
    have hj : x.val ∈ V j := (cov xW).choose_spec
    exact congrFun (congrArg Subtype.val (comp j i)) ⟨x, hj, x.property⟩
  have hG' : (completeLaw g.S).pred G' := by
    apply (completeLaw g.S).locality
    intro x
    obtain ⟨i, hx⟩ := cov x
    refine ⟨V i, hx, CategoryTheory.homOfLE (hi i), ?_⟩
    change (completeLaw g.S).pred (fun y : V i ↦ G' ⟨y, hi i y.property⟩)
    rw [funext (eqOn i)]
    exact (Gi i).property
  let G : Formal g.S W := ⟨G', hG'⟩
  have hr (i : g.Chart) : restrict (hi i) G = Gi i := Subtype.ext (funext (eqOn i))
  refine ⟨G, ?_⟩
  ext m z
  obtain ⟨i, hz⟩ := cov ⟨d.proj z, z.property⟩
  have hh := c.compatible (V i) W (hi i) G z hz m
  rw [hr i] at hh
  have ht := hh.symm.trans (hGi i z hz m)
  rw [coeff_readLocal_of_mem _ z.property, coeff_readLocal_of_mem _ z.property] at ht
  exact ht

/-- The descended isomorphism preserves all three components of the logarithmic form. -/
theorem candidate_form (i : g.Chart) : OnChart g Ω c.candidate i := by
  refine ⟨i.image, i.mapsTo, rfl, i.baseSection, i.fiberSection, i.volumeSection Ω,
    i.baseRep, i.fiberRep, i.volumeRep Ω, ?_⟩
  have hZ : sameOn i.U (c.candidate.Z i) (c.Z i) := by
    have hh := c.readRepresentatives i i.baseSection Series.base (i.readChart_base i.baseRep)
    rwa [pull_base_eq] at hh
  have hT : sameOn i.U (c.candidate.T i) (c.T i) := by
    have hh := c.readRepresentatives i i.fiberSection X (i.readChart_normal i.fiberRep)
    intro z hz m
    exact (hh z hz m).trans (pull_X_at (c.normal_zero i z hz) m)
  have hR : sameOn i.U (c.candidate.R i) (tail (c.T i)) := by
    intro z hz m
    rw [Candidate.coeff_R, coeff_tail]
    exact hT z hz (m+1)
  have hU : sameOn i.U (c.candidate.unit Ω i) (pull (c.Z i) (c.T i) (density Ω i)) :=
    c.readRepresentatives i (i.volumeSection Ω) _ (i.readChart_rep (analyticOnNhd_rep (Ω i).val) (i.volumeRep Ω))
  refine ⟨fun z hz ↦ (hT z hz 1).trans ((c.normal_one i z hz).trans (conormal_eq g i hz)), ?_⟩
  change PreservesForm d (readGlobal A) (c.candidate.Z i) (c.candidate.R i) (c.candidate.unit Ω i) i.U
  let r := tail (c.T i)
  let r' := c.candidate.R i
  let Z := c.Z i
  let Z' := c.candidate.Z i
  let u := pull (c.Z i) (c.T i) (density Ω i)
  let u' := c.candidate.unit Ω i
  let γ : Series := C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w)
  have hh := c.form i
  change PreservesForm d (readGlobal A) Z r u i.U at hh
  change PreservesForm d (readGlobal A) Z' r' u' i.U
  unfold PreservesForm at hh ⊢
  have loc (z : ℂ) (hz : z ∈ i.U) (m : ℕ) :
      AgreeBelow z (m+1) u' u ∧ AgreeBelow z (m+1) r' r ∧
      AgreeBelow z (m+1) (r' + euler r') (r + euler r) ∧
      AgreeBelow z (m+1) (nabla d r' - γ * r') (nabla d r - γ * r) ∧
      AgreeBelow z (m+1) (-D d r') (-D d r) ∧
      AgreeBelow z (m+1) (euler Z') (euler Z) ∧
      AgreeBelow z (m+1) (nabla d Z') (nabla d Z) ∧
      AgreeBelow z (m+1) (-D d Z') (-D d Z) := by
    have hr : AgreeBelow z (m+1) r' r := fun j _ ↦ hR z hz j
    have hZ' : AgreeBelow z (m+1) Z' Z := fun j _ ↦ hZ z hz j
    refine ⟨fun j _ ↦ hU z hz j, hr, hr.add hr.euler, ?_, ?_, hZ'.euler, ?_, ?_⟩
    · have hN : AgreeBelow z (m+1) (nabla d r') (nabla d r) := fun j _ ↦ sameOn_nabla hR z hz j
      exact hN.sub ((show AgreeBelow z (m+1) γ γ from fun _ _ ↦ rfl).mul hr)
    · intro j _
      rw [map_neg, map_neg, Pi.neg_apply, Pi.neg_apply]
      exact congrArg Neg.neg (sameOn_D hR z hz j)
    · exact fun j _ ↦ sameOn_nabla hZ z hz j
    · intro j _
      rw [map_neg, map_neg, Pi.neg_apply, Pi.neg_apply]
      exact congrArg Neg.neg (sameOn_D hZ z hz j)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz m
    obtain ⟨hu, hr, hl, hZr, _, hLZ, hZz, _⟩ := loc z hz m
    exact (hu.mul ((hl.mul hZz).sub (hZr.mul hLZ)) m (Nat.lt_succ_self m)).trans
      ((hh.1 z hz m).trans (hr m (Nat.lt_succ_self m)).symm)
  · intro z hz m
    obtain ⟨hu, hr, hl, _, hb, hLZ, _, hZb⟩ := loc z hz m
    exact (hu.mul ((hl.mul hZb).sub (hb.mul hLZ)) m (Nat.lt_succ_self m)).trans
      ((hh.2.1 z hz m).trans ((hr.mul (fun _ _ ↦ rfl)) m (Nat.lt_succ_self m)).symm)
  · intro z hz m
    obtain ⟨hu, hr, _, hZr, hb, _, hZz, hZb⟩ := loc z hz m
    exact (hu.mul ((hZr.mul hZb).sub (hb.mul hZz)) m (Nat.lt_succ_self m)).trans
      ((hh.2.2 z hz m).trans ((hr.mul (fun _ _ ↦ rfl)) m (Nat.lt_succ_self m)).symm)

theorem kernel_equiv : IsLocalIso g c.candidate W where
  inj := c.candidate_injective
  image := Set.ext fun F ↦ ⟨by rintro ⟨G, rfl⟩; exact c.candidate_kernel G,
    fun h ↦ c.candidate_surjective_kernel F h⟩
  filtered := c.candidate_filtered
  boundary := c.candidate_boundary

/-- Smooth local kernel coordinates with the stated transition and form identities
supply the compatible harmonic coordinate isomorphism. -/
theorem isHarmonic (positive : coeff 0 (readGlobal A) = 0)
    (harmonic : nabla d (readGlobal A) = 0) : IsHarmonic g Ω c.candidate :=
  ⟨positive, harmonic, c.compatible, fun _ ↦ c.kernel_equiv, c.candidate_form⟩

end HarmonicChartData

end EllipticNeighborhoods
