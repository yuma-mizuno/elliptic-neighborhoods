module

public import EllipticNeighborhoods.Geometry.Harmonic

/-! Local holomorphic representatives in the completed structure sheaf. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace TauCeti.holomorphicStructureSheaf
open scoped Topology Manifold ContDiff

variable {d : Data} {S : Surface d} {U V : Opens d.E}

theorem formal_ext_cut {F G : Formal S U}
    (h : ∀ (x : U) (m : ℕ), cut S x m (F.val x) = cut S x m (G.val x)) : F = G := by
  apply Subtype.ext
  funext x
  exact AdicCompletion.ext_evalₐ (h x)

theorem cut_restrict (h : U ≤ V) (F : Formal S V) (x : U) (m : ℕ) :
    cut S x m ((restrict h F).val x) =
      cut S x m (F.val ⟨x.val, h x.property⟩) := rfl

theorem patch_image_open (i : Patch S) : IsOpen (d.proj '' (i.U : Set ℂ)) :=
  (show IsOpenMap d.proj from isOpenMap_quotient_mk'_add) _ i.U.isOpen

def Patch.image (i : Patch S) : Opens d.E :=
  ⟨_, patch_image_open i⟩

theorem Patch.mapsTo (i : Patch S) :
    Set.MapsTo d.proj (i.U : Set ℂ) (i.image : Set d.E) := Set.mapsTo_image _ _

theorem Patch.injOn (i : Patch S) : Set.InjOn d.proj i.U := by
  intro z hz w hw h
  have e := i.axis z hz
  rw [h, i.axis w hw] at e
  exact (congrArg Prod.fst e).symm

theorem analyticOnNhd_rep {W : Opens ℂ} (f : O W) :
    AnalyticOnNhd ℂ (rep f) (axis W) :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq f).choose_spec.choose

theorem Patch.stalk_exists (i : Patch S) {f : Plane → ℂ}
    (hf : AnalyticOnNhd ℂ f (EllipticNeighborhoods.axis i.U)) {z : ℂ} (hz : z ∈ i.U) :
    ∃ a : Stalk S (d.proj z), underlying S (d.proj z) a =
      ((f ∘ i.e : S.M → ℂ) : Germ (𝓝 (S.ι (d.proj z))) ℂ) := by
  apply exists_toFilterGerm_nhds_eq_iff.mpr
  have he := i.src z hz
  have ha : AnalyticAt ℂ f (i.e (S.ι (d.proj z))) := by
    rw [i.axis z hz]
    exact hf _ ⟨hz, rfl⟩
  filter_upwards [i.e.open_source.mem_nhds he,
    (i.e.continuousAt he).eventually ha.eventually_analyticAt] with y hy hfy
  exact ContMDiffAt.comp y (contMDiffAt_iff_contDiffAt.mpr hfy.contDiffAt)
    (contMDiffAt_of_mem_maximalAtlas i.chart hy)

/-- Equality on the whole projected open follows from equality of analytic germs,
without an injectivity assumption on the map from a stalk to its completion. -/
theorem represents_unique {i : Patch S} {h : Set.MapsTo d.proj (i.U : Set ℂ) (U : Set d.E)}
    (cover : (U : Set d.E) = d.proj '' (i.U : Set ℂ)) {f : Plane → ℂ}
    {F G : Formal S U} (hF : Represents i h f F) (hG : Represents i h f G) : F = G := by
  apply Subtype.ext
  funext x
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, hz, rfl⟩ := (show x ∈ d.proj '' (i.U : Set ℂ) by rw [← cover]; exact hx)
  obtain ⟨a, ha, ea⟩ := hF z hz
  obtain ⟨b, hb, eb⟩ := hG z hz
  have e : a = b := toFilterGerm_nhds_injective _ (ha.trans hb.symm)
  exact ea.trans ((congrArg (AdicCompletion.of _ _) e).trans eb.symm)

/-- All finite quotient sections use the same local holomorphic representative. -/
theorem represents_existsUnique (i : Patch S) {f : Plane → ℂ}
    (hf : AnalyticOnNhd ℂ f (axis i.U)) :
    ∃! F : Formal S i.image, Represents i i.mapsTo f F := by
  have ex (x : i.image) : ∃ a : Stalk S x, underlying S x a =
      ((f ∘ i.e : S.M → ℂ) : Germ (𝓝 (S.ι x)) ℂ) := by
    obtain ⟨x, z, hz, rfl⟩ := x
    exact i.stalk_exists hf hz
  choose a ha using ex
  let F : ∀ x : i.image, Tower S x := fun x ↦ AdicCompletion.of _ _ (a x)
  have mem : (completeLaw S).pred F := by
    intro m
    apply TopCat.PrelocalPredicate.sheafifyOf
    exact ⟨f ∘ i.e, fun x ↦ ⟨a x, ha x, AdicCompletion.evalₐ_of _ _ _⟩⟩
  have hF : Represents i i.mapsTo f ⟨F, mem⟩ :=
    fun z hz ↦ ⟨_, ha ⟨d.proj z, i.mapsTo hz⟩, rfl⟩
  exact ⟨_, hF, fun _ hG ↦ represents_unique rfl hG hF⟩

theorem conormal_ne_zero (g : BoundaryGerm d) (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
    TauCeti.holomorphicGerms.eval z hz (g.c i) ≠ 0 := by
  have hd : i.e.MDifferentiable 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas i.chart).mdifferentiableOn (by simp),
     (contMDiffOn_symm_of_mem_maximalAtlas i.chart).mdifferentiableOn (by simp)⟩
  obtain ⟨v, hv⟩ := (hd.mfderiv (i.src z hz)).surjective (0, 1)
  have h := g.differential i z hz v
  intro he
  rw [he, zero_mul] at h
  exact one_ne_zero ((congrArg Prod.snd hv).symm.trans h)

end EllipticNeighborhoods
