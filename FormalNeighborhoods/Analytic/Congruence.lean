module

public import FormalNeighborhoods.Analytic.Contact

/-! Equality of analytic-space maps follows from equality of both transverse jets. -/

public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace


private theorem repr_congr {x y : Plane} (e : Inseparable x y)
    (s : AxisHol.stalk x) {φ : Plane → ℂ}
    (hs : toFilterGerm 𝓘(ℂ, Plane) Plane x (𝓝 x) le_rfl s = φ) :
    toFilterGerm 𝓘(ℂ, Plane) Plane y (𝓝 y) le_rfl
      ((AxisHol.stalkCongr e).hom.hom s) = φ := by
  obtain rfl := e.eq
  simpa only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply] using hs

private theorem pull_germ {f : Plane → Plane} (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f)
    (z : zeroLocus (axisIdeal m)) (s : AxisHol.stalk (f z.val)) {φ : Plane → ℂ}
    (hs : toFilterGerm 𝓘(ℂ, Plane) Plane _ (𝓝 (f z.val)) le_rfl s = φ) :
    let t := ((locallyRingedSpaceHom f hf).stalkMap z.val).hom s
    toFilterGerm 𝓘(ℂ, Plane) Plane z.val (𝓝 z.val) le_rfl t = φ ∘ f := by
  dsimp only
  rw [stalkMap_locallyRingedSpaceHom_apply, toFilterGerm_stalkPrecomp, hs, Germ.coe_compTendsto]

/-- Two ambient analytic maps with equal transverse jets along the axis induce the same map on its
thickening. -/
theorem ambient_congr {f g : Plane → Plane} (hf : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f)
    (hg : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω g)
    (h₁ : ∀ z, JetEq (m+1) (jetAt (Prod.fst ∘ f) z) (jetAt (Prod.fst ∘ g) z))
    (h₂ : ∀ z, JetEq (m+1) (jetAt (Prod.snd ∘ f) z) (jetAt (Prod.snd ∘ g) z)) :
    ι (axisIdeal m) ≫ locallyRingedSpaceHom f hf =
      ι (axisIdeal m) ≫ locallyRingedSpaceHom g hg := by
  have ha (p : Plane) : AnalyticAt ℂ f p := (contMDiffAt_iff_contDiffAt.mp (hf p)).analyticAt
  have hb (p : Plane) : AnalyticAt ℂ g p := (contMDiffAt_iff_contDiffAt.mp (hg p)).analyticAt
  have hz (x : zeroLocus (axisIdeal m)) : x.val.2 = 0 := (on_axis m x.val).mp x.property
  have he (z : zeroLocus (axisIdeal m)) : f z.val = g z.val := by
    obtain ⟨⟨a,t⟩,ht⟩ := z
    have e : t = 0 := (on_axis m _).mp ht
    subst t
    have h := h₁ a 0 (by omega)
    have h' := h₂ a 0 (by omega)
    rw [jetAt_zero, jetAt_zero] at h h'
    exact Prod.ext h h'
  apply LocallyRingedSpace.Hom.ext'
  suffices hh : (ι (axisIdeal m) ≫ locallyRingedSpaceHom f hf).toShHom =
      (ι (axisIdeal m) ≫ locallyRingedSpaceHom g hg).toShHom from congrArg (·.hom) hh
  refine SheafedSpace.hom_stalk_ext _ _ (by ext z : 1; exact he z) ?_
  intro z
  change (ι (axisIdeal m) ≫ locallyRingedSpaceHom f hf).stalkMap z =
    (AxisHol.stalkCongr (show Inseparable (f z.val) (g z.val) from (by rw [he z]))).hom ≫
      (ι (axisIdeal m) ≫ locallyRingedSpaceHom g hg).stalkMap z
  rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp]
  apply CommRingCat.hom_ext
  ext s
  obtain ⟨φ,hφ,hs⟩ := exists_analyticAt_toFilterGerm_eq (f z.val) s
  let e : Inseparable (f z.val) (g z.val) := (by rw [he z])
  let s' := (AxisHol.stalkCongr e).hom.hom s
  have hg' := pull_germ hg z s' (repr_congr e s (hs _ le_rfl))
  have hf' := pull_germ hf z s (hs _ le_rfl)
  apply (stalkEquiv (axisIdeal m) z).injective
  let u := ((locallyRingedSpaceHom f hf).stalkMap z.val).hom s
  let v := ((locallyRingedSpaceHom g hg).stalkMap z.val).hom s'
  refine (stalkEquiv_stalkMap_ι _ z u).trans (Eq.trans ?_ (stalkEquiv_stalkMap_ι _ z v).symm)
  change toFilterGerm _ _ _ _ _ u = _ at hf'
  change toFilterGerm _ _ _ _ _ v = _ at hg'
  apply Ideal.Quotient.eq.mpr
  apply stalkIdeal_axis m z.val _ (f := φ ∘ f - φ ∘ g)
  · rw [map_sub, hf', hg', Germ.coe_sub]
  · have hdiv : ∃ R : Plane → Plane, AnalyticAt ℂ R z.val ∧
        ∀ᶠ p in 𝓝 z.val, f p = g p + p.2^(m+1) • R p := by
      simpa only [← hz z, Prod.mk.eta] using division_of_jets ha hb h₁ h₂ z.val.1
    obtain ⟨R,hR,er⟩ := hdiv
    rw [he z] at hφ
    exact division_comp (hz z) (hb _) hφ hR er

end FormalNeighborhoods.Analytic
