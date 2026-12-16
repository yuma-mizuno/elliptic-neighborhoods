module

public import FormalNeighborhoods.Analytic.Inverse

/-! On a reduced one-dimensional manifold, a morphism over Spec ℂ which
fixes every point fixes every holomorphic function. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace


open LocallyRingedSpace

/-- For a morphism compatible with the structure maps to a spectrum, pullback on global sections
preserves the given scalar maps. -/
theorem over_constants {A B : LocallyRingedSpace.{0}} {R : CommRingCat.{0}}
    (u : R ⟶ Γ.obj (op A)) (v : R ⟶ Γ.obj (op B)) (g : A ⟶ B)
    (e : g ≫ B.toΓSpec ≫ Spec.locallyRingedSpaceMap v =
      A.toΓSpec ≫ Spec.locallyRingedSpaceMap u) :
    v ≫ Γ.map g.op = u := by
  have hn : g ≫ B.toΓSpec = A.toΓSpec ≫ Spec.locallyRingedSpaceMap (Γ.map g.op) :=
    identityToΓSpec.naturality _
  rw [← Category.assoc, hn, Category.assoc, ← Spec.locallyRingedSpaceMap_comp] at e
  apply Quiver.Hom.op_inj
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv A (op R)).injective
  exact e

variable {E : Type} [TopologicalSpace E] [ChartedSpace ℂ E]

/-- The locally ringed space of holomorphic functions on the boundary manifold. -/
abbrev boundarySpace (E : Type) [TopologicalSpace E] [ChartedSpace ℂ E] :=
  (locallyRingedSpace 𝓘(ℂ) E).ulift.{0}

/-- The ring homomorphism embedding complex constants into the holomorphic global sections of the
boundary. -/
def constantSection (E : Type) [TopologicalSpace E] [ChartedSpace ℂ E] :
    CommRingCat.of (ULift.{0} ℂ) ⟶ Γ.obj (op (boundarySpace E)) :=
  CommRingCat.ofHom (algebraMap ℂ ((holomorphicStructureSheaf 𝓘(ℂ) E).presheaf.obj (op ⊤))).ulift ≫
    ((locallyRingedSpace 𝓘(ℂ) E).uliftΓIso.{0}).inv

/-- Evaluation of a boundary germ at its base point. -/
def atPoint (x : E) : (boundarySpace E).presheaf.stalk (ULift.up x) →+* ℂ :=
  (holomorphicStructureSheaf.eval 𝓘(ℂ) E x).comp
    ((locallyRingedSpace 𝓘(ℂ) E).uliftStalkRingEquiv x).toRingHom

theorem atPoint_unit (x : E) (s : (boundarySpace E).presheaf.stalk (ULift.up x)) :
    IsUnit s ↔ atPoint x s ≠ 0 :=
  (isUnit_map_iff ((locallyRingedSpace 𝓘(ℂ) E).uliftStalkRingEquiv x) s).symm.trans
    (isUnit_stalk_iff 𝓘(ℂ) E _)

theorem atPoint_germ (U : TopologicalSpace.Opens (boundarySpace E)) (x : E)
    (hx : ULift.up x ∈ U) (s : (boundarySpace E).presheaf.obj (op U)) :
    atPoint x ((boundarySpace E).presheaf.germ U (ULift.up x) hx s) =
      holomorphicStructureSheaf.toFun 𝓘(ℂ) E _ s.down ⟨x,hx⟩ := by
  change holomorphicStructureSheaf.eval 𝓘(ℂ) E x (uliftStalkRingEquiv (locallyRingedSpace 𝓘(ℂ) E) x
    ((boundarySpace E).presheaf.germ _ _ _ s)) = _
  erw [uliftStalkRingEquiv_germ]
  exact eval_germ _ _ _ _ _ _

theorem atPoint_const (x : E) (c : ℂ) :
    atPoint x ((boundarySpace E).presheaf.germ ⊤ (ULift.up x) trivial
      (constantSection E (ULift.up c))) = c := by
  erw [atPoint_germ]
  unfold constantSection
  erw [CommRingCat.comp_apply,uliftΓIso_inv_apply]
  exact holomorphicStructureSheaf.algebraMap_apply (I := 𝓘(ℂ)) (X := E) (op ⊤) c ⟨x,trivial⟩

theorem atPoint_end (f : boundarySpace E ⟶ boundarySpace E)
    (hc : constantSection E ≫ Γ.map f.op = constantSection E)
    (x : E) (s : (boundarySpace E).presheaf.stalk (f.base (ULift.up x))) :
    atPoint x ((f.stalkMap (ULift.up x)).hom s) = atPoint (f.base (ULift.up x)).down s := by
  let y : E := (f.base (ULift.up x)).down
  let c := atPoint y s
  let t := constantSection E (ULift.up c)
  let a := (boundarySpace E).presheaf.germ ⊤ (f.base (ULift.up x)) trivial t
  have he : (f.stalkMap (ULift.up x)).hom a =
      (boundarySpace E).presheaf.germ ⊤ (ULift.up x) trivial t := by
    have e := ConcreteCategory.congr_hom (LocallyRingedSpace.stalkMap_germ f ⊤ (ULift.up x) trivial) t
    have h : f.c.app (op ⊤) t = t := ConcreteCategory.congr_hom hc (ULift.up c)
    exact e.trans (congrArg (fun u ↦ (boundarySpace E).presheaf.germ ⊤ (ULift.up x) trivial u) h)
  have hn : ¬ IsUnit (s-a) := by
    refine fun h ↦ (atPoint_unit y (s-a)).mp h ?_
    erw [map_sub, show atPoint y a = c from atPoint_const y c]
    exact sub_self _
  have hzero : atPoint x ((f.stalkMap (ULift.up x)).hom (s-a)) = 0 := by
    by_contra ne
    exact hn ((f.prop (ULift.up x)).map_nonunit _ ((atPoint_unit x _).mpr ne))
  erw [map_sub, he, map_sub, atPoint_const x c, sub_eq_zero] at hzero
  exact hzero

private theorem eq_id_of_sections (f : boundarySpace E ⟶ boundarySpace E)
    (hb : f.base = 𝟙 _)
    (he : ∀ (U : TopologicalSpace.Opens (boundarySpace E)) (s : (boundarySpace E).presheaf.obj (op U))
      (x : E) (hx : f.base (ULift.up x) ∈ U),
      holomorphicStructureSheaf.toFun 𝓘(ℂ) E _ (f.c.app (op U) s).down ⟨x,hx⟩ =
        holomorphicStructureSheaf.toFun 𝓘(ℂ) E _ s.down ⟨(f.base (ULift.up x)).down,hx⟩) :
    f = 𝟙 _ := by
  apply LocallyRingedSpace.Hom.ext'
  rcases f with ⟨⟨b,c⟩,hf⟩
  change b = 𝟙 _ at hb
  subst b
  refine PresheafedSpace.hext _ _ rfl ?_
  apply heq_of_eq
  ext U s
  apply ULift.ext
  apply holomorphicStructureSheaf.ext
  intro x
  exact he U.unop s x.val x.property

/-- An endomorphism of a complex analytic manifold that fixes the underlying points is the identity.
-/
theorem boundary_end_id [IsManifold 𝓘(ℂ) ω E] (f : ComplexAnalyticSpace.ofManifold.{0} 𝓘(ℂ) E ⟶
    ComplexAnalyticSpace.ofManifold 𝓘(ℂ) E) (hb : ∀ x, f.hom.left.base x = x) : f = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  let g : boundarySpace E ⟶ boundarySpace E := f.hom.left
  have hc : constantSection E ≫ Γ.map g.op = constantSection E :=
    over_constants _ _ g f.hom.w
  apply eq_id_of_sections g (by ext x : 1; exact hb x)
  intro U s x hx
  have h := atPoint_end g hc x ((boundarySpace E).presheaf.germ U _ hx s)
  have e := ConcreteCategory.congr_hom (LocallyRingedSpace.stalkMap_germ g U (ULift.up x) hx) s
  exact (atPoint_germ _ x hx (g.c.app _ s)).symm.trans
    ((congrArg (atPoint x) e.symm).trans (h.trans (atPoint_germ U _ hx s)))

end FormalNeighborhoods.Analytic
