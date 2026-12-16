module

public import FormalNeighborhoods.Quotient.Stalk

/-!
# Descent through the invariant sheaf

A lattice-invariant morphism factors through the topological quotient on points and through the
invariant sheaf on sections. The descended map is a morphism of locally ringed spaces.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology
open PresheafedSpace.Hom
variable {X Y Z : LocallyRingedSpace.{0}} {B : TopCat.{0}}


namespace Presentation
variable (P : Presentation X B)

theorem isQuotient : IsQuotientMap P.q :=
  P.localHomeo.isOpenMap.isQuotientMap P.q.hom.continuous P.onto

variable (f : X ⟶ Z) (hf : ∀ l, P.act l ≫ f = f)
include hf in
theorem factors : Function.FactorsThrough f.base P.q := by
  intro x y he
  obtain ⟨l,rfl⟩ := P.transitive x y he
  exact congrArg (fun g : X ⟶ Z ↦ g.base x) (hf l).symm

/-- The continuous map on the quotient base induced by an invariant morphism. -/
def descBase : B ⟶ Z.toTopCat :=
  TopCat.ofHom (P.isQuotient.lift f.base.hom (P.factors f hf))

theorem comp_base : P.q ≫ P.descBase f hf = f.base := by
  ext x
  exact congr($(P.isQuotient.lift_comp f.base.hom (P.factors f hf)) x)

/-- The inverse image of an open set under the descended base map. -/
abbrev dom (W : Opens Z) := (Opens.map (P.descBase f hf)).obj W

theorem le_dom (W : Opens Z) :
    P.upstairs (P.dom f hf W) ≤ (Opens.map f.base).obj W := by
  intro x hx
  change (P.q ≫ P.descBase f hf) x ∈ W at hx
  rw [P.comp_base] at hx
  exact hx

theorem maps_fixed (W : Opens Z) (s : Z.presheaf.obj (op W)) :
    f.toHom.appLE _ _ (P.le_dom f hf W) s ∈ Fixed.ring P.action (op (P.dom f hf W)) := by
  intro l
  have he : ((P.act l).toHom ≫ f.toHom : X.toPresheafedSpace ⟶ Z.toPresheafedSpace) = f.toHom := by
    rw [← LocallyRingedSpace.comp_toHom, hf]
  change (f.toHom.appLE _ _ (P.le_dom f hf W) ≫
    (P.act l).toHom.appLE _ _ (P.stable (P.dom f hf W) l)) s = _
  rw [appLE_comp_appLE,congr_appLE he _ (P.le_dom f hf W)]

/-- The descended presheafed space morphism, with pullback valued in the invariant sections. -/
def descPresheaf : P.quotient.toPresheafedSpace ⟶ Z.toPresheafedSpace where
  base := P.descBase f hf
  c :=
    { app W := CommRingCat.ofHom ((f.toHom.appLE _ _ (P.le_dom f hf W.unop)).hom.codRestrict
        _ (P.maps_fixed f hf W.unop))
      naturality W V i := by
        apply CommRingCat.hom_ext
        ext s
        apply Subtype.ext
        change (Z.presheaf.map i ≫ f.toHom.appLE _ _ (P.le_dom f hf V.unop)) s =
          (f.toHom.appLE _ _ (P.le_dom f hf W.unop) ≫
          X.presheaf.map ((Opens.map P.q).map ((Opens.map (P.descBase f hf)).map i.unop)).op) s
        rw [map_appLE,appLE_map] }

theorem comp_presheaf : P.proj ≫ P.descPresheaf f hf = f.toHom := by
  refine PresheafedSpace.ext_of_app (P.comp_base f hf) fun W ↦ ?_
  erw [PresheafedSpace.comp_c_app]
  have he : (P.descPresheaf f hf).c.app (op W) ≫ P.proj.c.app (op (P.dom f hf W)) =
      f.toHom.appLE _ _ (P.le_dom f hf W) := by
    apply CommRingCat.hom_ext
    ext s
    rfl
  erw [he,appLE_def]
  erw [Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun t ↦ f.c.app (op W) ≫ t)
    (X.presheaf.map_id (op ((Opens.map f.base).obj W)))).trans (Category.comp_id _)

/-- The morphism of locally ringed spaces induced by a morphism invariant under the lattice action.
-/
def desc : P.quotient ⟶ Z where
  toHom := P.descPresheaf f hf
  prop y := by
    obtain ⟨x,hx⟩ := P.onto y
    exact LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq P.π _ f (P.comp_presheaf f hf) hx

/-- The descended morphism recovers the original map after precomposition with the quotient
projection. -/
@[reassoc (attr := simp)]
theorem π_desc : P.π ≫ P.desc f hf = f :=
  LocallyRingedSpace.Hom.ext' (P.comp_presheaf f hf)

end Presentation
end FormalNeighborhoods.Quotient
