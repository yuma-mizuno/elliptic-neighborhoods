module

public import FormalNeighborhoods.Quotient.Descent
public import TauCeti.Geometry.ComplexAnalyticSpace.OpenSubspace

/-!
# Analytic quotients by a lattice action

A presentation by locally disjoint lattice translates gives a quotient with the analytic
structure of the original charts. Invariant analytic morphisms descend through the quotient
projection.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}


theorem cas_ext {f g : X ⟶ Y} (e : f.hom.left = g.hom.left) : f = g :=
  by apply ObjectProperty.hom_ext; apply Over.OverMorphism.ext; exact e

/-- A quotient presentation of an analytic space whose lattice action preserves the structure map
over the complex base. -/
structure Action (X : ComplexAnalyticSpace.{0}) (B : TopCat.{0}) extends
    Presentation X.obj.left B where
  over : ∀ l, act l ≫ X.obj.hom = X.obj.hom

namespace Action
variable (A : Action X B)

/-- The underlying locally ringed quotient of the analytic presentation. -/
abbrev Q := A.toPresentation.quotient
/-- The projection of locally ringed spaces underlying the analytic quotient. -/
abbrev π := A.toPresentation.π

theorem open_chart {W : Opens X.obj.left} (hw : Set.InjOn A.q W) :
    LocallyRingedSpace.IsOpenImmersion (X.obj.left.ofRestrict W.isOpenEmbedding ≫ A.π) := by
  let i := X.obj.left.ofRestrict W.isOpenEmbedding
  have : ∀ x, IsIso ((i ≫ A.π).stalkMap x) := by
    intro x
    rw [LocallyRingedSpace.stalkMap_comp]
    have ha : IsIso (A.π.stalkMap (i.base x)) := A.toPresentation.π_stalk _
    have hi : IsIso (i.stalkMap x) := LocallyRingedSpace.ofRestrict_stalkMap_isIso _ _ _
    exact ((@asIso _ _ _ _ _ ha) ≪≫ (@asIso _ _ _ _ _ hi)).isIso_hom
  apply LocallyRingedSpace.IsOpenImmersion.of_stalk_iso (i ≫ A.π)
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(i ≫ A.π).base.hom.continuous, ?_, A.localHomeo.isOpenMap.comp W.isOpenEmbedding.isOpenMap⟩
  exact fun a b h ↦ Subtype.ext (hw a.property b.property h)

/-- The analytic space on the invariant locally ringed quotient. -/
def obj : ComplexAnalyticSpace.{0} where
  obj := Over.mk (A.toPresentation.desc X.obj.hom A.over)
  property := by
    apply (isComplexAnalyticSpace_iff_forall_exists_isOpenImmersion _).mpr
    intro y
    obtain ⟨x,rfl⟩ := A.onto y
    obtain ⟨U,hu,hx,he⟩ := A.localHomeo.isLocallyInjective x
    let W : Opens X.obj.left := ⟨U,hu⟩
    refine ⟨X.restrict W,Over.homMk (X.obj.left.ofRestrict W.isOpenEmbedding ≫ A.π)
      ?_, A.open_chart (W := W) he, ⟨x,hx⟩, rfl⟩
    exact (Category.assoc _ _ _).trans (congrArg (X.obj.left.ofRestrict W.isOpenEmbedding ≫ ·)
      (A.toPresentation.π_desc X.obj.hom A.over))

/-- The projection from the analytic space to the lattice quotient. -/
def map : X ⟶ A.obj :=
  ObjectProperty.homMk (Over.homMk A.π (A.toPresentation.π_desc X.obj.hom A.over))

/-- The analytic quotient projection is an epimorphism. -/
instance epi : Epi A.map where
  left_cancellation g h he := by
    apply cas_ext
    apply (cancel_epi A.π).mp
    exact congrArg (fun u ↦ u.hom.left) he

variable (f : X ⟶ Z) (hf : ∀ l, A.act l ≫ f.hom.left = f.hom.left)

/-- The analytic morphism induced on the quotient by an invariant analytic morphism. -/
def desc : A.obj ⟶ Z :=
  ObjectProperty.homMk (Over.homMk (A.toPresentation.desc f.hom.left hf) (by
    apply (cancel_epi A.π).mp
    erw [← Category.assoc, A.toPresentation.π_desc, Over.w]
    exact (A.toPresentation.π_desc X.obj.hom A.over).symm))

@[reassoc (attr := simp)]
theorem map_desc : A.map ≫ A.desc f hf = f :=
  cas_ext (A.toPresentation.π_desc f.hom.left hf)

end Action
end FormalNeighborhoods.Quotient
