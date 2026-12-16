module

public import FormalNeighborhoods.Quotient.Elliptic

/-!
# The reduced boundary of a wall quotient

At order zero the wall deck action is the lattice action on the additive axis. The boundary of
the quotient is identified with the marked elliptic curve.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

open scoped Manifold ContDiff
open holomorphicStructureSheaf closedAnalyticSubspace
open LocallyRingedSpace

variable {d : Data} {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)

/-- The descended boundary morphism from the order-zero quotient to the elliptic curve. -/
def boundary : (deckAction s 0).obj ⟶ elliptic d :=
  (deckAction s 0).desc (cover d) fun l ↦
    congrArg (fun t ↦ t.hom.left) (cover_invariant s l)

theorem boundary_proj : (deckAction s 0).map ≫ boundary s = cover d :=
  Action.map_desc _ _ _

theorem boundary_base (y : d.E) : (boundary s).hom.left.base y = ULift.up y := by
  obtain ⟨x,rfl⟩ := (deckAction s 0).onto y
  exact (congrArg (fun t ↦ t.hom.left.base x) (boundary_proj s)).trans (cover_base d x)

theorem boundary_stalk (y : (deckAction s 0).obj.obj.left) :
    IsIso ((boundary s).hom.left.stalkMap y) := by
  obtain ⟨x,rfl⟩ := (deckAction s 0).onto y
  let f := (deckAction s 0).map.hom.left
  let g := (boundary s).hom.left
  have he : f ≫ g = (cover d).hom.left := congrArg (fun t ↦ t.hom.left) (boundary_proj s)
  have ha : IsIso (f.stalkMap x) := (deckAction s 0).toPresentation.π_stalk _
  have hb : IsIso (g.stalkMap (f.base x) ≫ f.stalkMap x) := by
    have hc : IsIso ((f ≫ g).stalkMap x) := by rw [he]; exact cover_stalk d x
    rw [stalkMap_comp] at hc
    exact hc
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ ha hb

/-- The analytic boundary map of the wall quotient is an isomorphism. -/
instance boundary_iso : IsIso (boundary s) := by
  let f := (boundary s).hom.left
  have h : IsHomeomorph f.base := by
    change IsHomeomorph (show d.E → ULift.{0} d.E from f.base)
    rw [show (show d.E → ULift.{0} d.E from f.base) = Homeomorph.ulift.symm from funext (boundary_base s)]
    exact Homeomorph.ulift.symm.isHomeomorph
  have hi := IsOpenImmersion.of_stalk_iso f h.isOpenEmbedding (stalk_iso := boundary_stalk s)
  have he : Epi f.base := (TopCat.epi_iff_surjective _).mpr h.surjective
  have hh : IsIso ((Over.forget _).map (boundary s).hom) := IsOpenImmersion.to_iso f
  have hb : IsIso (boundary s).hom := isIso_of_reflects_iso _ (Over.forget _)
  exact (ObjectProperty.isIso_hom_iff _).mp hb

/-- The isomorphism between the reduced wall quotient and the elliptic curve. -/
def identification : elliptic d ≅ (deckTower s).quotient.obj 0 :=
  (asIso (boundary s)).symm

theorem identification_base (x : (formalPlane.obj 0).obj.left) :
    ((deckTower s).projection.app 0).hom.left.base x =
      (identification s).hom.hom.left.base (ULift.up (d.proj (axis 0 x))) := by
  let y := ((deckTower s).projection.app 0).hom.left.base x
  exact (congrArg (fun f ↦ f.hom.left.base y) (identification s).inv_hom_id).symm.trans
    (congrArg (identification s).hom.hom.left.base (boundary_base s y))

end FormalNeighborhoods.Quotient
