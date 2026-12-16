module

public import FormalNeighborhoods.Cylinder.Projection
public import FormalNeighborhoods.Cylinder.Deck.Action

/-!
# The cylinder projection at one order

The base map and stalk projections give a morphism for each thickening. Each stage map is
locally a homeomorphism on points and induces isomorphisms of the stalks.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable {z t : ℂ} {m : ℕ} {x : stage D 0}

theorem hom_ext_to {f g : X ⟶ Y} {p : X → Y} (hf : ∀ x, f.base x = p x)
    (hg : ∀ x, g.base x = p x) (h : ∀ x, pull f (hf x) = pull g (hg x)) : f = g := by
  apply LocallyRingedSpace.Hom.ext_of_base_pull (fun x ↦ (hf x).trans (hg x).symm)
  intro x
  suffices ∀ (y : Y) (e : g.base x = y) (d : f.base x = y), pull f d = pull g e →
      pull f (x := x) (d.trans e.symm) = pull g (x := x) rfl from this _ (hg x) (hf x) (h x)
  rintro _ rfl _ h
  exact h

theorem pull_iso (f : X ⟶ Y) {x : X} {y : Y} (h : f.base x = y)
    (hb : Function.Bijective (pull f h)) : IsIso (f.stalkMap x) := by
  subst y
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

variable {e : Quotient.elliptic d ≅ D.obj 0}
namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)

open FormalNeighborhoods.Quotient

theorem projBase_apply (e : elliptic d ≅ D.obj 0) (m : ℕ) (x : stage formalPlane m) :
    projBase e m x = point D (e.hom.hom.left.base (ULift.up (d.proj (axis m x)))) m := by
  rw [projBase,base,torus_q]

theorem projBase_local (hD : IsSmoothFormalSurface D) (e : elliptic d ≅ D.obj 0) (m : ℕ) :
    IsLocalHomeomorph (projBase e m) := by
  let f : d.E ≃ₜ stage D 0 := {
    toFun x := e.hom.hom.left.base (ULift.up x)
    invFun y := (e.inv.hom.left.base y).down
    left_inv x := congrArg (fun g ↦ (g.hom.left.base (ULift.up x)).down) e.hom_inv_id
    right_inv y := congrArg (fun g ↦ g.hom.left.base y) e.inv_hom_id
    continuous_toFun := e.hom.hom.left.base.hom.continuous.comp continuous_uliftUp
    continuous_invFun := continuous_uliftDown.comp e.inv.hom.left.base.hom.continuous }
  rw [show projBase e m = (fun x ↦ point D x m) ∘ f ∘ d.proj ∘ axis m from funext (projBase_apply e m)]
  exact (hD.1 m).isOpenEmbedding.isLocalHomeomorph.comp (f.isLocalHomeomorph.comp
    ((proj_local d).isLocalHomeomorph.comp (axis m).isLocalHomeomorph))

/-- A cylinder projection at one thickening with its specified base map and action on stalks. -/
structure StageMap (C : Coordinates e) (hD : IsSmoothFormalSurface D) (m : ℕ) where
  f : formalPlane.obj m ⟶ D.obj m
  hb : ∀ x, f.hom.left.base x = projBase e m x
  hp : ∀ x, pull f.hom.left (hb x) = C.projection hD x (axis m x) rfl

/-- Cylinder coordinates produce a projection at the requested thickening order. -/
theorem exists_stage (m : ℕ) : Nonempty (StageMap C hD m) := by
  obtain ⟨f,hb,hp⟩ := exists_analytic_map_of_stalk_family
    (U := formalPlane.obj m) (V := D.obj m) (projBase_local hD e m).continuous
    (fun x ↦ C.projection hD x (axis m x) rfl)
    (fun x ↦ IsLocalHom.of_surjective _ (C.projection_bij hD x _ rfl).surjective)
    (fun x ↦ C.projection_const hD x _ rfl) (C.projection_reg hD m)
  exact ⟨⟨f,hb,hp⟩⟩

end Coordinates
end FormalNeighborhoods.CylinderCover
