module

public import FormalNeighborhoods.Cylinder.Tower.StageMap

/-!
# The cylinder projection on the full tower

The projection maps of the separate thickenings commute with the tower maps. Together they cover
the marked elliptic boundary and are locally isomorphic on stalks at every order.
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
variable {e : Quotient.elliptic d ≅ D.obj 0}
namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)

open FormalNeighborhoods.Quotient

namespace StageMap
variable {C : Coordinates e} {hD : IsSmoothFormalSurface D} (S : StageMap C hD m)

theorem base_eq (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) :
    S.f.hom.left.base x = point D (base e (q z)) m := by
  subst z
  exact S.hb x

theorem pull_eq (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) (u : O z) :
    pull S.f.hom.left (S.base_eq x z h) (C.map hD z m u) = source m x z h u := by
  subst z
  exact (DFunLike.congr_fun (S.hp x) _).trans (C.projection_apply hD x _ rfl u)

theorem natural (R : StageMap C hD i) (T : StageMap C hD j) (h : i ≤ j) :
    formalPlane.map (homOfLE h) ≫ T.f = R.f ≫ D.map (homOfLE h) := by
  let p x := point D (base e (q (axis i x))) j
  let b := arrow formalPlane h
  have he x : axis j (b.base x) = axis i x := axis_natural (homOfLE h) x
  have hf x : (b ≫ T.f.hom.left).base x = p x := T.base_eq _ _ (he x)
  have hg x : (R.f.hom.left ≫ arrow D h).base x = p x :=
    (congrArg (arrow D h).base (R.hb x)).trans (point_arrow D _ h)
  apply cas_ext
  apply hom_ext_to hf hg
  intro x
  let z := axis i x
  apply RingHom.ext
  intro v
  obtain ⟨u,rfl⟩ := C.onto hD z j v
  have ea := pull_comp b T.f.hom.left (x := x) rfl (T.base_eq _ z (he x))
  have eb := pull_comp R.f.hom.left (arrow D h) (R.base_eq x z rfl) (point_arrow D _ h)
  rw [← ea,← eb,RingHom.comp_apply,RingHom.comp_apply,T.pull_eq _ _ (he x)]
  change _ = pull R.f.hom.left _ (cutTo D _ h (C.map hD _ _ u))
  rw [C.map_cut,R.pull_eq _ _ rfl]
  unfold source
  rw [← RingHom.comp_apply,pull_comp]
  exact DFunLike.congr_fun (by congr 1; exact embed_natural h) u

end StageMap

/-- The map of the selected thickening determined by the cylinder coordinates. -/
def stageMap (m : ℕ) := Classical.choice (C.exists_stage hD m)

/-- The morphism from the formal-plane tower to the marked formal surface determined by the cylinder
coordinates. -/
def cover : formalPlane ⟶ D where
  app m := (C.stageMap hD m).f
  naturality _ _ u := StageMap.natural _ _ (leOfHom u)

/-- At each order the cylinder cover is a local homeomorphism on points with isomorphisms on the
stalks. -/
theorem cover_local (m : ℕ) :
    IsLocalHomeomorph (component (C.cover hD) m).base ∧
      ∀ x, IsIso ((component (C.cover hD) m).stalkMap x) := by
  let S := C.stageMap hD m
  constructor
  · have hb : ⇑(component (C.cover hD) m).base = projBase e m := funext S.hb
    rw [hb]
    exact projBase_local hD e m
  · intro x
    apply pull_iso S.f.hom.left (S.hb x)
    rw [S.hp]
    exact C.projection_bij hD _ _ _

theorem cover_zero (x : stage formalPlane 0) :
    (component (C.cover hD) 0).base x = e.hom.hom.left.base (ULift.up (d.proj (axis 0 x))) := by
  refine ((C.stageMap hD 0).hb x).trans ((projBase_apply _ _ _).trans ?_)
  have hid : arrow D (Nat.zero_le 0) = 𝟙 _ :=
    congrArg (fun u ↦ u.hom.left) (D.map_id 0)
  unfold point
  rw [hid]
  rfl

end Coordinates
end FormalNeighborhoods.CylinderCover
