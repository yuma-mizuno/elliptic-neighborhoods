module

public import FormalNeighborhoods.Cylinder.Period

/-!
# First-period invariance of the cylinder cover

The stalk maps of the cylinder cover depend on the base through its exponential coordinate. The
translation by one therefore preserves the maps at each order and on the full tower.
-/

public section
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

theorem exp_pull (z : ℂ) :
    pull (locallyRingedSpaceHom expPlane exp_md) (x := (z,(0:ℂ)))
      (y := (q z,(0:ℂ))) rfl = (expEquiv z).toRingHom := by
  apply RingHom.ext
  intro u
  change ((locallyRingedSpaceHom expPlane exp_md).stalkMap (z,(0:ℂ))).hom u = _
  erw [stalkMap_locallyRingedSpaceHom_apply,← stalkPullback_eq_stalkPrecomp]
  rfl

variable {C : Coordinates e} {hD : IsSmoothFormalSurface D}
theorem StageMap.at_exp (S : StageMap C hD m) (x : stage formalPlane m) {w : ℂ}
    (hw : q (axis m x) = w) :
    S.f.hom.left.base x = point D (base e w) m := by
  subst w
  exact S.hb x

theorem StageMap.read_exp (S : StageMap C hD m) (x : stage formalPlane m) {w : ℂ}
    (hw : q (axis m x) = w) (hn : w ≠ 0) (u : O w) :
    pull S.f.hom.left (S.at_exp x hw) ((C.atLevel hD hn m).map u) =
    pull (forgetPeriod m) ((forget_base x).trans (congrArg (fun z : ℂ ↦ (z,(0:ℂ))) hw)) u := by
  subst w
  let z := axis m x
  have he := S.pull_eq x z rfl (expEquiv z u)
  rw [C.map_exp] at he
  refine he.trans ?_
  have h := pull_comp (embed m) (locallyRingedSpaceHom expPlane exp_md)
    (embed_base m x) (y := (z,(0:ℂ))) (z := (q z,(0:ℂ))) rfl
  rw [exp_pull] at h
  exact DFunLike.congr_fun h u

/-- The map of a single thickening is invariant under the deck map with unit base translation and
unchanged normal coordinate. -/
theorem StageMap.invariant (S : StageMap C hD m) {a : formalPlane ⟶ formalPlane}
    (ha : HasCoordinates a (Series.base + 1) PowerSeries.X) :
    a.app m ≫ S.f = S.f := by
  let f := component a m
  have he (x : stage formalPlane m) : q (axis m (f.base x)) = q (axis m x) :=
    (congrArg q (shift_axis ha m x)).trans (q_add _)
  have hf x : (f ≫ S.f.hom.left).base x = projBase e m x := S.at_exp _ (he x)
  apply cas_ext
  apply hom_ext_to hf S.hb
  intro x
  apply RingHom.ext
  intro b
  let z := axis m x
  obtain ⟨u,rfl⟩ := C.onto hD z m b
  obtain ⟨v,rfl⟩ := (expEquiv z).surjective u
  have hn : q z ≠ 0 := qParam_ne_zero z
  have ht := pull_comp f S.f.hom.left (x := x) rfl (S.at_exp _ (he x))
  rw [C.map_exp]
  refine (DFunLike.congr_fun ht.symm _).trans ?_
  change pull f (x := x) rfl _ = _
  refine (congrArg (pull f (x := x) rfl) (S.read_exp _ (he x) hn v)).trans ?_
  refine Eq.trans ?_ (S.read_exp x rfl hn v).symm
  rw [← RingHom.comp_apply,pull_comp]
  exact DFunLike.congr_fun (by congr 1; exact forget_shift ha m) v

variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)
/-- The full cylinder cover is invariant under that first-period deck map. -/
theorem invariant {a : formalPlane ⟶ formalPlane}
    (ha : HasCoordinates a (Series.base + 1) PowerSeries.X) :
    a ≫ C.cover hD = C.cover hD := by
  apply NatTrans.ext
  exact funext fun m ↦ (C.stageMap hD m).invariant ha

end Coordinates
end FormalNeighborhoods.CylinderCover
