module

public import FormalNeighborhoods.Cylinder.Model.Basic

/-!
# Local models of the stalk tower

A model identifies the stalks over one boundary point with finite quotients of ambient
holomorphic germs by powers of the normal parameter. Open immersions allow these models to be
transferred between towers.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}

open LocallyRingedSpace

/-- A common presentation of all the local Artinian thickenings at one point.
Only the transverse direction is truncated. -/
structure Model (D : Diagram) (x : stage D 0) (z : ℂ) where
  proj : ∀ m, O z →+* Fiber D x m
  surj : ∀ m, Function.Surjective (proj m)
  ker : ∀ m a, proj m a = 0 ↔ transverse z ^ (m+1) ∣ a
  compat : ∀ {i j : ℕ} (h : i ≤ j) a, cutTo D x h (proj j a) = proj i a

/-- The local stalk model given by the standard formal plane. -/
def axisModel (x : stage formalPlane 0) : Model formalPlane x (Quotient.axis 0 x) where
  proj m := pull (embed m) (x := point formalPlane x m)
    ((embed_base m _).trans (congrArg (fun w : ℂ ↦ (w,(0:ℂ))) (Quotient.axis_natural _ x)))
  surj m := (embed_fiber m _).1
  ker m := (embed_fiber m _).2
  compat {i j} h a := by
    refine DFunLike.congr_fun (f := (cutTo formalPlane x h).comp _) ?_ a
    unfold cutTo
    rw [pull_comp]
    congr 1
    exact embed_natural h

namespace Model
variable {x : stage D 0} {z : ℂ}

/-- Restrict a stalk model along a levelwise open immersion. -/
def along (f : D ⟶ E) (ho : ∀ i, IsOpenImmersion (component f i))
    (M : Model E ((component f 0).base x) z) : Model D x z where
  proj m := (localPull f x m).comp (M.proj m)
  surj m := (localPull_bijective f x m (ho m)).surjective.comp (M.surj m)
  ker m a := by
    rw [RingHom.comp_apply,← map_zero (localPull f x m),
      (localPull_bijective f x m (ho m)).injective.eq_iff,M.ker]
  compat {i j} h a := by
    exact (DFunLike.congr_fun (localPull_natural f x h) (M.proj j a)).trans
      (congrArg (localPull f x i) (M.compat h a))

/-- Transfer a stalk model to the image under a levelwise open immersion. -/
def back (f : D ⟶ E) (ho : ∀ i, IsOpenImmersion (component f i))
    (M : Model D x z) : Model E ((component f 0).base x) z :=
  let e m := RingEquiv.ofBijective (localPull f x m) (localPull_bijective f x m (ho m))
  { proj := fun m ↦ (e m).symm.toRingHom.comp (M.proj m)
    surj := fun m ↦ (e m).symm.surjective.comp (M.surj m)
    ker := fun m a ↦ by
      change (e m).symm _ = 0 ↔ _
      rw [← map_zero (e m).symm,(e m).symm.injective.eq_iff,M.ker]
    compat := fun {i j} h a ↦ by
      apply (e i).injective
      change localPull f x i (cutTo E _ h ((e j).symm (M.proj j a))) = (e i) ((e i).symm _)
      rw [(e i).apply_symm_apply]
      refine (DFunLike.congr_fun (localPull_natural f x h).symm _).trans ?_
      change cutTo D x h ((e j) ((e j).symm (M.proj j a))) = M.proj i a
      rw [(e j).apply_symm_apply,M.compat] }

/-- Every boundary point of a smooth formal surface admits a local stalk model. -/
theorem exists_model (hD : IsSmoothFormalSurface D) (x : stage D 0) :
    ∃ z, Nonempty (Model D x z) := by
  obtain ⟨U,f,g,⟨y,rfl⟩,h⟩ := hD.2 x
  exact ⟨_,⟨back f (fun m ↦ (h m).2.1) (along g (fun m ↦ (h m).2.2)
    (axisModel ((component g 0).base y)))⟩⟩

end Model
end FormalNeighborhoods.CylinderCover
