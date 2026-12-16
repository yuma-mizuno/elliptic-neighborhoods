module

public import FormalNeighborhoods.Cylinder.Regularity

/-!
# Stalk maps of the cylinder projection

The cylinder coordinates identify local rings of the marked neighborhood with those of the
formal plane. The stalk maps preserve complex constants and send regular families to regular
families.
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

/-- Restriction from ambient germs to the stalk of a formal-plane thickening. -/
abbrev source (m : ℕ) (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) :
    O z →+* R (stage formalPlane m) x :=
  pull (embed m) ((embed_base m x).trans (congrArg (fun u : ℂ ↦ (u,(0:ℂ))) h))

/-- The pullback on stalks of a cylinder cover at a given order and base point. -/
def projection {m : ℕ} (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) :
    R (stage D m) (point D (base e (q z)) m) →+* R (stage formalPlane m) x :=
  (C.map hD z m).liftOfSurjective (C.onto hD z m) ⟨source m x z h,by
    intro a ha
    exact ((embed_fiber m _).2 a).mpr ((C.kernel hD z m a).mp ha)⟩

theorem projection_apply (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) (a : O z) :
    C.projection hD x z h (C.map hD z m a) = source m x z h a :=
  RingHom.liftOfSurjective_comp_apply _ _ _ a

theorem projection_bij (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) :
    Function.Bijective (C.projection hD x z h) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    obtain ⟨a,rfl⟩ := C.onto hD z m b
    rw [C.projection_apply] at hb
    exact (C.kernel hD z m a).mpr (((embed_fiber m _).2 a).mp hb)
  · intro b
    obtain ⟨a,ha⟩ := (embed_fiber m (embed_base m x)).1 b
    subst z
    exact ⟨_,(C.projection_apply hD x _ rfl a).trans ha⟩

theorem projection_const (x : stage formalPlane m) (z : ℂ) (h : axis m x = z) (c : ℂ) :
    C.projection hD x z h (scalarAt D (base e (q z)) m c) =
      constAt (formalPlane.obj m) x c := by
  rw [← C.map_const hD,C.projection_apply]
  exact embed_const _ _ _

/-- The image of a point of the formal-plane thickening under the cylinder cover. -/
def projBase (e : Quotient.elliptic d ≅ D.obj 0) (m : ℕ) (x : stage formalPlane m) :=
  point D (base e (q (axis m x))) m

/-- Pullback by the cylinder projection preserves local regularity of families of germs. -/
theorem projection_reg (m : ℕ) (x : stage formalPlane m)
    (s : Family (stage D m) (projBase e m)) (hs : RegularAt (stage D m) s x) :
    RegularAt (stage formalPlane m) (p := id)
      (fun u ↦ C.projection hD u (axis m u) rfl (s u)) x := by
  have ht := (axis m).continuous.continuousAt (x := x)
  have hc : ContinuousAt (base e ∘ q ∘ axis m) x :=
    (base_cont e (show q (axis m x) ≠ 0 from qParam_ne_zero _)).comp (f := q ∘ axis m) (continuous_qParam.continuousAt.comp ht)
  obtain ⟨b,hb,eb⟩ := regular_lift hs (continuousAt_profile hc m)
    (show ContinuousAt (axisAt (axis m)) x from ht.prodMk_nhds continuousAt_const)
    (fun u ↦ C.map hD (axis m u) m) (fun _ hv ↦ C.reg_map hD ht hv m)
    (C.onto hD _ m (s x))
  apply (hb.pullback (p := id) (embed m) (embed_base m)).congr
  filter_upwards [eb] with u hu
  rw [← hu]
  exact (C.projection_apply hD u _ rfl (b u)).symm

end Coordinates
end FormalNeighborhoods.CylinderCover
