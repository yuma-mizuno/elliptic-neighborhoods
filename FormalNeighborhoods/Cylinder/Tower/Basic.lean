module

public import FormalNeighborhoods.Cylinder.Pull
public import FormalNeighborhoods.Quotient.Axis

/-!
# Stalks of the thickening tower

A boundary point determines compatible points at all orders and stalk restriction maps from
higher to lower thickenings. This notation also describes regular families pulled back to the
boundary.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff

/-- A tower of complex analytic thickenings indexed by the natural numbers. -/
abbrev Diagram := ℕ ⥤ ComplexAnalyticSpace.{0}

variable {D E F : Diagram} {i j k : ℕ}

/-- The underlying locally ringed space of the indicated tower stage. -/
abbrev stage (D : Diagram) (m : ℕ) := (D.obj m).obj.left

/-- The morphism of locally ringed spaces from a lower to a higher thickening. -/
abbrev arrow (D : Diagram) {i j : ℕ} (h : i ≤ j) : stage D i ⟶ stage D j :=
  (D.map (homOfLE h)).hom.left

/-- The image of a boundary point in the indicated stage of the tower. -/
abbrev point (D : Diagram) (x : stage D 0) (m : ℕ) : stage D m :=
  (arrow D (Nat.zero_le m)).base x

/-- The stalk of the indicated thickening at the image of the boundary point. -/
abbrev Fiber (D : Diagram) (x : stage D 0) (m : ℕ) := R (stage D m) (point D x m)

theorem arrow_trans (D : Diagram) (h : i ≤ j) (g : j ≤ k) :
    arrow D h ≫ arrow D g = arrow D (h.trans g) :=
  congrArg (fun u ↦ u.hom.left) (D.map_comp (homOfLE h) (homOfLE g)).symm

theorem point_arrow (D : Diagram) (x : stage D 0) (h : i ≤ j) :
    (arrow D h).base (point D x i) = point D x j :=
  congrArg (fun f ↦ f.base x) (arrow_trans D (Nat.zero_le i) h)

/-- The pullback from a higher-order stalk to a lower-order stalk above the same boundary point. -/
def cutTo (D : Diagram) (x : stage D 0) (h : i ≤ j) : Fiber D x j →+* Fiber D x i :=
  pull (arrow D h) (point_arrow D x h)

theorem cutTo_trans (D : Diagram) (x : stage D 0) (h : i ≤ j) (g : j ≤ k) :
    (cutTo D x h).comp (cutTo D x g) = cutTo D x (h.trans g) := by
  unfold cutTo
  rw [pull_comp]
  congr 1
  exact arrow_trans D h g

theorem cutTo_self (D : Diagram) (x : stage D 0) (i : ℕ) :
    cutTo D x (le_refl i) = RingHom.id _ := by
  rw [← pull_id (point D x i),cutTo]
  congr 1
  exact congrArg (fun f ↦ f.hom.left) (D.map_id i)

/-- The morphism of locally ringed spaces at a single stage of a map of towers. -/
abbrev component (f : D ⟶ E) (i : ℕ) := (f.app i).hom.left

theorem point_natural (f : D ⟶ E) (x : stage D 0) (m : ℕ) :
    (component f m).base (point D x m) = point E ((component f 0).base x) m :=
  congrArg (fun g ↦ g.hom.left.base x) (f.naturality (homOfLE (Nat.zero_le m)))

/-- The pullback on stalks induced by a morphism of towers. -/
def localPull (f : D ⟶ E) (x : stage D 0) (m : ℕ) :
    Fiber E ((component f 0).base x) m →+* Fiber D x m :=
  pull (component f m) (point_natural f x m)

theorem localPull_natural (f : D ⟶ E) (x : stage D 0) (h : i ≤ j) :
    (cutTo D x h).comp (localPull f x j) =
    (localPull f x i).comp (cutTo E ((component f 0).base x) h) :=
  pull_square _ _ _ _ (congrArg (fun g ↦ g.hom.left) (f.naturality (homOfLE h))) _ _ _ _

theorem localPull_bijective (f : D ⟶ E) (x : stage D 0) (m : ℕ)
    (h : LocallyRingedSpace.IsOpenImmersion (component f m)) :
    Function.Bijective (localPull f x m) :=
  pull_bijective _ _ (x := point D x m)

/-- The induced family of points in a fixed stage from a family on the reduced boundary. -/
abbrev profile (D : Diagram) (p : A → stage D 0) (i : ℕ) (z : A) := point D (p z) i

theorem continuousAt_profile {p : A → stage D 0} {z : A} (hp : ContinuousAt p z) (m : ℕ) :
    ContinuousAt (profile D p m) z :=
  (arrow D (Nat.zero_le m)).base.hom.continuous.continuousAt.comp hp

theorem regular_cut {p : A → stage D 0} {z : A} {s : ∀ t, Fiber D (p t) j}
    (hs : RegularAt (stage D j) (p := profile D p j) s z) (h : i ≤ j) :
    RegularAt (stage D i) (p := profile D p i) (fun u ↦ cutTo D (p u) h (s u)) z :=
  hs.pullback (arrow D h) (fun t ↦ point_arrow D (p t) h)

end FormalNeighborhoods.CylinderCover
