module

public import FormalNeighborhoods.Cylinder.Coordinates.Basic

/-!
# Complex constants in stalks

The structural map of a complex analytic space determines a complex scalar in each stalk. The
scalar is preserved by analytic pullback and by the projections among thickenings.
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


/-- Complex analytic spaces in the universe used by the thickening tower. -/
abbrev Space := ComplexAnalyticSpace.{0}
/-- The complex scalar ring in the universe of the analytic structure sheaf. -/
abbrev Scalars := CommRingCat.of (ULift.{0} ℂ)

/-- The map from complex constants to global holomorphic sections of a complex analytic space. -/
def globals (U : Space) : Scalars ⟶ Γ.obj (op U.obj.left) :=
  ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv U.obj.left (op Scalars)).symm U.obj.hom).unop

theorem globals_spec (U : Space) :
    U.obj.left.toΓSpec ≫ Spec.locallyRingedSpaceMap (globals U) = U.obj.hom :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv U.obj.left (op Scalars)).apply_symm_apply _

theorem globals_unique (U : Space) (v : Scalars ⟶ Γ.obj (op U.obj.left))
    (h : U.obj.left.toΓSpec ≫ Spec.locallyRingedSpaceMap v = U.obj.hom) : globals U = v := by
  apply Quiver.Hom.op_inj
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv U.obj.left (op Scalars)).injective
  exact (globals_spec U).trans h.symm

/-- The germ of a complex constant in the stalk at a point. -/
def constAt (U : Space) (x : U.obj.left) (c : ℂ) : R U.obj.left x :=
  U.obj.left.presheaf.germ ⊤ x trivial (globals U (ULift.up c))

theorem pull_const {U V : Space} (f : U ⟶ V) {x : U.obj.left} {y : V.obj.left}
    (h : f.hom.left.base x = y) (c : ℂ) :
    pull f.hom.left h (constAt V y c) = constAt U x c := by
  have he : globals V ≫ Γ.map f.hom.left.op = globals U :=
    Analytic.over_constants _ _ _ (by rw [globals_spec,globals_spec]; exact f.hom.w)
  erw [constAt,pull_germ f.hom.left h]
  exact congrArg (fun u ↦ U.obj.left.presheaf.germ ⊤ x trivial u)
    (ConcreteCategory.congr_hom he (ULift.up c))

theorem over_of_const {U V : Space} (f : U.obj.left ⟶ V.obj.left)
    (h : ∀ x c, pull f (x := x) rfl (constAt V _ c) = constAt U x c) :
    f ≫ V.obj.hom = U.obj.hom := by
  have he : globals V ≫ Γ.map f.op = globals U := by
    apply CommRingCat.hom_ext
    ext c
    apply TopCat.Presheaf.section_ext U.obj.left.sheaf ⊤
    intro x hx
    have hh := h x c.down
    erw [constAt,pull_germ f (x := x) rfl] at hh
    exact hh
  have hn : f ≫ V.obj.left.toΓSpec =
      U.obj.left.toΓSpec ≫ Spec.locallyRingedSpaceMap (Γ.map f.op) :=
    identityToΓSpec.naturality _
  erw [← globals_spec V,← globals_spec U,← Category.assoc,hn,Category.assoc,
    ← Spec.locallyRingedSpaceMap_comp,he]
  rfl

/-- A complex constant viewed in the indicated stalk of a thickening. -/
abbrev scalarAt (D : Diagram) (x : stage D 0) (m : ℕ) (c : ℂ) : Fiber D x m :=
  constAt (D.obj m) (point D x m) c

theorem cut_const (D : Diagram) (x : stage D 0) (h : i ≤ j) (c : ℂ) :
    cutTo D x h (scalarAt D x j c) = scalarAt D x i c :=
  pull_const (D.map (homOfLE h)) (point_arrow D x h) c

theorem localPull_const (f : D ⟶ E) (x : stage D 0) (m : ℕ) (c : ℂ) :
    localPull f x m (scalarAt E ((component f 0).base x) m c) = scalarAt D x m c :=
  pull_const (f.app m) (point_natural f x m) c

end FormalNeighborhoods.CylinderCover
