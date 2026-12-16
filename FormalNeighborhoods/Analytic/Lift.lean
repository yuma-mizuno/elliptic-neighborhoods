module

public import FormalNeighborhoods.Analytic.Read

/-! A map into the cylinder cover is rigid once its base map and projection are fixed. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


open AlgebraicGeometry

private theorem cancel_stalkwise {X Y Z : LocallyRingedSpace.{0}} {u v : X ⟶ Y} {q : Y ⟶ Z}
    (hq : ∀ y, IsIso (q.stalkMap y)) (eb : u.base = v.base) (ep : u ≫ q = v ≫ q) :
    u = v := by
  apply LocallyRingedSpace.Hom.ext'
  suffices hh : u.toShHom = v.toShHom from congrArg (·.hom) hh
  refine SheafedSpace.hom_stalk_ext _ _ eb ?_
  intro x
  have he : u.base x = v.base x := by rw [eb]
  have e := LocallyRingedSpace.stalkMap_congr_hom _ _ ep x
  rw [LocallyRingedSpace.stalkMap_comp, LocallyRingedSpace.stalkMap_comp] at e
  have := hq (u.base x)
  apply (cancel_epi (q.stalkMap (u.base x))).mp
  refine e.trans ?_
  have h (a b : Y) (hab : a = b) :
      Z.presheaf.stalkSpecializes (specializes_of_eq (congrArg q.base hab).symm) ≫ q.stalkMap b =
      q.stalkMap a ≫ (Y.presheaf.stalkCongr (show Inseparable a b by rw [hab])).hom := by
    subst b
    simp [TopCat.Presheaf.stalkCongr]
  exact (Category.assoc (Z.presheaf.stalkSpecializes (specializes_of_eq (congrArg q.base he).symm)) (q.stalkMap (v.base x)) (v.stalkMap x)).symm.trans
    ((congrArg (· ≫ v.stalkMap x) (h _ _ he)).trans (Category.assoc _ _ _))

/-- A morphism into a cylinder cover is determined by its map on the reduced axis and its composite
with the covering projection. -/
theorem Cylinder.lift_unique (Q : Cylinder d Y) {u v : formalPlane ⟶ formalPlane}
    (eb : ∀ m (x : (formalPlane.obj m).obj.left),
      ((u.app m).hom.left.base x).down.val.1 = ((v.app m).hom.left.base x).down.val.1)
    (ep : u ≫ Q.p = v ≫ Q.p) : u = v := by
  apply NatTrans.ext
  funext m
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply cancel_stalkwise (Q.localIso m).2 _ (congrArg (fun f ↦ (f.app m).hom.left) ep)
  ext x : 1
  apply ULift.ext
  apply Subtype.ext
  refine Prod.ext (eb m x) ?_
  exact ((Analytic.on_axis m _).mp ((u.app m).hom.left.base x).down.property).trans
    ((Analytic.on_axis m _).mp ((v.app m).hom.left.base x).down.property).symm

end FormalNeighborhoods
