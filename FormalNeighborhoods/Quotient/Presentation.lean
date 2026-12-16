module

public import FormalNeighborhoods.Quotient.Invariant
public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent

/-! A free lattice action on a locally ringed space with prescribed topological
quotient. The sheaf on the quotient consists of invariant sections. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology
open PresheafedSpace.Hom
variable {X Y Z : LocallyRingedSpace.{0}} {B : TopCat.{0}}


/-- A locally homeomorphic lattice quotient map together with the action realizing its fibers as
lattice orbits. -/
structure Presentation (X : LocallyRingedSpace.{0}) (B : TopCat.{0}) where
  q : X.toTopCat ⟶ B
  act : Lattice → (X ⟶ X)
  zero : act 0 = 𝟙 X
  add : ∀ l k, act (l+k) = act l ≫ act k
  localHomeo : IsLocalHomeomorph q
  onto : Function.Surjective q
  invariant : ∀ l x, q ((act l).base x) = q x
  transitive : ∀ x y, q x = q y → ∃ l, (act l).base x = y
  free : ∀ l k x, (act l).base x = (act k).base x → l = k

namespace Presentation
variable (P : Presentation X B)

/-- The inverse image of a quotient open set in the original space. -/
abbrev upstairs (U : Opens B) : Opens X := (Opens.map P.q).obj U

theorem stable (U : Opens B) (l : Lattice) :
    P.upstairs U ≤ (Opens.map (P.act l).base).obj (P.upstairs U) := by
  intro x hx
  change P.q ((P.act l).base x) ∈ U
  rw [P.invariant]
  exact hx

/-- The structure sheaf of the original space pushed forward to the quotient base. -/
abbrev push : B.Sheaf CommRingCat.{0} :=
  (TopCat.Sheaf.pushforward _ P.q).obj X.toSheafedSpace.sheaf

/-- The induced action on the pushforward sheaf by a lattice element. -/
def action (l : Lattice) : P.push.obj ⟶ P.push.obj where
  app U := (P.act l).toHom.appLE (P.upstairs U.unop) _ (P.stable _ l)
  naturality U V i := by
    change X.presheaf.map ((Opens.map P.q).map i.unop).op ≫ _ =
      _ ≫ X.presheaf.map ((Opens.map P.q).map i.unop).op
    rw [map_appLE,appLE_map]

/-- The sheafed space on the quotient with the invariant sections as its structure sheaf. -/
def space : SheafedSpace CommRingCat.{0} where
  carrier := B
  presheaf := Fixed.presheaf P.action
  IsSheaf := Fixed.isSheaf P.action

/-- The quotient projection as a morphism of presheafed spaces. -/
def proj : X.toPresheafedSpace ⟶ P.space.toPresheafedSpace where
  base := P.q
  c := Fixed.inclusion P.action

theorem proj_invariant (l : Lattice) : (P.act l).toHom ≫ P.proj = P.proj := by
  refine PresheafedSpace.ext_of_app (by ext x; exact P.invariant l x) fun U ↦ ?_
  rw [PresheafedSpace.comp_c_app]
  apply CommRingCat.hom_ext
  ext s
  have hs := s.property l
  change ((P.act l).toHom.appLE (P.upstairs U) _ (P.stable U l)) s.val = s.val at hs
  rw [appLE_def] at hs
  exact hs

end Presentation
end FormalNeighborhoods.Quotient
