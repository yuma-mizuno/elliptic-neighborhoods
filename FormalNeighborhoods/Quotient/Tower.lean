module

public import FormalNeighborhoods.Quotient.Analytic

/-!
# Quotients of towers of thickenings

Compatible lattice presentations at all orders produce a quotient tower with the same base at
every stage. An invariant morphism of the original tower factors uniquely through this quotient.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}


/-- A collection of analytic lattice quotient actions compatible with the transition maps of a
thickening tower. -/
structure Tower (F : ℕ ⥤ ComplexAnalyticSpace.{0}) (B : TopCat.{0}) where
  A : ∀ i, Action (F.obj i) B
  deck : Lattice → (F ⟶ F)
  eq : ∀ l i, (A i).act l = ((deck l).app i).hom.left
  points : ∀ {i j} (u : i ⟶ j) x, (A j).q ((F.map u).hom.left.base x) = (A i).q x

namespace Tower
variable {F : ℕ ⥤ ComplexAnalyticSpace.{0}} (T : Tower F B)

theorem invariant (l : Lattice) (i : ℕ) :
    (T.deck l).app i ≫ (T.A i).map = (T.A i).map := by
  apply cas_ext
  change ((T.deck l).app i).hom.left ≫ (T.A i).π = (T.A i).π
  rw [← T.eq]
  exact (T.A i).toPresentation.π_invariant l

/-- The transition morphism between two stages of the quotient tower descended from the original
transition. -/
def transition {i j : ℕ} (u : i ⟶ j) : (T.A i).obj ⟶ (T.A j).obj :=
  (T.A i).desc (F.map u ≫ (T.A j).map) (by
    intro l
    rw [T.eq]
    have h : (T.deck l).app i ≫ F.map u ≫ (T.A j).map = F.map u ≫ (T.A j).map := by
      rw [← Category.assoc, ← (T.deck l).naturality u, Category.assoc, T.invariant]
    exact congrArg (fun v ↦ v.hom.left) h)

@[reassoc (attr := simp)]
theorem map_transition {i j : ℕ} (u : i ⟶ j) :
    (T.A i).map ≫ T.transition u = F.map u ≫ (T.A j).map := Action.map_desc _ _ _

/-- The analytic tower of the stagewise lattice quotients. -/
def quotient : ℕ ⥤ ComplexAnalyticSpace.{0} where
  obj i := (T.A i).obj
  map u := T.transition u
  map_id i := by apply (cancel_epi (T.A i).map).mp; simp
  map_comp {i j k} u v := by
    apply (cancel_epi (T.A i).map).mp
    rw [T.map_transition, F.map_comp, T.map_transition_assoc,T.map_transition,Category.assoc]

/-- The natural projection from the original tower to its lattice quotient. -/
def projection : F ⟶ T.quotient where
  app i := (T.A i).map
  naturality _ _ u := (T.map_transition u).symm

theorem projection_invariant (l : Lattice) : T.deck l ≫ T.projection = T.projection :=
  NatTrans.ext (funext (T.invariant l))

/-- An invariant morphism of towers factors uniquely through the quotient projection. -/
theorem descent (G : ℕ ⥤ ComplexAnalyticSpace.{0}) (f : F ⟶ G)
    (hf : ∀ l, T.deck l ≫ f = f) : ∃! g : T.quotient ⟶ G, T.projection ≫ g = f := by
  let g (i : ℕ) := (T.A i).desc (f.app i) (by
    intro l
    rw [T.eq]
    exact congrArg (fun v ↦ (v.app i).hom.left) (hf l))
  have hg (i : ℕ) : (T.A i).map ≫ g i = f.app i := Action.map_desc _ _ _
  have hn {i j : ℕ} (u : i ⟶ j) : T.transition u ≫ g j = g i ≫ G.map u := by
    apply (cancel_epi (T.A i).map).mp
    rw [T.map_transition_assoc, hg, ← Category.assoc, hg, f.naturality]
  refine ⟨⟨g,fun _ _ u ↦ hn u⟩, NatTrans.ext (funext hg),fun k he ↦ ?_⟩
  apply NatTrans.ext
  funext i
  exact (cancel_epi (T.A i).map).mp ((NatTrans.congr_app he i).trans (hg i).symm)

theorem base_id {i j : ℕ} (u : i ⟶ j) (x : B) : (T.transition u).hom.left.base x = x := by
  obtain ⟨z,rfl⟩ := (T.A i).onto x
  exact (congrArg (fun v ↦ v.hom.left.base z) (T.map_transition u)).trans (T.points u z)

theorem homeo {i j : ℕ} (u : i ⟶ j) :
    IsHomeomorph (T.quotient.map u).hom.left.base := by
  change IsHomeomorph (show B → B from (T.transition u).hom.left.base)
  rw [show (show B → B from (T.transition u).hom.left.base) = id from funext (T.base_id u)]
  exact (Homeomorph.refl B).isHomeomorph

end Tower
end FormalNeighborhoods.Quotient
