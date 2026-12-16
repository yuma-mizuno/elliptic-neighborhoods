module

public import FormalNeighborhoods.Quotient.Axis

/-!
# Lattice action on the standard tower

The wall deck transformations define a lattice action on the formal plane. At every order the
induced action on points is the lattice translation on the additive axis.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

variable {d : Data} {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)

theorem deck_base (l : Lattice) (m : ℕ) (x : (formalPlane.obj m).obj.left) :
    axis m (((s.deckLift l).app m).hom.left.base x) = d.shift l (axis m x) := by
  obtain ⟨Z,V,hL,_⟩ := s.deckLift_spec l
  exact (hL.base_apply m x).trans (congrFun (s.deckLift_leading l hL).1 _)

/-- The stagewise analytic quotient action of the lattice on the standard wall tower. -/
def deckAction (m : ℕ) : Action (formalPlane.obj m) (TopCat.of d.E) where
  q := TopCat.ofHom ⟨d.proj ∘ axis m,(proj_local d).isLocalHomeomorph.continuous.comp (axis m).continuous⟩
  act l := ((s.deckLift l).app m).hom.left
  zero := by rw [s.deckLift_zero]; rfl
  add l k := by rw [s.deckLift_add]; rfl
  localHomeo := (proj_local d).isLocalHomeomorph.comp (axis m).isLocalHomeomorph
  onto y := by
    obtain ⟨z,rfl⟩ : ∃ z, d.proj z = y := Quotient.exists_rep y
    exact ⟨(axis m).symm z,rfl⟩
  invariant l x := (congrArg d.proj (deck_base s l m x)).trans (proj_shift d l _)
  transitive x y e := by
    obtain ⟨l,hl⟩ := exists_shift d (z := axis m x) (w := axis m y) e
    exact ⟨l,(axis m).injective ((deck_base s l m x).trans hl)⟩
  free l k x e := shift_injective d (axis m x) ((deck_base s l m x).symm.trans
    ((congrArg (axis m) e).trans (deck_base s k m x)))
  over l := Over.w ((s.deckLift l).app m).hom

/-- The compatible tower of quotient presentations for the standard wall action. -/
def deckTower : Tower formalPlane (TopCat.of d.E) where
  A := deckAction s
  deck := s.deckLift
  eq _ _ := rfl
  points u x := congrArg d.proj (axis_natural u x)

end FormalNeighborhoods.Quotient
