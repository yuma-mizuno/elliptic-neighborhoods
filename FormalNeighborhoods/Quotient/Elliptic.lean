module

public import FormalNeighborhoods.Quotient.Reduction
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.StalkPullback
public import FormalNeighborhoods.Quotient.Smooth

/-!
# The elliptic curve and its analytic cover

The quotient of the additive analytic line by the period lattice carries the elliptic curve's
analytic structure. The covering map is locally an isomorphism and is invariant under lattice
translations.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

open scoped Manifold ContDiff
open holomorphicStructureSheaf closedAnalyticSubspace
open LocallyRingedSpace

open Reduction ComplexAnalyticSpace

/-- The complex analytic elliptic curve of the given period lattice. -/
abbrev elliptic (d : Data) := ofManifold.{0} 𝓘(ℂ) d.E

/-- The analytic covering morphism from the reduced formal plane to the elliptic curve. -/
def cover (d : Data) : formalPlane.obj 0 ⟶ elliptic d :=
  reduce ≫ ofManifoldMap d.proj (proj_local d).contMDiff

theorem cover_base (d : Data) (x : (formalPlane.obj 0).obj.left) :
    (cover d).hom.left.base x = ULift.up (d.proj (axis 0 x)) := by
  change (ofManifoldMap.{0} d.proj (proj_local d).contMDiff).hom.left.base
    (reduce.hom.left.base x) = _
  rw [reduce_base,ofManifoldMap_hom_left]
  exact uliftMap_base_apply _ _

theorem proj_stalk (d : Data) (x : ℂ) :
    IsIso ((locallyRingedSpaceHom d.proj (proj_local d).contMDiff).stalkMap x) := by
  let hf := (proj_local d).contMDiff
  rw [ConcreteCategory.isIso_iff_bijective]
  have h : ⇑((locallyRingedSpaceHom d.proj hf).stalkMap x).hom =
      stalkPrecomp 𝓘(ℂ) ℂ d.proj hf x :=
    funext (stalkMap_locallyRingedSpaceHom_apply d.proj hf x)
  rw [h, ← stalkPullback_eq_stalkPrecomp]
  have he := proj_local d x
  refine stalkPullback_bijective _ (g := he.localInverse) ?_ he.localInverse_eventuallyEq_left
    he.localInverse_eventuallyEq_right
  filter_upwards [he.localInverse_open_source.mem_nhds he.localInverse_mem_source] with y hy
  exact he.contMDiffOn_localInverse.contMDiffAt (he.localInverse_open_source.mem_nhds hy)

theorem lifted_stalk {M N : LocallyRingedSpace.{0}} (f : M ⟶ N) (x : M) [IsIso (f.stalkMap x)] :
    IsIso ((uliftMap.{0} f).stalkMap (ULift.up x)) := by
  have key : IsIso (((uliftStalkIso.{0} N (f.base x)).hom ≫
      CommRingCat.uliftFunctor.{0}.map (f.stalkMap x)) ≫ (uliftStalkIso.{0} M x).inv) :=
    inferInstance
  exact ((Iso.eq_comp_inv _).mpr (uliftMap_stalkMap_comp_uliftStalkIso_hom.{0} f x)) ▸ key

/-- The elliptic covering map induces an isomorphism on each stalk. -/
theorem cover_stalk (d : Data) (x : (formalPlane.obj 0).obj.left) :
    IsIso ((cover d).hom.left.stalkMap x) := by
  let g := ofManifoldMap.{0} d.proj (proj_local d).contMDiff
  change IsIso ((reduce.hom.left ≫ g.hom.left).stalkMap x)
  rw [stalkMap_comp]
  have hi : IsIso reduce.hom.left := (Over.forget _).map_isIso reduce.hom
  have ha := IsOpenImmersion.stalk_iso reduce.hom.left x
  have hb : IsIso (g.hom.left.stalkMap (reduce.hom.left.base x)) := by
    rw [reduce_base]
    have := proj_stalk d (axis 0 x)
    rw [show g = ofManifoldMap.{0} d.proj (proj_local d).contMDiff from rfl, ofManifoldMap_hom_left]
    exact lifted_stalk (locallyRingedSpaceHom d.proj (proj_local d).contMDiff) (axis 0 x)
  exact ((@asIso _ _ _ _ _ hb) ≪≫ (@asIso _ _ _ _ _ ha)).isIso_hom

/-- The analytic lattice translation of the additive covering line. -/
def translation (a : ℂ) : ofManifold.{0} 𝓘(ℂ) ℂ ⟶ ofManifold 𝓘(ℂ) ℂ :=
  ofManifoldMap (fun x ↦ x+a)
    (contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const))

theorem translation_base (a z : ℂ) :
    (translation a).hom.left.base (ULift.up z) = ULift.up (z+a) := by
  rw [translation,ofManifoldMap_hom_left]
  exact uliftMap_base_apply _ _

variable {d : Data} {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)

theorem cover_invariant (l : Lattice) : (s.deckLift l).app 0 ≫ cover d = cover d := by
  let a := (l.1 : ℂ) + l.2 * d.τ
  let f := (s.deckLift l).app 0
  have h₁ : inv reduce ≫ f ≫ reduce ≫ translation (-a) = 𝟙 _ := by
    apply Analytic.boundary_end_id
    intro x
    let y := (inv reduce).hom.left.base x
    have e : ULift.up (axis 0 y) = x := (reduce_base y).symm.trans
      (congrArg (fun t ↦ t.hom.left.base x) (IsIso.inv_hom_id reduce))
    change (translation (-a)).hom.left.base (reduce.hom.left.base (f.hom.left.base y)) = x
    rw [reduce_base,translation_base,deck_base]
    refine Eq.trans ?_ e
    exact congrArg ULift.up (by unfold Data.shift a; ring)
  have h₂ : translation (-a) ≫ translation a = 𝟙 _ := by
    apply Analytic.boundary_end_id
    rintro ⟨z⟩
    change (translation a).hom.left.base ((translation (-a)).hom.left.base (ULift.up z)) = _
    rw [translation_base,translation_base,neg_add_cancel_right]
  have he : f ≫ reduce = reduce ≫ translation a := by
    have eq := congrArg (fun t ↦ reduce ≫ t ≫ translation a) h₁
    simpa [Category.assoc,h₂] using eq
  unfold cover
  rw [← Category.assoc,he,Category.assoc,translation,← ofManifoldMap_comp]
  have h3 : d.proj ∘ (fun z ↦ z+a) = d.proj := by
    funext z
    simpa [Data.shift,a,add_assoc] using proj_shift d l z
  congr 1
  exact (by congr 1)

end FormalNeighborhoods.Quotient
