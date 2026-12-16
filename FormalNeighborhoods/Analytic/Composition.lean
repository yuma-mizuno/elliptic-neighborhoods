module

public import FormalNeighborhoods.Analytic.Morphism
public import FormalNeighborhoods.Formal.Chart.Calculus

/-! Composition and equality of coordinate morphisms on all thickenings. -/

public section
noncomputable section
namespace FormalNeighborhoods.HasCoordinates
open Analytic CategoryTheory Opposite AlgebraicGeometry PowerSeries TauCeti
open TauCeti.holomorphicStructureSheaf TauCeti.closedAnalyticSubspace
open scoped Manifold ContDiff

variable {f g : formalPlane ⟶ formalPlane} {Z V W T : Series}

/-- Two endomorphisms of the formal plane with the same coordinate series are equal. -/
theorem unique (hf : HasCoordinates f Z V) (hg : HasCoordinates g Z V) : f = g := by
  apply NatTrans.ext
  funext m
  apply ObjectProperty.hom_ext
  obtain ⟨_,_,ef⟩ := hf m
  obtain ⟨_,_,eg⟩ := hg m
  exact ef.trans eg.symm

theorem app_eq (hf : HasCoordinates f Z V)
    (ez : Entire Z) (ev : Entire V) (hv : coeff 0 V = 0) (m : ℕ) :
    (f.app m).hom = mapOver.{0} (planeMap_md m ez ev) (planeMap_le m ez ev hv) := by
  obtain ⟨_,_,ef⟩ := hf m
  exact ef

/-- The coordinate series of a composite are obtained by formal substitution. -/
theorem comp (hf : HasCoordinates f Z V) (hg : HasCoordinates g W T)
    (ez : Entire Z) (ev : Entire V) (hv : coeff 0 V = 0)
    (ew : Entire W) (et : Entire T) (ht : coeff 0 T = 0) :
    HasCoordinates (f ≫ g) (Series.pull Z V W) (Series.pull Z V T) := by
  intro m
  have ht' : coeff 0 (Series.pull Z V T) = 0 := by
    funext z
    rw [Series.coeff_zero_pull,ht]
    rfl
  refine ⟨planeMap_md m (ez.pull ev ew) (ez.pull ev et),
    planeMap_le m (ez.pull ev ew) (ez.pull ev et) ht', ?_⟩
  change (f.app m).hom ≫ (g.app m).hom = _
  rw [hf.app_eq ez ev hv, hg.app_eq ew et ht]
  apply Over.OverMorphism.ext
  erw [Over.comp_left,mapOver_left,mapOver_left,mapOver_left,← LocallyRingedSpace.uliftMap_comp]
  apply congrArg LocallyRingedSpace.uliftMap
  apply (cancel_mono (ι (axisIdeal m))).mp
  erw [Category.assoc,map_comp_ι,← Category.assoc,map_comp_ι,
    Category.assoc,← locallyRingedSpaceHom_comp,map_comp_ι]
  apply ambient_congr
  · intro z
    exact (represents_comp (analytic_polynomialAt m ez) (analytic_polynomialAt m ev)
      (polynomialAt_represents m Z) (polynomialAt_represents m V) hv ew le_rfl z).trans
      (polynomialAt_represents m _ z).symm
  · intro z
    exact (represents_comp (analytic_polynomialAt m ez) (analytic_polynomialAt m ev)
      (polynomialAt_represents m Z) (polynomialAt_represents m V) hv et le_rfl z).trans
      (polynomialAt_represents m _ z).symm

/-- The coordinate series of the identity on the formal plane are the base coordinate and the
transverse variable. -/
theorem identity : HasCoordinates (𝟙 formalPlane) Series.base X := by
  intro m
  refine ⟨planeMap_md m Entire.base Entire.X, planeMap_le m Entire.base Entire.X coeff_zero_X, ?_⟩
  change 𝟙 (closedAnalyticSubspace.toOver.{0} (axisIdeal m)) = _
  rw [← inclusion_refl]
  apply Over.OverMorphism.ext
  erw [inclusion_left, mapOver_left]
  apply congrArg LocallyRingedSpace.uliftMap
  apply (cancel_mono (ι (axisIdeal m))).mp
  erw [map_comp_ι, map_comp_ι]
  apply ambient_congr
  · intro z
    refine JetEq.trans ?_ (polynomialAt_represents m Series.base z).symm
    have e : jetAt (Prod.fst ∘ (id : Plane → Plane)) z = evaluateSeries z Series.base := by
      change taylorSeries (fun _ : ℂ ↦ z) 0 = _
      rw [taylorSeries_const, Series.base, evaluateSeries, PowerSeries.map_C]
      rfl
    rw [e]
    exact .refl _
  · intro z
    refine JetEq.trans ?_ (polynomialAt_represents m X z).symm
    have e : jetAt (Prod.snd ∘ (id : Plane → Plane)) z = evaluateSeries z X := by
      change taylorSeries (fun v : ℂ ↦ v) 0 = _
      rw [taylorSeries_id, evaluateSeries, PowerSeries.map_X]
    rw [e]
    exact .refl _

end FormalNeighborhoods.HasCoordinates
