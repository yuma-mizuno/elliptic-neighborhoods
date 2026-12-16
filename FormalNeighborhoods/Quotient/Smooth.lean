module

public import FormalNeighborhoods.Quotient.Deck

/-!
# Formal smoothness of the quotient tower

Open subsets on which the additive covering is injective give charts for the analytic quotient
through every thickening. These charts identify the quotient as a smooth formal surface.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

open ComplexAnalyticSpace

namespace Patch
variable (U : Opens ℂ)

/-- The open part of the specified thickening lying over the selected additive open set. -/
def domain (i : ℕ) : Opens (formalPlane.obj i).obj.left :=
  ⟨axis i ⁻¹' U, U.isOpen.preimage (axis i).continuous⟩

/-- The restriction of one formal-plane stage to the open part over the chosen base set. -/
abbrev space (i : ℕ) := (formalPlane.obj i).restrict (domain U i)
/-- The open immersion of the restricted stage into the whole stage. -/
abbrev incl (i : ℕ) : space U i ⟶ formalPlane.obj i :=
  (formalPlane.obj i).ofRestrict (domain U i)

theorem incl_base (i : ℕ) (x : (space U i).obj.left) : (incl U i).hom.left.base x = x.val := by
  rw [incl,ofRestrict_hom_left]
  rfl

/-- A transition map between the stages of the restricted formal-plane tower. -/
def change {i j : ℕ} (u : i ⟶ j) : space U i ⟶ space U j :=
  restrictLift (V := domain U j) (incl U i ≫ formalPlane.map u) (by
    rintro _ ⟨x,rfl⟩
    change axis j ((formalPlane.map u).hom.left.base ((incl U i).hom.left.base x)) ∈ U
    rw [incl_base,axis_natural]
    exact x.property)

@[reassoc (attr := simp)]
theorem change_incl {i j : ℕ} (u : i ⟶ j) :
    change U u ≫ incl U j = incl U i ≫ formalPlane.map u :=
  restrictLift_comp_ofRestrict _ _

theorem cancel {i : ℕ} {f g : X ⟶ space U i} (e : f ≫ incl U i = g ≫ incl U i) : f = g := by
  apply cas_ext
  apply (cancel_mono (incl U i).hom.left).mp
  exact congrArg (fun t ↦ t.hom.left) e

/-- The formal-plane tower restricted to the open sets lying over the selected subset of the
additive axis. -/
def diagram : ℕ ⥤ ComplexAnalyticSpace.{0} where
  obj := space U
  map u := change U u
  map_id i := cancel U (by rw [change_incl, formalPlane.map_id,Category.id_comp,Category.comp_id])
  map_comp u v := cancel U (by rw [change_incl,formalPlane.map_comp,Category.assoc,
    change_incl,change_incl_assoc])

/-- The inclusion of the entire restricted tower into the formal plane. -/
def inclusion : diagram U ⟶ formalPlane where
  app i := incl U i
  naturality _ _ u := change_incl U u

/-- Identification of the underlying space of the restricted stage with the chosen additive open
set. -/
def chart (i : ℕ) : (space U i).obj.left ≃ₜ U :=
  (axis i).subtype (p := fun x ↦ x ∈ domain U i) (q := fun z ↦ z ∈ U) (fun _ ↦ Iff.rfl)

theorem homeo {i j : ℕ} (u : i ⟶ j) : IsHomeomorph ((diagram U).map u).hom.left.base := by
  have he : ⇑(change U u).hom.left.base = ⇑((chart U i).trans (chart U j).symm) := by
    funext x
    apply (chart U j).injective
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext
    have e := congrArg (fun t ↦ t.hom.left.base x) (change_incl U u)
    change (incl U j).hom.left.base ((change U u).hom.left.base x) =
      (formalPlane.map u).hom.left.base ((incl U i).hom.left.base x) at e
    rw [incl_base, incl_base] at e
    exact (congrArg (axis j) e).trans (axis_natural u _)
  exact he.symm ▸ ((chart U i).trans (chart U j).symm).isHomeomorph

end Patch

variable {d : Data} {h : Walls d} {μ : ℝ} (s : HarmonicChart h μ)

/-- The standard wall quotient tower is a smooth formal surface. -/
theorem smooth : IsSmoothFormalSurface (deckTower s).quotient := by
  refine ⟨fun _ ↦ (deckTower s).homeo _,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ : ∃ z, d.proj z = x := Quotient.exists_rep x
  obtain ⟨V,hv,hz,hp⟩ := (proj_local d).isLocalHomeomorph.isLocallyInjective z
  let U : Opens ℂ := ⟨V,hv⟩
  refine ⟨Patch.diagram U, Patch.inclusion U ≫ (deckTower s).projection, Patch.inclusion U,
    ⟨(Patch.chart U 0).symm ⟨z,hz⟩,?_⟩,fun i ↦ ⟨Patch.homeo U _,?_,isOpenImmersion_ofRestrict _ _⟩⟩
  · change d.proj (axis 0 ((Patch.incl U 0).hom.left.base _)) = d.proj z
    rw [Patch.incl_base]
    exact congrArg (fun t : U ↦ d.proj t) ((Patch.chart U 0).apply_symm_apply ⟨z,hz⟩)
  · change LocallyRingedSpace.IsOpenImmersion ((Patch.incl U i).hom.left ≫ (deckAction s i).π)
    rw [Patch.incl,ofRestrict_hom_left]
    apply (deckAction s i).open_chart
    exact fun a ha b hb e ↦ (axis i).injective (hp ha hb e)

end FormalNeighborhoods.Quotient
