module

public import FormalNeighborhoods.Quotient.Axis

/-!
# Reduction of the ambient thickening at order zero

The zero section and the horizontal projection identify the space cut out by the first power of
the normal variable with the analytic line.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Quotient
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Topology TauCeti
variable {X Y Z : ComplexAnalyticSpace.{0}} {B : TopCat.{0}}

open scoped Manifold ContDiff
open holomorphicStructureSheaf closedAnalyticSubspace
open LocallyRingedSpace

namespace Reduction

/-- The zero ideal on the additive line, defining the full reduced line as an analytic subspace. -/
abbrev origin : Ideal ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.obj (op ⊤)) := ⊥
/-- The additive complex line as a locally ringed space. -/
abbrev line := locallyRingedSpace 𝓘(ℂ) ℂ
/-- The closed analytic subspace cut out by the first power of the transverse coordinate. -/
abbrev zeroAxis := closedAnalyticSubspace (axisIdeal 0)
/-- The embedding of the additive line in the ambient plane with transverse coordinate zero. -/
abbrev embed (z : ℂ) : Plane := (z,0)

theorem md_embed : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Plane) ω embed :=
  contMDiff_iff_contDiff.mpr (contDiff_id.prodMk contDiff_const)

theorem md_fst : ContMDiff 𝓘(ℂ,Plane) 𝓘(ℂ) ω (Prod.fst : Plane → ℂ) :=
  contMDiff_iff_contDiff.mpr contDiff_fst

theorem vanishes : (axisIdeal 0).map (precompTop 𝓘(ℂ) ℂ embed md_embed) ≤ origin := by
  rw [axisIdeal,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
  apply Ideal.mem_bot.mpr
  rw [pow_one]
  apply holomorphicStructureSheaf.ext
  intro x
  erw [precompTop_apply,ofAnalyticOnNhd_apply,holomorphicStructureSheaf.zero_apply]

/-- The closed subspace inclusion for the zero ideal on the line is an isomorphism. -/
instance origin_iso : IsIso (ι origin) := by
  have : Epi (ι origin).base := by
    rw [TopCat.epi_iff_surjective]
    intro x
    exact ⟨⟨x,by rw [origin,zeroLocus_bot]; trivial⟩,ι_base_apply _ _⟩
  exact IsOpenImmersion.to_iso _

/-- Projection from the order-zero axis to the additive line. -/
def out : zeroAxis ⟶ line := ι (axisIdeal 0) ≫ locallyRingedSpaceHom _ md_fst

/-- The additive line mapped into the order-zero axis by the zero section. -/
def back : line ⟶ zeroAxis := inv (ι origin) ≫ closedAnalyticSubspace.map md_embed vanishes

theorem back_ι : back ≫ ι (axisIdeal 0) = locallyRingedSpaceHom _ md_embed := by
  rw [back,Category.assoc,map_comp_ι,IsIso.inv_hom_id_assoc]

theorem back_out : back ≫ out = 𝟙 line := by
  rw [out,← Category.assoc,back_ι,← locallyRingedSpaceHom_comp]
  exact locallyRingedSpaceHom_id

theorem out_back : out ≫ back = 𝟙 zeroAxis := by
  apply (cancel_mono (ι (axisIdeal 0))).mp
  rw [Category.assoc,back_ι,out,Category.assoc,← locallyRingedSpaceHom_comp,Category.id_comp]
  refine (Analytic.ambient_congr (m := 0) (md_embed.comp md_fst) contMDiff_id ?_ ?_).trans ?_
  · intro z k hk
    have : k = 0 := by omega
    subst k
    rw [Analytic.jetAt_zero,Analytic.jetAt_zero]
    rfl
  · intro z k hk
    have : k = 0 := by omega
    subst k
    rw [Analytic.jetAt_zero,Analytic.jetAt_zero]
    rfl
  · rw [locallyRingedSpaceHom_id, Category.comp_id]

/-- The projection from the order-zero axis to the additive line is an isomorphism. -/
instance out_iso : IsIso out := ⟨back,out_back,back_out⟩

theorem over : uliftMap.{0} out ≫ (holomorphicStructureSheaf.toOver.{0} 𝓘(ℂ) ℂ).hom =
    (closedAnalyticSubspace.toOver.{0} (axisIdeal 0)).hom := by
  rw [holomorphicStructureSheaf.toOver_hom,closedAnalyticSubspace.toOver_hom]
  apply uliftMap_comp_toΓSpec_comp_locallyRingedSpaceMap out
    (CommRingCat.ofHom (closedAnalyticSubspace.constRingHom (axisIdeal 0)))
    (CommRingCat.ofHom (algebraMap ℂ ((holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.obj (op ⊤))))
  ext c
  exact (ConcreteCategory.congr_arg ((ι (axisIdeal 0)).c.app (op ⊤))
    (locallyRingedSpaceHom_c_app_top_algebraMap _ md_fst c)).trans
    (closedAnalyticSubspace.constRingHom_apply _ c).symm

/-- The analytic identification of the order-zero thickening with the additive line. -/
def reduce : formalPlane.obj 0 ⟶ ComplexAnalyticSpace.ofManifold 𝓘(ℂ) ℂ :=
  ObjectProperty.homMk (Over.homMk (uliftMap.{0} out) over)

theorem reduce_base (x : (formalPlane.obj 0).obj.left) :
    reduce.hom.left.base x = ULift.up (axis 0 x) := by
  exact (uliftMap_base_apply.{0} out x.down).trans
    (congrArg (fun p : Plane ↦ ULift.up p.fst) (ι_base_apply _ x.down))

/-- The axis reduction morphism is an isomorphism of analytic spaces. -/
instance reduce_iso : IsIso reduce := by
  have : IsIso ((Over.forget _).map reduce.hom) := by
    change IsIso (uliftMap.{0} out)
    refine ⟨uliftMap.{0} back,?_,?_⟩
    · rw [← uliftMap_comp, out_back, uliftMap_id]
    · rw [← uliftMap_comp, back_out, uliftMap_id]
  have : IsIso reduce.hom := isIso_of_reflects_iso _ (Over.forget _)
  exact (ObjectProperty.isIso_hom_iff _).mp this

end Reduction
end FormalNeighborhoods.Quotient
