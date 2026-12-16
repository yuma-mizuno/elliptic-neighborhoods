module

public import FormalNeighborhoods.Cylinder.Tower.Map
public import FormalNeighborhoods.Quotient.Wall

/-!
# Translation and exponential on the formal plane

The unit translation acts on the additive formal plane. Its exponential base coordinate and the
unchanged normal coordinate identify the associated first-period invariance on each thickening.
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

variable {z t : ℂ} {m : ℕ} {x : stage D 0}

open Analytic closedAnalyticSubspace PowerSeries FormalNeighborhoods.Quotient

theorem q_add (z : ℂ) : q (z+1) = q z := by
  simp [q,qParam,mul_add,Complex.exp_add]

/-- The ambient unit translation fixing the transverse coordinate. -/
def shiftOne (p : Plane) := (p.1+1,p.2)
theorem shift_md : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω shiftOne := by
  apply contMDiff_iff_contDiff.mpr
  unfold shiftOne
  fun_prop

theorem exp_md : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω expPlane :=
  contMDiff_iff_contDiff.mpr (contDiff_iff_contDiffAt.mpr fun p ↦ (exp_an p).contDiffAt)

/-- The map from a formal-plane stage to ambient coordinates obtained by exponentiating its base. -/
def forgetPeriod (m : ℕ) := embed m ≫ locallyRingedSpaceHom expPlane exp_md

theorem shift_action {a : formalPlane ⟶ formalPlane}
    (ha : HasCoordinates a (Series.base + 1) PowerSeries.X) (m : ℕ) :
    component a m ≫ embed m = embed m ≫ locallyRingedSpaceHom shiftOne shift_md := by
  obtain ⟨hf,he,ea⟩ := ha m
  unfold component embed
  erw [ea,mapOver_left,← Category.assoc,lower_natural,Category.assoc,map_comp_ι,
    Category.assoc]
  apply congrArg (fun u ↦ lower (closedAnalyticSubspace (axisIdeal m)) ≫ u)
  apply ambient_congr
  · intro z
    apply (polynomialAt_represents m _ z).trans
    have e : jetAt (Prod.fst ∘ shiftOne) z = evaluateSeries z (Series.base + 1) := by
      change taylorSeries (fun _ : ℂ ↦ z+1) 0 = _
      rw [taylorSeries_const, Series.base,evaluateSeries,map_add,map_one,map_add,map_one,PowerSeries.map_C]
      rfl
    rw [e]
    exact .refl _
  · intro z
    apply (polynomialAt_represents m _ z).trans
    have e : jetAt (Prod.snd ∘ shiftOne) z = evaluateSeries z PowerSeries.X := by
      change taylorSeries (fun v : ℂ ↦ v) 0 = _
      rw [taylorSeries_id,evaluateSeries,PowerSeries.map_X]
    rw [e]
    exact .refl _

/-- The exponential-coordinate map is invariant under the unit translation. -/
theorem forget_shift {a : formalPlane ⟶ formalPlane}
    (ha : HasCoordinates a (Series.base + 1) PowerSeries.X) (m : ℕ) :
    component a m ≫ forgetPeriod m = forgetPeriod m := by
  have he : expPlane ∘ shiftOne = expPlane := funext fun p ↦ Prod.ext (q_add _) rfl
  unfold forgetPeriod
  rw [← Category.assoc,shift_action ha,Category.assoc,← locallyRingedSpaceHom_comp]
  congr 1
  exact congrArg (fun u : {f : Plane → Plane // ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f} ↦
    locallyRingedSpaceHom u.val u.property)
      (show (⟨expPlane ∘ shiftOne,exp_md.comp shift_md⟩ :
        {f : Plane → Plane // ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f}) =
        ⟨expPlane,exp_md⟩ from Subtype.ext he)

theorem forget_base (x : stage formalPlane m) :
    (forgetPeriod m).base x = (q (axis m x),(0:ℂ)) :=
  congrArg expPlane (embed_base m x)

theorem shift_axis {a : formalPlane ⟶ formalPlane}
    (ha : HasCoordinates a (Series.base + 1) PowerSeries.X) (m : ℕ) (x : stage formalPlane m) :
    axis m ((component a m).base x) = axis m x + 1 := by
  refine (ha.base_apply m x).trans ?_
  simp [Series.base]
  rfl

end FormalNeighborhoods.CylinderCover
