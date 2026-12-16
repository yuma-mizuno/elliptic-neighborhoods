module

public import FormalNeighborhoods.Cylinder.Scalar.Maps
public import Mathlib.RingTheory.Filtration
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Hyperplane

/-!
# Local coordinates in the ambient germ ring

The horizontal increment and the transverse coordinate generate the maximal ideal at an axis
point. Restriction to the axis detects divisibility by the transverse coordinate.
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
/-- The underlying filter germ at the axis point of an element of the ambient stalk. -/
abbrev toG (z : ℂ) := toFilterGerm 𝓘(ℂ, Plane) Plane (z,0) (𝓝 (z,0)) le_rfl
/-- The value of an ambient germ at the axis point. -/
abbrev ev (z : ℂ) := holomorphicStructureSheaf.eval 𝓘(ℂ, Plane) Plane (z,0)

theorem toG_const (z c : ℂ) : toG z (algebraMap ℂ (O z) c) = (fun _ : Plane ↦ c) :=
  toFilterGerm_algebraMap_stalk le_rfl c

theorem toG_horiz (z : ℂ) : toG z (horizontal z) = (Prod.fst : Plane → ℂ) :=
  toFilterGerm_germ (I := 𝓘(ℂ, Plane)) (X := Plane) (x := (z,0)) (U := ⊤) le_rfl trivial
    (ofAnalyticOnNhd (U := ⊤) Prod.fst (fun _ _ ↦ analyticAt_fst)) (Prod.fst : Plane → ℂ)
    (fun y ↦ ofAnalyticOnNhd_apply _ _ y)

theorem toG_vert (z : ℂ) : toG z (transverse z) = (Prod.snd : Plane → ℂ) :=
  toFilterGerm_germ (I := 𝓘(ℂ, Plane)) (X := Plane) (x := (z,0)) (U := ⊤) le_rfl trivial
    (ofAnalyticOnNhd (U := ⊤) Prod.snd (fun _ _ ↦ analyticAt_snd)) (Prod.snd : Plane → ℂ)
    (fun y ↦ ofAnalyticOnNhd_apply _ _ y)

theorem ev_const (z c : ℂ) : ev z (algebraMap ℂ (O z) c) = c :=
  eval_eq_of_toFilterGerm_eq (toG_const z c)

theorem ev_horiz (z : ℂ) : ev z (horizontal z) = z :=
  eval_eq_of_toFilterGerm_eq (toG_horiz z)

theorem ev_vert (z : ℂ) : ev z (transverse z) = 0 :=
  eval_eq_of_toFilterGerm_eq (toG_vert z)

/-- An ambient germ restricts to zero on the axis exactly when it is divisible by the transverse
coordinate. -/
theorem restrict_zero (a : O z) : restrictHyperplane z 0 a = 0 ↔ transverse z ∣ a := by
  have he : hyperplaneCoordinateGerm z 0 = transverse z := by
    apply toFilterGerm_nhds_injective (z,0)
    rw [OpenPartialHomeomorph.toFilterGerm_holomorphicLinearCoordinateGerm,toG_vert,Germ.coe_eq]
    exact Eventually.of_forall fun p ↦ sub_zero p.2
  rw [restrictHyperplane_eq_zero_iff,he]

/-- Every ambient germ is its scalar value plus a multiple of the horizontal increment and a
multiple of the transverse coordinate. -/
theorem decompose (a : O z) :
    ∃ b c : O z, a = algebraMap ℂ (O z) (ev z a) +
      (horizontal z - algebraMap ℂ (O z) z)*b + transverse z*c := by
  obtain ⟨f,hf,ef⟩ := exists_analyticAt_toFilterGerm_eq (z,(0:ℂ)) a
  let g : ℂ → ℂ := fun u ↦ f (u,0)
  have hg : AnalyticAt ℂ g z := hf.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  obtain ⟨b,eb⟩ := exists_toFilterGerm_eq_of_analyticAt
    ((hg.dslope z).comp_of_eq (analyticAt_fst (p := (z,(0:ℂ)))) rfl)
  have hea : ev z a = g z := eval_eq_of_toFilterGerm_eq (ef _ le_rfl)
  let A := algebraMap ℂ (O z) (ev z a) + (horizontal z - algebraMap ℂ (O z) z)*b
  have hd : transverse z ∣ a-A := by
    rw [← restrict_zero]
    apply toFilterGerm_nhds_injective
    unfold A
    rw [toFilterGerm_restrictHyperplane,map_sub,map_add,map_mul,map_sub,toG_const,toG_const,
      toG_horiz,eb,ef,← Germ.coe_sub,← Germ.coe_mul,← Germ.coe_add,← Germ.coe_sub,
      Germ.coe_compTendsto,map_zero,← Germ.coe_zero,Germ.coe_eq,hea]
    refine Eventually.of_forall fun u ↦ ?_
    change g u - (g z + (u-z)*dslope g z u) = 0
    rw [← smul_eq_mul,sub_smul_dslope]
    abel
  obtain ⟨c,hc⟩ := hd
  exact ⟨b,c,(sub_eq_iff_eq_add'.mp hc)⟩

end FormalNeighborhoods.CylinderCover
