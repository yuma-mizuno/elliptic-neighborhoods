module

public import FormalNeighborhoods.Cylinder.Exponential

/-!
# Reduction of the cylinder evaluation

Evaluation of ambient germs in cylinder coordinates factors through the horizontal restriction
at order zero. The comparison with the marked boundary fixes the scalar and normal conventions.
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
variable {e : Quotient.elliptic d ≅ D.obj 0}
namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)

/-- Evaluation of germs at an additive base point in the cylinder coordinates of the indicated
stalk. -/
def map (z : ℂ) (m : ℕ) : O z →+* Fiber D (base e (q z)) m :=
  (C.atLevel hD (qParam_ne_zero (h := 1) z) m).map.comp (expEquiv z).symm.toRingHom

theorem map_exp (a : O (q z)) :
    C.map hD z m (expEquiv z a) = (C.atLevel hD (qParam_ne_zero (h := 1) z) m).map a :=
  congrArg _ ((expEquiv z).symm_apply_apply _)

theorem map_const (z : ℂ) (m : ℕ) (c : ℂ) :
    C.map hD z m (algebraMap ℂ (O z) c) = scalarAt D (base e (q z)) m c := by
  rw [← exp_const z c,C.map_exp,Evaluation.const]

theorem map_vert (z : ℂ) (m : ℕ) :
    C.map hD z m (transverse z) = C.T.s m (q z) := by
  rw [← exp_vert z,C.map_exp,Evaluation.ver]

/-- Cylinder evaluation commutes with the maps to lower thickenings. -/
theorem map_cut (z : ℂ) (h : i ≤ j) (a : O z) :
    cutTo D (base e (q z)) h (C.map hD z j a) = C.map hD z i a :=
  DFunLike.congr_fun (C.compatible hD (qParam_ne_zero (h := 1) z) h) ((expEquiv z).symm a)

theorem chart_const (e : Quotient.elliptic d ≅ D.obj 0) (z c : ℂ) :
    toFilterGerm 𝓘(ℂ) ℂ z (𝓝 z) le_rfl (chart e z (scalarAt D (base e (q z)) 0 c)) =
      (fun _ : ℂ ↦ c) := by
  let s : Sections D (base e) 0 := fun u ↦ scalarAt D (base e u) 0 c
  have hs : Reg D (base e) 0 s (q z) := ⟨⊤,globals (D.obj 0) (ULift.up c),
    Eventually.of_forall fun _ ↦ ⟨trivial,rfl⟩⟩
  refine (chart_rep e z hs).trans (Germ.coe_eq.mpr ?_)
  exact Eventually.of_forall fun _ ↦ value_const _ _ _

/-- Reduction of cylinder evaluation agrees with restriction of germs to the ambient axis. -/
theorem chart_eq (z : ℂ) :
    (chart e z).toRingHom.comp (C.map hD z 0) = restrictHyperplane z 0 := by
  suffices (chart e z).toRingHom.comp (C.atLevel hD (qParam_ne_zero (h := 1) z) 0).map =
      (restrictHyperplane z 0).comp (expEquiv z).toRingHom by
    apply RingHom.ext
    intro a
    obtain ⟨a,rfl⟩ := (expEquiv z).surjective a
    rw [RingHom.comp_apply,C.map_exp]
    exact DFunLike.congr_fun this a
  have := (C.atLevel hD (qParam_ne_zero (h := 1) z) 0).localHom
  have : IsLocalHom (chart e z).toRingHom := IsLocalHom.of_surjective _ (chart e z).surjective
  apply rigidity (by infer_instance)
  · intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,Evaluation.const]
    apply toFilterGerm_nhds_injective
    change toFilterGerm _ _ _ _ _ (chart e z _) = _
    rw [chart_const,toFilterGerm_restrictHyperplane,RingEquiv.coe_toRingHom,exp_const,toG_const,Germ.coe_compTendsto]
    rfl
  · rw [RingHom.comp_apply,RingHom.comp_apply,Evaluation.hor]
    apply toFilterGerm_nhds_injective
    refine (chart_rep e z (C.W.reg 0 _ (qParam_ne_zero (h := 1) z))).trans ?_
    rw [toFilterGerm_restrictHyperplane,RingEquiv.coe_toRingHom,exp_horiz,
      Germ.coe_compTendsto,Germ.coe_eq]
    exact Eventually.of_forall fun u ↦ C.val _ (qParam_ne_zero u)
  · rw [RingHom.comp_apply,RingHom.comp_apply,Evaluation.ver]
    change chart e z (C.T.s 0 (q z)) = restrictHyperplane z 0 (expEquiv z (transverse (q z)))
    rw [exp_vert,
      (restrict_zero _).mpr (dvd_refl _)]
    have he := (C.par 0 _ (qParam_ne_zero (h := 1) z)).vanishes
    rw [cutTo_self,RingHom.id_apply] at he
    erw [he,map_zero]

end Coordinates
end FormalNeighborhoods.CylinderCover
