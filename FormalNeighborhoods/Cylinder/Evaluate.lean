module

public import FormalNeighborhoods.Cylinder.Substitute

/-!
# Evaluation in cylinder coordinates

A coordinate pair determines an evaluation from ambient germs to the stalk of each thickening.
These evaluations are compatible with restriction to lower thickenings.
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

theorem exists_subst (C : Coordinates e) (hw : z ≠ 0) (m : ℕ)
    (M : MarkedModel D (base e z) t) :
    ∃ (f : Plane → Plane) (hf : AnalyticAt ℂ f (t,0)) (he : f (t,0) = (z,0)),
      M.proj m (substHom hf he (horizontal z)) = C.W.s m z ∧
      M.proj m (substHom hf he (transverse z)) = C.T.s m z := by
  obtain ⟨a,ha⟩ := M.surj m (C.W.s m z)
  obtain ⟨b,hb⟩ := M.surj m (C.T.s m z)
  obtain ⟨u,hu,eu⟩ := exists_analyticAt_toFilterGerm_eq (t,(0:ℂ)) a
  obtain ⟨v,hv,ev'⟩ := exists_analyticAt_toFilterGerm_eq (t,(0:ℂ)) b
  have h₁ : u (t,0) = z := by
    rw [← eval_eq_of_toFilterGerm_eq (eu _ le_rfl),← proj_ev e M,
      ← M.compat (Nat.zero_le m),ha,C.W.compat _ _ hw,C.val _ hw]
  have h₂ : v (t,0) = 0 := by
    rw [← eval_eq_of_toFilterGerm_eq (ev' _ le_rfl),← proj_ev e M,
      ← M.compat (Nat.zero_le m),hb,(C.par m z hw).vanishes,map_zero]
  let f := fun p ↦ (u p,v p)
  have he : f (t,0) = (z,0) := Prod.ext h₁ h₂
  have hf : AnalyticAt ℂ f (t,0) := hu.prod hv
  refine ⟨f,hf,he,?_,?_⟩
  · exact (congrArg (M.proj m) (toFilterGerm_nhds_injective _
      ((subst_rep hf he (toG_horiz z)).trans (eu _ le_rfl).symm))).trans ha
  · exact (congrArg (M.proj m) (toFilterGerm_nhds_injective _
      ((subst_rep hf he (toG_vert z)).trans (ev' _ le_rfl).symm))).trans hb

namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)
include hD C in
theorem exists_eval (hw : z ≠ 0) (m : ℕ) :
    Nonempty (Evaluation D (base e z) m z (C.W.s m z) (C.T.s m z)) := by
  obtain ⟨_,⟨M⟩⟩ := exists_marked hD (base e z)
  obtain ⟨_,hf,he,ha,hb⟩ := exists_subst C hw m M
  exact ⟨ofSubst M hf he ha hb⟩

/-- Evaluation of ambient germs at the two cylinder coordinates in the stalk of the selected
thickening. -/
def atLevel (hw : z ≠ 0) (m : ℕ) := Classical.choice (C.exists_eval hD hw m)

/-- Evaluation at the higher level followed by restriction agrees with evaluation at the lower
level. -/
theorem compatible (hw : z ≠ 0) (h : i ≤ j) :
    (cutTo D (base e z) h).comp (C.atLevel hD hw j).map = (C.atLevel hD hw i).map := by
  let A := C.atLevel hD hw j
  let B : Evaluation D (base e z) i z (C.W.s i z) (C.T.s i z) :=
    { map := (cutTo D (base e z) h).comp A.map
      localHom := by
        have := A.localHom
        have := IsLocalHom.of_surjective _ (cut_surj hD (base e z) h)
        infer_instance
      const c := by rw [RingHom.comp_apply,A.const,cut_const]
      hor := by rw [RingHom.comp_apply,A.hor,C.W.compat _ _ hw]
      ver := by rw [RingHom.comp_apply,A.ver,C.T.compat _ _ hw] }
  exact B.unique hD _

end Coordinates

end FormalNeighborhoods.CylinderCover
