module

public import FormalNeighborhoods.Cylinder.RegularEvaluation

/-!
# Regularity of cylinder coordinate maps

Evaluation of coordinate germs in the cylinder preserves regularity. This includes switching
between the two base coordinates under the exponential map and applying the full tower
evaluation.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable {p : A → stage D 0} {a : A} {t : A → ℂ} {m : ℕ}

/-- Evaluation by a family of local stalk homomorphisms preserving constants and with regular
coordinate images preserves regularity. -/
theorem regular_evaluation (hD : IsSmoothFormalSurface D)
    (hp : ContinuousAt p a)
    (F : ∀ u, O (t u) →+* Fiber D (p u) m)
    (hl : ∀ u, IsLocalHom (F u))
    (hc : ∀ u c, F u (algebraMap ℂ (O (t u)) c) = scalarAt D (p u) m c)
    (hh : Reg D p m (fun u ↦ F u (horizontal (t u))) a)
    (hv : Reg D p m (fun u ↦ F u (transverse (t u))) a)
    {s : ∀ u, O (t u)} (hs : AmbientReg t s a) :
    Reg D p m (fun u ↦ F u (s u)) a := by
  apply regular_local_charts hD hp
  intro V ha M
  have hh' : ContinuousAt (Subtype.val : V → A) ⟨a,ha⟩ := continuous_subtypeVal.continuousAt
  exact local_evaluation (t := t ∘ Subtype.val) hD (hp.comp hh') (fun u ↦ F u.val)
    (fun u ↦ hl _) (fun u ↦ hc _) (hh.comp hh') (hv.comp hh') (hs.comp hh') M

theorem reg_exp (ht : ContinuousAt t a) {s : ∀ u, O (q (t u))}
    (hs : AmbientReg (q ∘ t) s a) :
    AmbientReg t (fun u ↦ expEquiv (t u) (s u)) a := by
  obtain ⟨f,hf,ef⟩ := ambient_rep hs
  refine ambient_of_rep ht (hf.comp_of_eq (exp_an (t a,0)) rfl) ?_
  exact ef.mono fun u eu ↦ subst_rep (exp_an (t u,0)) rfl eu

theorem reg_exp_inv (ht : ContinuousAt t a) {s : ∀ u, O (t u)} (hs : AmbientReg t s a) :
    AmbientReg (q ∘ t) (fun u ↦ (expEquiv (t u)).symm (s u)) a := by
  apply regular_reflect (p := axisAt t) (q := axisAt (q ∘ t)) (ht.prodMk_nhds continuousAt_const)
    ((continuous_qParam.continuousAt.comp ht).prodMk_nhds continuousAt_const)
    (fun u ↦ (expEquiv (t u)).toRingHom) (fun _ hv ↦ reg_exp ht hv)
    (Eventually.of_forall fun u ↦ (expEquiv _).injective)
  exact hs.congr (Eventually.of_forall fun u ↦ ((expEquiv _).apply_symm_apply _).symm)

variable {e : Quotient.elliptic d ≅ D.obj 0}
namespace Coordinates
variable (C : Coordinates e) (hD : IsSmoothFormalSurface D)

/-- Cylinder evaluation at any order takes a regular family of ambient germs to a regular family in
the target tower. -/
theorem reg_map (ht : ContinuousAt t a) {s : ∀ u, O (t u)} (hs : AmbientReg t s a) (m : ℕ) :
    Reg D (base e ∘ q ∘ t) m (fun u ↦ C.map hD (t u) m (s u)) a := by
  have hq : ContinuousAt (q ∘ t) a := continuous_qParam.continuousAt.comp ht
  have hn u : q (t u) ≠ 0 := qParam_ne_zero _
  let F u := C.atLevel hD (hn u) m
  refine regular_evaluation (t := q ∘ t) (p := base e ∘ q ∘ t) hD ((base_cont e (hn a)).comp (f := q ∘ t) hq)
    (fun u ↦ (F u).map) (fun u ↦ (F u).localHom) (fun u ↦ (F u).const) ?_ ?_ (reg_exp_inv ht hs)
  · exact ((C.W.reg m _ (hn a)).comp hq).congr (Eventually.of_forall fun u ↦ (F u).hor.symm)
  · exact ((C.T.reg m _ (hn a)).comp hq).congr (Eventually.of_forall fun u ↦ (F u).ver.symm)

end Coordinates

end FormalNeighborhoods.CylinderCover
