module

public import FormalNeighborhoods.Cylinder.Model.Family

/-!
# Analytic representatives of germ families

A regular family of ambient germs along the axis is represented nearby by one analytic function.
Local formal-plane models give such representatives for regular sections of a thickening.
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

variable {p : A → stage D 0} {a : A} {t : A → ℂ} {m : ℕ}

/-- A regular family of ambient germs has an analytic representative valid near the parameter. -/
theorem ambient_rep {s : ∀ u, O (t u)} (hs : AmbientReg t s a) :
    ∃ f : Plane → ℂ, AnalyticAt ℂ f (t a,0) ∧ ∀ᶠ u in 𝓝 a, toG (t u) (s u) = f := by
  obtain ⟨U,v,hv⟩ := hs
  let V : Opens Plane := U
  let w : Analytic.AxisHol.obj (op V) := v
  refine ⟨holomorphicStructureSheaf.extend w,analyticOnNhd_extend w _ hv.self_of_nhds.choose,?_⟩
  filter_upwards [hv] with u hu
  obtain ⟨h,he⟩ := hu
  rw [← he]
  exact toFilterGerm_germ (I := 𝓘(ℂ, Plane)) (X := Plane) (x := (t u,0)) (U := V)
    le_rfl h w _ (fun x ↦ (extend_apply w x).symm)

theorem ambient_of_rep (ht : ContinuousAt t a) {s : ∀ u, O (t u)}
    {f : Plane → ℂ} (hf : AnalyticAt ℂ f (t a,0))
    (he : ∀ᶠ u in 𝓝 a, toG (t u) (s u) = f) : AmbientReg t s a := by
  obtain ⟨V,hV,ho,h⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  let W : Opens Plane := ⟨V,ho⟩
  let v := ofAnalyticOnNhd (U := W) f (fun _ hx ↦ hV hx)
  refine ⟨W,v,?_⟩
  filter_upwards [he,(ht.prodMk_nhds continuousAt_const).eventually
    (ho.eventually_mem h)] with u hu hm
  refine ⟨hm,toFilterGerm_nhds_injective (t u,0) ?_⟩
  exact (toFilterGerm_germ (I := 𝓘(ℂ, Plane)) (X := Plane) (x := (t u,0)) (U := W)
    le_rfl hm v f (fun x ↦ ofAnalyticOnNhd_apply _ _ x)).trans hu.symm

/-- The ambient germ of a function at a point of the reduced axis, using the local analytic
representative when available. -/
def germAt (f : Plane → ℂ) (z : ℂ) : O z := by
  classical
  exact if h : AnalyticAt ℂ f (z,0) then (exists_toFilterGerm_eq_of_analyticAt h).choose else 0

theorem germAt_eq {f : Plane → ℂ} {z : ℂ} (h : AnalyticAt ℂ f (z,0)) :
    toG z (germAt f z) = f := by
  unfold germAt
  rw [dite_eq_left h]
  exact (exists_toFilterGerm_eq_of_analyticAt h).choose_spec _ le_rfl

theorem germAt_reg (ht : ContinuousAt t a) {f : Plane → ℂ} (hf : AnalyticAt ℂ f (t a,0)) :
    AmbientReg t (fun u ↦ germAt f (t u)) a := by
  refine ambient_of_rep ht hf ?_
  exact ((ht.prodMk_nhds continuousAt_const).eventually hf.eventually_analyticAt).mono
    fun _ h ↦ germAt_eq h

/-- A regular section in a local model can be represented by one ambient analytic function before
quotienting. -/
theorem Charts.lift (M : Charts D p a) (hp : ContinuousAt p a)
    {s : Sections D p m} (hs : Reg D p m s a) :
    ∃ f : Plane → ℂ, AnalyticAt ℂ f (M.t a,0) ∧
      ∀ᶠ u in 𝓝 a, (M.M u).proj m (germAt f (M.t u)) = s u := by
  obtain ⟨b,hb,eb⟩ := regular_lift hs (continuousAt_profile hp m)
    (show ContinuousAt (axisAt M.t) a from M.cont.prodMk_nhds continuousAt_const)
    (fun u ↦ (M.M u).proj m) (M.reg m) ((M.M a).surj m _)
  obtain ⟨f,hf,ef⟩ := ambient_rep hb
  refine ⟨f,hf,?_⟩
  filter_upwards [eb,ef,(M.cont.prodMk_nhds continuousAt_const).eventually
    hf.eventually_analyticAt] with u hu eu hfu
  exact (congrArg ((M.M u).proj m) (toFilterGerm_nhds_injective _
    ((germAt_eq hfu).trans eu.symm))).trans hu

end FormalNeighborhoods.CylinderCover
