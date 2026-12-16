module

public import FormalNeighborhoods.Cylinder.Base

/-!
# Scalars in the reduced cylinder stalks

The marked elliptic curve and the additive covering map identify a reduced stalk with germs in
one complex variable. Evaluation of regular reduced sections gives holomorphic scalar functions
on the punctured cylinder.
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

variable (e : Quotient.elliptic d ≅ D.obj 0)

/-- The identification of a reduced boundary stalk with the germ ring at the corresponding additive
base point. -/
def chart (z : ℂ) : Fiber D (base e (q z)) 0 ≃+*
    (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk z :=
  let f := locallyRingedSpaceHom d.proj (Quotient.proj_local d).contMDiff
  have : IsIso (f.stalkMap z) := Quotient.proj_stalk d z
  (onCurve e _).trans (RingEquiv.ofBijective
    (pull f (x := z) (torus_q d z).symm) (pull_bijective _ _))

theorem chart_rep (z : ℂ) {s : Sections D (base e) 0}
    (hs : Reg D (base e) 0 s (q z)) :
    toFilterGerm 𝓘(ℂ) ℂ z (𝓝 z) le_rfl (chart e z (s (q z))) =
      (fun t ↦ value e (q t) (s (q t))) := by
  obtain ⟨U,u,hu⟩ := curve_reg e hs
  obtain ⟨h,e₀⟩ := hu.self_of_nhds
  let f := locallyRingedSpaceHom d.proj (Quotient.proj_local d).contMDiff
  have hU : z ∈ (Opens.map f.base).obj U := by
    change d.proj z ∈ U
    rwa [← torus_q]
  dsimp only at e₀
  change toFilterGerm _ _ _ _ _ (pull f (x := z) (torus_q d z).symm (onCurve e _ _)) = _
  erw [← e₀,pull_germ]
  let V := (Opens.map f.base).obj U
  let v := f.c.app (op U) u
  let r : ℂ → ℂ := holomorphicStructureSheaf.extend v
  have hr := toFilterGerm_germ (I := 𝓘(ℂ)) (X := ℂ) (U := V) (x := z)
    le_rfl hU v r (fun x ↦ (extend_apply _ x).symm)
  refine hr.trans (Germ.coe_eq.mpr ?_)
  filter_upwards [continuous_qParam.continuousAt.eventually hu,V.isOpen.mem_nhds hU] with t ht ht'
  obtain ⟨hw,he⟩ := ht
  change r t = holomorphicStructureSheaf.eval _ _ _ (onCurve e _ _)
  dsimp only at he
  erw [← he,eval_germ]
  have hr' : r t = toFun 𝓘(ℂ) d.E (op U) u ⟨d.proj t,ht'⟩ := by
    refine (extend_apply v (⟨t,ht'⟩ : V)).trans ?_
    exact locallyRingedSpaceHom_c_app_apply d.proj (Quotient.proj_local d).contMDiff (op U) u ⟨t,ht'⟩
  exact hr'.trans (congrArg (toFun 𝓘(ℂ) d.E (op U) u) (Subtype.ext (torus_q d t).symm))

theorem chart_analytic (z : ℂ) {s : Sections D (base e) 0} (hs : Reg D (base e) 0 s (q z)) :
    AnalyticAt ℂ (fun t ↦ value e (q t) (s (q t))) z :=
  (exists_toFilterGerm_nhds_eq_iff_analyticAt).mp ⟨_,chart_rep e z hs⟩

/-- Point values of a regular family of reduced germs are holomorphic near a nonzero multiplicative
coordinate. -/
theorem value_hol {w : ℂ} (hw : w ≠ 0) {s : Sections D (base e) 0} (hs : Reg D (base e) 0 s w) :
    DifferentiableAt ℂ (fun t ↦ value e t (s t)) w := by
  obtain ⟨f,hf,he⟩ := exists_log hw
  have hh := chart_analytic e (f w) (s := s) (by rwa [he.self_of_nhds])
  apply (hh.differentiableAt.comp w hf).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact congrArg (fun u ↦ value e u (s u)) ht.symm

theorem value_eq {w : ℂ} (hw : w ≠ 0) {s t : Sections D (base e) 0}
    (hs : Reg D (base e) 0 s w) (ht : Reg D (base e) 0 t w)
    (he : ∀ᶠ u in 𝓝 w, value e u (s u) = value e u (t u)) : s w = t w := by
  obtain ⟨z,rfl⟩ : ∃ z, q z = w := ⟨_,qParam_right_inv one_ne_zero hw⟩
  apply (chart e z).injective
  apply toFilterGerm_nhds_injective z
  rw [chart_rep e z hs,chart_rep e z ht,Germ.coe_eq]
  exact continuous_qParam.continuousAt.eventually he

/-- A holomorphic scalar function is locally realized by the values of a regular family of reduced
germs. -/
theorem lift_scalar {w : ℂ} (hw : w ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g w) :
    ∃ a : Sections D (base e) 0, Reg D (base e) 0 a w ∧
      ∀ᶠ t in 𝓝 w, value e t (a t) = g t := by
  obtain ⟨z,rfl⟩ : ∃ z, q z = w := ⟨_,qParam_right_inv one_ne_zero hw⟩
  have hq : AnalyticAt ℂ q z := differentiable_qParam.analyticAt z
  obtain ⟨b,hb⟩ := exists_toFilterGerm_eq_of_analyticAt (hg.comp hq)
  obtain ⟨a,ha,ea⟩ := exists_reg (continuousAt_profile (base_cont e hw) 0)
    ((chart e z).symm b)
  refine ⟨a,ha,?_⟩
  have h := chart_rep e z ha
  rw [ea,RingEquiv.apply_symm_apply,hb _ le_rfl,Germ.coe_eq] at h
  rw [← q_open.map_nhds_eq continuous_qParam.continuousAt]
  exact Filter.eventually_map.mpr h.symm

end FormalNeighborhoods.CylinderCover
