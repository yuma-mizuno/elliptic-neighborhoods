module

public import FormalNeighborhoods.Cylinder.Represent

/-!
# Regular evaluation of varying germs

When a family of stalk homomorphisms has locally represented images of the coordinate germs and
preserves complex constants, evaluation of an ambient holomorphic germ is a regular family.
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

/-- Ambient germs with the same image in a marked thickening stalk have the same scalar value when
both maps are local and preserve complex constants. -/
theorem compare_value {x : stage D 0} {z w : ℂ}
    {F : O z →+* Fiber D x m} (hl : IsLocalHom F)
    (hc : ∀ c, F (algebraMap ℂ (O z) c) = scalarAt D x m c)
    (M : MarkedModel D x w) {b : O w} {s : O z} (e : M.proj m b = F s) :
    ev w b = ev z s := by
  have hn : ¬ IsUnit (s - algebraMap ℂ (O z) (ev z s)) := by
    intro h
    apply (isUnit_stalk_iff 𝓘(ℂ, Plane) Plane _).mp h
    change ev z _ = _
    rw [map_sub,ev_const,sub_self]
  have h : ¬ IsUnit (b - algebraMap ℂ (O w) (ev z s)) := by
    intro hu
    apply hn
    rw [← isUnit_map_iff F,map_sub,hc,← e,← M.const,← map_sub]
    exact hu.map _
  by_contra he
  apply h
  apply (isUnit_stalk_iff 𝓘(ℂ, Plane) Plane _).mpr
  change ev w _ ≠ _
  rwa [map_sub,ev_const,sub_ne_zero]

/-- Local analytic representatives of the coordinate images give a local representative for
evaluation of an ambient analytic function. -/
theorem local_evaluation (hD : IsSmoothFormalSurface D)
    (hp : ContinuousAt p a)
    (F : ∀ u, O (t u) →+* Fiber D (p u) m)
    (hl : ∀ u, IsLocalHom (F u))
    (hc : ∀ u c, F u (algebraMap ℂ (O (t u)) c) = scalarAt D (p u) m c)
    (hh : Reg D p m (fun u ↦ F u (horizontal (t u))) a)
    (hv : Reg D p m (fun u ↦ F u (transverse (t u))) a)
    {s : ∀ u, O (t u)} (hs : AmbientReg t s a)
    (M : Charts D p a) :
    Reg D p m (fun u ↦ F u (s u)) a := by
  obtain ⟨f,hf,ef⟩ := M.lift hp hh
  obtain ⟨g,hg,eg⟩ := M.lift hp hv
  obtain ⟨r,hr,er⟩ := ambient_rep hs
  let L := fun x ↦ (f x,g x)
  have he : ∀ᶠ u in 𝓝 a, L (M.t u,0) = (t u,0) := by
    filter_upwards [ef,eg,(M.cont.prodMk_nhds continuousAt_const).eventually hf.eventually_analyticAt,
      (M.cont.prodMk_nhds continuousAt_const).eventually hg.eventually_analyticAt] with u hu eu hfu hgu
    exact Prod.ext ((eval_eq_of_toFilterGerm_eq (germAt_eq hfu)).symm.trans
      ((compare_value (hl u) (hc u) (M.M u) hu).trans (ev_horiz _)))
      ((eval_eq_of_toFilterGerm_eq (germAt_eq hgu)).symm.trans
        ((compare_value (hl u) (hc u) (M.M u) eu).trans (ev_vert _)))
  have hL : AnalyticAt ℂ L (M.t a,0) := hf.prod hg
  have hrL := hr.comp_of_eq hL he.self_of_nhds
  apply (M.reg m _ (germAt_reg M.cont hrL)).congr
  have hc' := M.cont.prodMk_nhds (continuousAt_const (y := (0:ℂ)))
  filter_upwards [he,ef,eg,er,hc'.eventually hL.eventually_analyticAt,
    hc'.eventually hf.eventually_analyticAt,hc'.eventually hg.eventually_analyticAt,
    hc'.eventually hrL.eventually_analyticAt] with u hu fu gu ru hLu hfu hgu hrLu
  let B := (M.M u).proj m
  let H := substHom hLu hu
  have h₁ : H (horizontal (t u)) = germAt f (M.t u) :=
    toFilterGerm_nhds_injective _ ((subst_rep hLu hu (toG_horiz _)).trans (germAt_eq hfu).symm)
  have h₂ : H (transverse (t u)) = germAt g (M.t u) :=
    toFilterGerm_nhds_injective _ ((subst_rep hLu hu (toG_vert _)).trans (germAt_eq hgu).symm)
  have h₃ : H (s u) = germAt (r ∘ L) (M.t u) :=
    toFilterGerm_nhds_injective _ ((subst_rep hLu hu ru).trans (germAt_eq hrLu).symm)
  have := noeth hD (p u) m
  have hB : F u = B.comp H := by
    apply rigidity (hl u)
    · intro c
      rw [hc,RingHom.comp_apply]
      exact ((congrArg B (subst_const hLu hu c)).trans ((M.M u).const m c)).symm
    · exact ((congrArg B h₁).trans fu).symm
    · exact ((congrArg B h₂).trans gu).symm
  rw [← h₃,hB]
  rfl

end FormalNeighborhoods.CylinderCover
