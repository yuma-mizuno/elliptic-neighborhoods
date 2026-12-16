module

public import FormalNeighborhoods.Cylinder.Rigidity

/-!
# Substitution in local analytic stalks

Analytic coordinate germs can be substituted into ambient holomorphic germs. Passing to the
stalk of a thickening gives an evaluation determined by the two coordinate values.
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

/-- Pullback of ambient holomorphic germs by a map analytic at the source point and taking it to the
target point. -/
def substHom {f : Plane → Plane} {a b : Plane} (hf : AnalyticAt ℂ f a) (he : f a = b) :
    Analytic.AxisHol.stalk b →+* Analytic.AxisHol.stalk a := by
  subst b
  exact stalkPullback (I := 𝓘(ℂ, Plane)) (J := 𝓘(ℂ, Plane)) (f := f) (a := a)
    (hf.eventually_analyticAt.mono fun _ h ↦ h.contDiffAt.contMDiffAt)

theorem subst_local {f : Plane → Plane} {a b : Plane} (hf : AnalyticAt ℂ f a) (he : f a = b) :
    IsLocalHom (substHom hf he) := by
  subst b
  unfold substHom
  infer_instance

theorem subst_rep {f : Plane → Plane} {a b : Plane} (hf : AnalyticAt ℂ f a) (he : f a = b)
    {s : Analytic.AxisHol.stalk b} {g : Plane → ℂ}
    (hs : toFilterGerm 𝓘(ℂ, Plane) Plane b (𝓝 b) le_rfl s = g) :
    toFilterGerm 𝓘(ℂ, Plane) Plane a (𝓝 a) le_rfl (substHom hf he s) = g ∘ f := by
  subst b
  unfold substHom
  rw [toFilterGerm_stalkPullback,hs,Germ.coe_compTendsto]

theorem subst_const {f : Plane → Plane} (hf : AnalyticAt ℂ f (t,0)) (he : f (t,0) = (z,0))
    (c : ℂ) : substHom hf he (algebraMap ℂ (O z) c) = algebraMap ℂ (O t) c :=
  toFilterGerm_nhds_injective _ ((subst_rep hf he (toG_const z c)).trans (toG_const t c).symm)

/-- An evaluation homomorphism of ambient germs into the selected stalk with the stated scalar and
coordinate values. -/
structure Evaluation (D : Diagram) (x : stage D 0) (m : ℕ) (z : ℂ)
    (u v : Fiber D x m) where
  map : O z →+* Fiber D x m
  localHom : IsLocalHom map
  const : ∀ c, map (algebraMap ℂ (O z) c) = scalarAt D x m c
  hor : map (horizontal z) = u
  ver : map (transverse z) = v

/-- Two evaluations with the same coordinate images induce the same homomorphism. -/
theorem Evaluation.unique (hD : IsSmoothFormalSurface D)
    {u v : Fiber D x m} (A B : Evaluation D x m z u v) : A.map = B.map := by
  have := noeth hD x m
  exact rigidity A.localHom (fun c ↦ (A.const c).trans (B.const c).symm)
    (A.hor.trans B.hor.symm) (A.ver.trans B.ver.symm)

/-- An evaluation obtained by substitution of an analytic map in an ambient stalk model. -/
def ofSubst (M : MarkedModel D x t) {u v : Fiber D x m}
    {f : Plane → Plane} (hf : AnalyticAt ℂ f (t,0)) (he : f (t,0) = (z,0))
    (hu : M.proj m (substHom hf he (horizontal z)) = u)
    (hv : M.proj m (substHom hf he (transverse z)) = v) : Evaluation D x m z u v where
  map := (M.proj m).comp (substHom hf he)
  localHom := by
    have := IsLocalHom.of_surjective _ (M.surj m)
    have := subst_local hf he
    infer_instance
  const c := by rw [RingHom.comp_apply,subst_const,M.const]
  hor := hu
  ver := hv

end FormalNeighborhoods.CylinderCover
