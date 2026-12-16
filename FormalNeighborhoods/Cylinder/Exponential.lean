module

public import FormalNeighborhoods.Cylinder.Evaluate
public import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# The exponential change of base coordinate

The exponential map changes the additive base coordinate into the punctured multiplicative
coordinate without changing the normal coordinate. Its local inverses induce the corresponding
equivalences of ambient germ rings.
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

theorem dq_ne (z : ℂ) : deriv q z ≠ 0 := by
  rw [q,TauCeti.Periodic.deriv_qParam]
  exact mul_ne_zero (qParam_ne_zero z) (div_ne_zero Complex.two_pi_I_ne_zero (by simp))

theorem q_inv (z : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g (q z) ∧
    (∀ᶠ u in 𝓝 z, g (q u) = u) ∧ ∀ᶠ u in 𝓝 (q z), q (g u) = u := by
  have h : AnalyticAt ℂ q z := differentiable_qParam.analyticAt z
  exact ⟨_,h.analyticAt_localInverse (dq_ne z),h.hasStrictDerivAt.eventually_left_inverse (dq_ne z),
    h.hasStrictDerivAt.eventually_right_inverse (dq_ne z)⟩

/-- Exponential in the base coordinate and identity in the transverse coordinate. -/
def expPlane (p : Plane) := (q p.1,p.2)
theorem exp_an (p : Plane) : AnalyticAt ℂ expPlane p :=
  ((differentiable_qParam.analyticAt p.1).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd

/-- Pullback of holomorphic germs by the exponential base change. -/
def expHom (z : ℂ) : O (q z) →+* O z := substHom (exp_an (z,0)) rfl

theorem exp_bij (z : ℂ) : Function.Bijective (expHom z) := by
  obtain ⟨g,hg,hl,hr⟩ := q_inv z
  let G (p : Plane) := (g p.1,p.2)
  have hG : AnalyticAt ℂ G (expPlane (z,0)) :=
    (hg.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  unfold expHom substHom
  refine stalkPullback_bijective _ (g := G)
    (hG.eventually_analyticAt.mono fun _ h ↦ h.contDiffAt.contMDiffAt) ?_ ?_
  · exact (continuousAt_fst.eventually hl).mono fun _ h ↦ Prod.ext h rfl
  · exact (continuousAt_fst.eventually hr).mono fun _ h ↦ Prod.ext h rfl

/-- The germ-ring equivalence induced by the local exponential change of base coordinate. -/
def expEquiv (z : ℂ) : O (q z) ≃+* O z := RingEquiv.ofBijective (expHom z) (exp_bij z)

theorem exp_const (z c : ℂ) : expEquiv z (algebraMap ℂ (O (q z)) c) = algebraMap ℂ (O z) c :=
  subst_const (exp_an (z,0)) rfl c

theorem exp_vert (z : ℂ) : expEquiv z (transverse (q z)) = transverse z :=
  toFilterGerm_nhds_injective _ ((subst_rep (exp_an (z,0)) rfl
    (toG_vert (q z))).trans (toG_vert z).symm)

theorem exp_horiz (z : ℂ) : toG z (expEquiv z (horizontal (q z))) = (q ∘ (Prod.fst : Plane → ℂ)) :=
  subst_rep (exp_an (z,0)) rfl (toG_horiz (q z))

end FormalNeighborhoods.CylinderCover
