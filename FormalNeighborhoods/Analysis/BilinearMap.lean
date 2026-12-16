module

public import FormalNeighborhoods.Analysis.LinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Families of bilinear maps

Pointwise evaluations control the operator norm in finite dimensions.
Differentiating a variable bilinear map on two moving arguments gives
three terms, one for each source of variation.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Operators
open Filter
open scoped Topology
variable {E F G W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [FiniteDimensional ℂ G]

/-- The continuous bilinear map associated with a bilinear map on two finite-dimensional complex
normed spaces. -/
def bundle (A : E →ₗ[ℂ] F →ₗ[ℂ] G) : E →L[ℂ] F →L[ℂ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp A)

theorem analyticAt_bundle {A : W → E →ₗ[ℂ] F →ₗ[ℂ] G} {w : W}
    (ha : ∀ x y, AnalyticAt ℂ (fun q ↦ A q x y) w) :
    AnalyticAt ℂ (fun q ↦ bundle (A q)) w :=
  analyticAt_of_forall_apply fun x ↦ analyticAt_of_forall_apply fun y ↦ ha x y

theorem tendsto_bundle {ι : Type} {l : Filter ι} {A : ι → E →ₗ[ℂ] F →ₗ[ℂ] G}
    {a : E →ₗ[ℂ] F →ₗ[ℂ] G}
    (ha : ∀ x y, Tendsto (fun q ↦ A q x y) l (𝓝 (a x y))) :
    Tendsto (fun q ↦ bundle (A q)) l (𝓝 (bundle a)) :=
  tendsto_of_forall_apply fun x ↦ tendsto_of_forall_apply fun y ↦ ha x y

omit [FiniteDimensional ℂ G] in
theorem hasDerivAt_apply₂ {A : ℂ → E →ₗ[ℂ] F →ₗ[ℂ] G} {u : ℂ}
    {x : ℂ → E} {x' : E} {y : ℂ → F} {y' : F} {z : G}
    (ha : AnalyticAt ℂ (fun q ↦ bundle (A q)) u)
    (hd : HasDerivAt (fun q ↦ A q (x u) (y u)) z u)
    (hx : HasDerivAt x x' u) (hy : HasDerivAt y y' u) :
    HasDerivAt (fun q ↦ A q (x q) (y q)) (z + A u x' (y u) + A u (x u) y') u := by
  have he := ha.differentiableAt.hasDerivAt
  have ht := (he.clm_apply (hasDerivAt_const u (x u))).clm_apply (hasDerivAt_const u (y u))
  simp only [map_zero,add_zero] at ht
  have hv := (he.clm_apply hx).clm_apply hy
  rw [hd.unique ht]
  exact hv

end FormalNeighborhoods.Operators
