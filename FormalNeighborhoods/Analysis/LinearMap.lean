module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Families of continuous linear maps

For finite-dimensional spaces, evaluating on fixed vectors detects
analyticity, convergence and differentiability in operator norm.
Inversion transfers the first two properties from a family of inverses.
-/

public section
noncomputable section
namespace FormalNeighborhoods.Operators
open Filter
open scoped Topology
variable {E F W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ι : Type} {l : Filter ι}

theorem tendsto_apply {A : ι → E →L[ℂ] F} {a : E →L[ℂ] F} {f : ι → E} {x : E}
    (hA : Tendsto A l (𝓝 a)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun q ↦ A q (f q)) l (𝓝 (a x)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp
    (hA.prodMk_nhds hf)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

private def assemble :
    (Fin (Module.finrank ℂ E) → F) →L[ℂ] (E →L[ℂ] F) :=
  LinearMap.toContinuousLinearMap
    (((Module.finBasis ℂ E).constr ℂ).trans LinearMap.toContinuousLinearMap).toLinearMap

private theorem assemble_eq (A : E →L[ℂ] F) :
    assemble (fun i ↦ A (Module.finBasis ℂ E i)) = A := by
  apply ContinuousLinearMap.coe_injective
  apply (Module.finBasis ℂ E).ext
  intro i
  exact (Module.finBasis ℂ E).constr_basis ℂ (fun k ↦ A (Module.finBasis ℂ E k)) i

/-- Analytic dependence on each fixed vector gives analyticity in the operator norm. -/
theorem analyticAt_of_forall_apply {A : W → E →L[ℂ] F} {w : W}
    (ha : ∀ x, AnalyticAt ℂ (fun q ↦ A q x) w) : AnalyticAt ℂ A w := by
  have he := (assemble (E := E) (F := F)).analyticAt _ |>.comp
    (AnalyticAt.pi fun i ↦ ha (Module.finBasis ℂ E i))
  simpa only [Function.comp_def, assemble_eq] using he

/-- Pointwise convergence implies norm convergence for a finite-dimensional source and target. -/
theorem tendsto_of_forall_apply {A : ι → E →L[ℂ] F} {a : E →L[ℂ] F}
    (ha : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (a x))) : Tendsto A l (𝓝 a) := by
  have he := assemble.continuous.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr (fun i ↦ ha (Module.finBasis ℂ E i)))
  simpa only [Function.comp_def, assemble_eq] using he

/-- Differentiation of a family of operators can be checked on fixed vectors. -/
theorem hasDerivAt_of_forall_apply {A : ℂ → E →L[ℂ] F} {a : E →L[ℂ] F} {u : ℂ}
    (ha : ∀ x, HasDerivAt (fun z ↦ A z x) (a x) u) : HasDerivAt A a u := by
  have he := assemble.hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_pi.mpr (fun i ↦ ha (Module.finBasis ℂ E i)))
  simpa only [Function.comp_def, assemble_eq] using he

theorem analyticAt_of_symm_apply {A : W → E ≃ₗ[ℂ] E} {w : W}
    (ha : ∀ x, AnalyticAt ℂ (fun q ↦ (A q).symm x) w) :
    AnalyticAt ℂ (fun q ↦ (A q).toContinuousLinearEquiv.toContinuousLinearMap) w := by
  have h : AnalyticAt ℂ (fun q ↦ (A q).symm.toContinuousLinearEquiv.toContinuousLinearMap) w :=
    analyticAt_of_forall_apply ha
  let := FiniteDimensional.completeSpace ℂ E
  have he := (analyticAt_inverse (𝕜 := ℂ) (A w).symm.toContinuousLinearEquiv.toUnit).comp_of_eq h rfl
  exact he.congr (Eventually.of_forall fun q ↦ Ring.inverse_unit (A q).symm.toContinuousLinearEquiv.toUnit)

theorem tendsto_id_of_symm_apply {A : ι → E ≃ₗ[ℂ] E}
    (ha : ∀ x, Tendsto (fun q ↦ (A q).symm x) l (𝓝 x)) :
    Tendsto (fun q ↦ (A q).toContinuousLinearEquiv.toContinuousLinearMap) l (𝓝 (ContinuousLinearMap.id ℂ E)) := by
  have h : Tendsto (fun q ↦ (A q).symm.toContinuousLinearEquiv.toContinuousLinearMap) l (𝓝 (ContinuousLinearMap.id ℂ E)) :=
    tendsto_of_forall_apply ha
  let := FiniteDimensional.completeSpace ℂ E
  have he := (analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)).continuousAt.tendsto.comp h
  rw [Ring.inverse_unit, inv_one] at he
  exact he.congr' (Eventually.of_forall fun q ↦ Ring.inverse_unit (A q).symm.toContinuousLinearEquiv.toUnit)

end FormalNeighborhoods.Operators
