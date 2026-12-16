module

public import FormalNeighborhoods.Analytic.Defs
public import FormalNeighborhoods.Formal.Jet
public import FormalNeighborhoods.Formal.Evaluation
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Analytic.Hadamard

/-! The jet normal to the axis. Nilpotent directions in the analytic local
model are detected by taking Taylor series on each vertical line. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Analytic
open PowerSeries Filter TauCeti
open scoped Topology Manifold ContDiff
variable {m n : ℕ} {F Z V : Series}


/-- Taylor series of an ambient function in the transverse variable with the base point held fixed.
-/
def jetAt (f : Plane → ℂ) (z : ℂ) : ℂ⟦X⟧ := taylorSeries (fun v ↦ f (z,v)) 0

/-- Agreement at each base point between the transverse jets of an ambient function and a formal
series. -/
def Represents (m : ℕ) (f : Plane → ℂ) (F : Series) : Prop :=
  ∀ z, JetEq (m+1) (jetAt f z) (evaluateSeries z F)

theorem jetAt_zero (f : Plane → ℂ) (z : ℂ) :
    coeff 0 (jetAt f z) = f (z,0) := by
  rw [jetAt, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries]

theorem Represents.zero {f : Plane → ℂ} (hf : Represents m f F) (z : ℂ) :
    f (z,0) = coeff 0 F z := by
  rw [← jetAt_zero f z, hf z 0 (by omega), coeff_evaluateSeries]

theorem analytic_polynomialAt (m : ℕ) (hF : Entire F) (p : Plane) :
    AnalyticAt ℂ (polynomialAt m F) p := by
  let u : ℕ → Plane → ℂ := fun j p ↦ coeff j F p.1 * p.2 ^ j
  have he : polynomialAt m F = ∑ j ∈ Finset.range (m+1), u j := by
    funext x
    simp [polynomialAt, Finset.sum_apply, u]
  rw [he]
  apply Finset.analyticAt_sum
  intro j _
  exact ((hF j _).comp analyticAt_fst).mul (analyticAt_snd.pow j)

theorem polynomialAt_represents (m : ℕ) (F : Series) :
    Represents m (polynomialAt m F) F := by
  intro z i hi
  let f (j : ℕ) : ℂ → ℂ := fun v ↦ coeff j F z * v^j
  have he (j : ℕ) : taylorSeries (f j) 0 = C (coeff j F z) * X^j := by
    change taylorSeries ((fun _ : ℂ ↦ coeff j F z) * (fun v : ℂ ↦ v)^j) 0 = _
    rw [taylorSeries_mul analyticAt_const (analyticAt_id.pow j), taylorSeries_const,
      taylorSeries_pow analyticAt_id, taylorSeries_id]
  have h : jetAt (polynomialAt m F) z = taylorSeries (∑ j ∈ Finset.range (m+1), f j) 0 := by
    unfold jetAt
    congr 1
    funext v
    simp [polynomialAt, Finset.sum_apply, f]
  rw [h, taylorSeries_sum (f := f) _ (fun j _ ↦ analyticAt_const.mul (analyticAt_id.pow j)),
    map_sum, coeff_evaluateSeries]
  simp only [he, coeff_C_mul, coeff_X_pow]
  simp [hi]

theorem polynomialAt_zero (m : ℕ) (F : Series) (z : ℂ) :
    polynomialAt m F (z,0) = coeff 0 F z := (polynomialAt_represents m F).zero z

/-- Fiberwise vanishing to order n gives divisibility in the two-variable stalk. -/
theorem local_division {f : Plane → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f (a,0))
    (h : ∀ᶠ z in 𝓝 a, JetEq n (jetAt f z) 0) :
    ∃ r : Plane → ℂ, AnalyticAt ℂ r (a,0) ∧ ∀ᶠ p in 𝓝 (a, (0 : ℂ)), f p = p.2 ^ n * r p := by
  induction n generalizing f with
  | zero => exact ⟨f,hf,by simp⟩
  | succ n ih =>
    have h0 : ∀ᶠ z in 𝓝 a, f (z,0) = 0 := by
      filter_upwards [h] with z hz
      rw [← jetAt_zero f z, hz _ (by omega), map_zero]
    obtain ⟨g,hg,e⟩ := hf.exists_eventuallyEq_sub_smul h0
    simp only [sub_zero, smul_eq_mul] at e
    have e' : ∀ᶠ z in 𝓝 a, JetEq n (jetAt g z) 0 := by
      have ht : Tendsto (fun z : ℂ ↦ (z, (0 : ℂ))) (𝓝 a) (𝓝 (a,0)) :=
        continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [h, ht.eventually hg.eventually_analyticAt, ht.eventually e.eventually_nhds]
        with z hz hgz ez
      have hv : AnalyticAt ℂ (fun v ↦ g (z,v)) 0 :=
        hgz.comp (analyticAt_const.prod analyticAt_id)
      have ev : (fun v ↦ f (z,v)) =ᶠ[𝓝 0] (fun v : ℂ ↦ v) * (fun v ↦ g (z,v)) :=
        (continuousAt_const.prodMk_nhds continuousAt_id).eventually ez
      intro j hj
      have hj' := hz (j+1) (by omega)
      rw [jetAt, taylorSeries_congr ev, taylorSeries_mul (f := fun v : ℂ ↦ v) analyticAt_id hv, taylorSeries_id,
        coeff_succ_X_mul, map_zero] at hj'
      exact hj'.trans (map_zero _).symm
    obtain ⟨r,hr,er⟩ := ih hg e'
    refine ⟨r,hr,?_⟩
    filter_upwards [e, er] with p hp hpr
    rw [hp, hpr, pow_succ', mul_assoc]

end FormalNeighborhoods.Analytic
