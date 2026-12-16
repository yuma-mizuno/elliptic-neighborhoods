module

public import FormalNeighborhoods.Harmonic.Projection.TransportVariation
public import FormalNeighborhoods.Harmonic.Projection.GaussianVariation

/-! Differentiation of Poisson families in a complex line parameter. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff

theorem FiniteVariation.swap {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {f : ℂ → 𝕜 → ℂ} (h : FiniteVariation f) {g : ℂ → ℂ} {s : 𝕜}
    (hd : ∀ t, HasDerivAt (f t) (g t) s) :
    HasDerivAt (fun x ↦ deriv (fun t ↦ f t x) 0) (deriv g 0) s := by
  obtain ⟨S,hS,hp,hf⟩ := h
  have := (Submodule.fg_iff_finiteDimensional S).mp hS
  have hg : g ∈ S := by
    refine S.isClosed_of_finiteDimensional.mem_of_tendsto
      (f := fun x t ↦ x⁻¹ • (f t (s+x) - f t s)) (b := 𝓝[≠] (0 : 𝕜))
      (tendsto_pi_nhds.mpr fun t ↦ hasDerivAt_iff_tendsto_slope_zero.mp (hd t)) ?_
    exact Eventually.of_forall fun x ↦ S.smul_of_tower_mem x⁻¹
      (S.sub_mem (hf (s+x)) (hf s))
  let F : ℂ → Option 𝕜 → ℂ := fun t x ↦ x.elim (g t) (f t)
  have he : FiniteVariation F := by
    refine ⟨S,hS,hp,?_⟩
    rintro (_|x)
    · exact hg
    · exact hf x
  obtain ⟨u,c,ec⟩ := he.derivative_samples
  have eg : deriv g 0 = ∑ t ∈ u, c t * g t := ec none
  have ef (x : 𝕜) : deriv (fun t ↦ f t x) 0 = ∑ t ∈ u, c t * f t x := ec (some x)
  simp_rw [eg,ef]
  exact HasDerivAt.fun_sum fun t _ ↦ (hd t).const_mul _

/-- The series obtained by taking the parameter derivative at zero coefficientwise. -/
def variation (F : ℂ → Series) : Series :=
  PowerSeries.mk fun j z ↦ deriv (fun t ↦ coeff j (F t) z) 0

theorem coeff_variation (F : ℂ → Series) (j : ℕ) (z : ℂ) :
    coeff j (variation F) z = deriv (fun t ↦ coeff j (F t) z) 0 :=
  congrFun (coeff_mk _ _) z

/-- Each coefficient, as a function of the base point, is a finite sum of fixed functions with
differentiable parameter factors. -/
def VarySeries (f : ℂ → Series) : Prop :=
  ∀ j, FiniteVariation (fun t z ↦ coeff j (f t) z)

theorem Varies.atPoint {P : Type*} {f : ℂ → P → Series} (h : Varies f) (p : P) :
    VarySeries (fun t ↦ f t p) := fun j ↦ (h j).comp fun z ↦ (p,z)

namespace VarySeries

variable {F G : ℂ → Series}

theorem diff (h : VarySeries F) (j : ℕ) (z : ℂ) :
    HasDerivAt (fun t ↦ coeff j (F t) z) (coeff j (variation F) z) 0 :=
  by rw [coeff_variation]; exact ((h j).diff z).hasDerivAt

theorem entire (h : VarySeries F) (e : ∀ t, Entire (F t)) : Entire (variation F) := by
  intro j z
  obtain ⟨s,c,hc⟩ := (h j).derivative_samples
  rw [show coeff j (variation F) = _ from funext (fun z ↦
    (coeff_variation F j z).trans (hc z))]
  exact Finset.analyticAt_fun_sum _ fun t _ ↦ analyticAt_const.mul (e t j z)

theorem dz_diff (h : VarySeries F) (e : ∀ t, Entire (F t)) (j : ℕ) (z : ℂ) :
    HasDerivAt (fun t ↦ coeff j (dz (F t)) z) (coeff j (dz (variation F)) z) 0 := by
  have he := (h j).swap (s := z) (g := fun t ↦ deriv (coeff j (F t)) z)
    (fun t ↦ (e t j z).differentiableAt.hasDerivAt)
  simp only [coeff_dz,show coeff j (variation F) = _ from funext (coeff_variation F j),he.deriv]
  have hd := ((h j).comp (fun p : Unit × ℂ ↦ p.2)).deriv_right
    (fun t _ w ↦ (e t j w).differentiableAt)
  exact (hd.diff ((),z)).hasDerivAt

end VarySeries

/-- The stated series is the derivative coefficientwise at the specified parameter. -/
def SeriesDerivative {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (F : 𝕜 → Series) (D : Series) (t : 𝕜) : Prop :=
  ∀ j z, HasDerivAt (fun r ↦ coeff j (F r) z) (coeff j D z) t

namespace SeriesDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {F G : 𝕜 → Series} {D E : Series} {t : 𝕜}

theorem unique (h : SeriesDerivative F D t) (h' : SeriesDerivative F E t) : D = E :=
  PowerSeries.ext fun j ↦ funext fun z ↦ (h j z).unique (h' j z)

theorem sub (hf : SeriesDerivative F D t) (hg : SeriesDerivative G E t) :
    SeriesDerivative (fun r ↦ F r - G r) (D-E) t := by
  intro m z
  simpa only [map_sub,Pi.sub_apply] using (hf m z).fun_sub (hg m z)

theorem mul (hf : SeriesDerivative F D t) (hg : SeriesDerivative G E t) :
    SeriesDerivative (fun r ↦ F r * G r) (D * G t + F t * E) t := by
  intro m z
  simp only [map_add,Pi.add_apply,coeff_mul,Finset.sum_apply,Pi.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j.1 z).mul (hg j.2 z)

theorem euler (hf : SeriesDerivative F D t) :
    SeriesDerivative (fun r ↦ FormalNeighborhoods.euler (F r)) (FormalNeighborhoods.euler D) t := by
  intro m z
  simpa only [coeff_euler, Pi.mul_apply, Pi.natCast_apply] using (hf m z).const_mul (m : ℂ)

theorem bracket (hf : SeriesDerivative F D t) (hg : SeriesDerivative G E t)
    (hfz : SeriesDerivative (fun r ↦ dz (F r)) (dz D) t)
    (hgz : SeriesDerivative (fun r ↦ dz (G r)) (dz E) t) :
    SeriesDerivative (fun r ↦ FormalNeighborhoods.bracket (F r) (G r))
      (FormalNeighborhoods.bracket D (G t) + FormalNeighborhoods.bracket (F t) E) t := by
  have he := (hf.euler.mul hgz).sub (hfz.mul hg.euler)
  unfold FormalNeighborhoods.bracket
  rw [← mul_add, show (FormalNeighborhoods.euler D * dz (G t) - dz D * FormalNeighborhoods.euler (G t)) +
    (FormalNeighborhoods.euler (F t) * dz E - dz (F t) * FormalNeighborhoods.euler E) =
    (FormalNeighborhoods.euler D * dz (G t) + FormalNeighborhoods.euler (F t) * dz E) -
      (dz D * FormalNeighborhoods.euler (G t) + dz (F t) * FormalNeighborhoods.euler E) by abel]
  intro j z
  simpa only [coeff_C_mul,Pi.mul_apply] using (he j z).const_mul kappa⁻¹

end SeriesDerivative

namespace VarySeries

variable {F G : ℂ → Series}

theorem hasDeriv (h : VarySeries F) : SeriesDerivative F (variation F) 0 := h.diff

theorem bracket (hf : VarySeries F) (hg : VarySeries G)
    (ef : ∀ t, Entire (F t)) (eg : ∀ t, Entire (G t)) :
    SeriesDerivative (fun r ↦ FormalNeighborhoods.bracket (F r) (G r))
      (FormalNeighborhoods.bracket (variation F) (G 0) + FormalNeighborhoods.bracket (F 0) (variation G)) 0 :=
  hf.hasDeriv.bracket hg.hasDeriv (hf.dz_diff ef) (hg.dz_diff eg)

end VarySeries

theorem Varies.swap {f : ℂ → ℝ → Series} (h : Varies f) {g : ℂ → Series} {s : ℝ}
    (hd : ∀ t, SeriesDerivative (f t) (g t) s) :
    SeriesDerivative (fun r ↦ variation (fun t ↦ f t r)) (variation g) s := by
  intro j z
  simp only [coeff_variation]
  exact ((h j).comp fun r : ℝ ↦ (r,z)).swap (fun t ↦ hd t j z)

end FormalNeighborhoods
