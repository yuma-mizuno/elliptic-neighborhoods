module

public import EllipticNeighborhoods.Analysis.Torus
public import EllipticNeighborhoods.Completion.Equation

/-! The conjugate theta coefficients in the holomorphic normal frame. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Complex PowerSeries TauCeti
open scoped ComplexConjugate ContDiff

private def weightedSigma {d : Data} (h : Walls d) (m : ℕ) :
    TauCeti.thetaSections (d.n * m) d.τ 0 0 :=
  ∑ j : Fin (d.n * m), conj (h m j) • sigma d m j

private theorem coeff_thetaPotential_eq_metric {d : Data} (h : Walls d) (m : ℕ) :
    coeff m (thetaPotential h) =
      fun z ↦ (-kappa⁻¹ * (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ)) *
        ((thetaMetric (d.n * (m : ℤ)) d.τ z : ℂ) * conj ((weightedSigma h m).val z)) := by
  funext z
  rw [← frame_metric d m z, Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [thetaPotential, coeff_mk, eta, weightedSigma, Submodule.coe_sum, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, conj_conj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem differentiable_weightedSigma {d : Data} (h : Walls d) (m : ℕ) :
    Differentiable ℂ (weightedSigma h m).val :=
  (mem_thetaSections_iff.mp (weightedSigma h m).property).1

theorem smooth_thetaPotential {d : Data} (h : Walls d) (m : ℕ) :
    ContDiff ℝ ∞ (coeff m (thetaPotential h)) := by
  rw [coeff_thetaPotential_eq_metric]
  have hs : ContDiff ℂ ∞ (weightedSigma h m).val := (differentiable_weightedSigma h m).contDiff
  exact contDiff_const.mul ((contDiff_thetaMetric_ofReal _ _).mul
    (conjCLE.contDiff.comp (hs.restrict_scalars ℝ)))

theorem deckPull_thetaPotential {d : Data} (h : Walls d) (l : ℤ × ℤ) :
    deckPull d l (thetaPotential h) = thetaPotential h := by
  ext m z
  simp only [deckPull, coeff_mk, coeff_thetaPotential_eq_metric]
  let k := (d.n : ℤ) * m
  have hσ := add_eq_thetaFactor_mul_of_mem_thetaSections (weightedSigma h m).property l.1 l.2 z
  change ((weightedSigma h m).val (d.shift l z)) =
    thetaFactor k d.τ 0 0 l.1 l.2 z * (weightedSigma h m).val z at hσ
  have hH := thetaMetric_add_mul_norm_thetaFactor_sq (α := 0) (β := 0) (k := k)
    d.hτ.ne' l.1 l.2 z
  have hc := congrArg Complex.ofReal hH
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj'] at hc
  change (thetaMetric k d.τ (d.shift l z) : ℂ) *
    (thetaFactor k d.τ 0 0 l.1 l.2 z * conj (thetaFactor k d.τ 0 0 l.1 l.2 z)) =
      (thetaMetric k d.τ z : ℂ) at hc
  rw [factor_pow, hσ, map_mul, ← hc]
  ring

private theorem wirtingerDeriv_thetaMetric (k : ℤ) (τ z : ℂ) :
    wirtingerDeriv (fun w ↦ (thetaMetric k τ w : ℂ)) z 1 =
      (thetaMetric k τ z : ℂ) * thetaConnectionForm k τ z := by
  have h := wirtingerDeriv_conj_comp_apply (fun w ↦ (thetaMetric k τ w : ℂ)) z 1
  simpa only [conj_ofReal, conjDeriv_thetaMetric, map_mul, conj_conj] using h

theorem nabla_thetaPotential {d : Data} (h : Walls d) :
    Series.nabla d (thetaPotential h) = 0 := by
  ext m z
  rw [coeff_nabla, map_zero, Pi.zero_apply, coeff_thetaPotential_eq_metric]
  let k := (d.n : ℤ) * m
  let M := fun z ↦ (thetaMetric k d.τ z : ℂ)
  let σ := (weightedSigma h m).val
  let C := -kappa⁻¹ * (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ)
  change normalNabla d m (C • fun z ↦ M z • conj (σ z)) z = 0
  have hM : DifferentiableAt ℝ M z := (contDiff_thetaMetric_ofReal k d.τ).differentiable
    (by simp) z
  have hσ : DifferentiableAt ℂ σ z := differentiable_weightedSigma h m z
  have hc : DifferentiableAt ℝ (fun w ↦ conj (σ w)) z :=
    conjCLE.differentiableAt.comp z (hσ.restrictScalars ℝ)
  unfold normalNabla
  rw [wirtingerDeriv_const_smul, smul_apply, wirtingerDeriv_smul_apply hM hc,
    hσ.wirtingerDeriv_conj_comp_eq_zero, zero_apply]
  rw [show wirtingerDeriv M z 1 = M z * thetaConnectionForm k d.τ z from
    wirtingerDeriv_thetaMetric _ _ _]
  simp only [Pi.smul_apply, smul_eq_mul, thetaConnectionForm_def, Int.cast_neg]
  change C * (M z * 0 + (M z * _) * conj (σ z)) + _ * (C * (M z * conj (σ z))) = 0
  simp only [k, Int.cast_mul]
  ring

/-- Every list of theta coefficients defines exactly one global smooth potential. -/
theorem existsUnique_thetaPotential_global {d : Data} (h : Walls d) :
    ∃! A : Global d, readGlobal A = thetaPotential h :=
  (existsUnique_readGlobal_iff d _).mpr ⟨smooth_thetaPotential h, deckPull_thetaPotential h⟩

end EllipticNeighborhoods
