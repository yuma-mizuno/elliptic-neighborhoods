module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Sections in distinct theta weights are linearly independent across the grading. -/

public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology

private theorem thetaFactor_power (n m : ℕ) (τ : UpperHalfPlane) (k : ℤ) (z : ℂ) :
    TauCeti.thetaFactor ((n*m : ℕ) : ℤ) τ 0 0 0 k z =
      TauCeti.thetaFactor n τ 0 0 0 k z ^ m := by
  rw [TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, ← Complex.exp_natCast_mul]
  congr 1
  simp only [Int.cast_natCast, Complex.ofReal_zero, mul_zero, add_zero, zero_sub, Int.cast_mul, Nat.cast_mul]
  ring

private theorem thetaFactor_norm (n : ℕ) (τ : UpperHalfPlane) (k : ℕ) (z : ℂ) :
    ‖TauCeti.thetaFactor n τ 0 0 0 k z‖ =
      Real.exp (Real.pi * n * (k : ℝ)^2 * τ.im + 2*Real.pi*n*k*z.im) := by
  rw [TauCeti.thetaFactor_def, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two]

private theorem thetaFactor_injective (n : ℕ) (hn : 0 < n) (τ : UpperHalfPlane) (z : ℂ)
    (hz : 0 < z.im) : Function.Injective (fun k : ℕ ↦ TauCeti.thetaFactor n τ 0 0 0 k z) := by
  suffices h : StrictMono (fun k : ℕ ↦ ‖TauCeti.thetaFactor n τ 0 0 0 k z‖) from
    fun _ _ he ↦ h.injective (congrArg norm he)
  intro k l hkl
  dsimp only
  rw [thetaFactor_norm, thetaFactor_norm, Real.exp_lt_exp]
  have hkl' : (k : ℝ) < l := by exact_mod_cast hkl
  have hkl'' : (k : ℝ)^2 ≤ (l : ℝ)^2 := by gcongr
  exact add_lt_add_of_le_of_lt (by gcongr) (by gcongr)

open scoped BigOperators in
/-- A finite sum of theta sections of distinct heights has a unique decomposition. -/
theorem sum_theta_sections_eq_zero (n : ℕ) (hn : 0 < n) (τ : UpperHalfPlane)
    (M : Finset ℕ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ m ∈ M, f m ∈ TauCeti.thetaSections (n*m) τ 0 0)
    (hs : ∑ m ∈ M, f m = 0) : ∀ m ∈ M, f m = 0 := by
  have hsum (z : ℂ) (hz : 0 < z.im) (m : ℕ) (hm : m ∈ M) : f m z = 0 := by
    let P : _root_.Polynomial ℂ := ∑ m ∈ M, _root_.Polynomial.C (f m z) * _root_.Polynomial.X ^ m
    have hr (k : ℕ) : P.IsRoot (TauCeti.thetaFactor n τ 0 0 0 k z) := by
      rw [_root_.Polynomial.IsRoot]
      change _root_.Polynomial.evalRingHom (TauCeti.thetaFactor n τ 0 0 0 k z) P = 0
      simp only [P, map_sum, map_mul, map_pow, _root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]
      have h := congrFun hs (z+(k : ℂ)*τ)
      simp only [Finset.sum_apply, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      calc
        _ = TauCeti.thetaFactor ((n*j : ℕ) : ℤ) τ 0 0 0 k z * f j z := by
          rw [thetaFactor_power]
          ring
        _ = _ := by
          simpa using (TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections (hf j hj) 0 (k : ℤ) z).symm
    have hP : P = 0 := _root_.Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.infinite_range_of_injective (thetaFactor_injective n hn τ z hz)).mono
        (by rintro _ ⟨k, rfl⟩; exact hr k))
    have hc : P.coeff m = f m z := by
      dsimp only [P]
      rw [_root_.Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp
      · intro j hj hjne
        simp [Ne.symm hjne]
      · simp [hm]
    rw [← hc, hP, _root_.Polynomial.coeff_zero]
  intro m hm
  let F : AnalyticOnNhd ℂ (f m) Set.univ := fun z _ ↦
    (TauCeti.mem_thetaSections_iff.mp (hf m hm)).1.analyticAt z
  have he : f m =ᶠ[𝓝 Complex.I] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (show 0 < Complex.I.im by simp))]
      with z hz
    exact hsum z hz m hm
  exact F.eq_of_eventuallyEq (fun z _ ↦ analyticAt_const) he

end FormalNeighborhoods
