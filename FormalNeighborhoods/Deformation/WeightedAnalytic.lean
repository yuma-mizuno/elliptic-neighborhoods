module

public import TauCeti.Analysis.Analytic.MultiIndex.Homogeneous
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Weighted-homogeneous analytic functions

An analytic function with a nonnegative integral weight for a positive-weight dilation is represented by a homogeneous polynomial of that weight.
-/

public section
noncomputable section

open MvPolynomial

/-- An analytic function at the origin with a global scaling law for positive integral
weights is a weighted homogeneous polynomial of the stated degree. -/
theorem AnalyticAt.exists_isWeightedHomogeneous_eval_eq {ι : Type*} [Fintype ι]
    {f : (ι → ℂ) → ℂ} {m : ℕ} (hf : AnalyticAt ℂ f 0)
    (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (hScale : ∀ (c : ℂ) (x : ι → ℂ), f (fun i ↦ c ^ w i * x i) = c ^ m * f x) :
    ∃ P : MvPolynomial ι ℂ, P.IsWeightedHomogeneous w m ∧ ∀ x, eval x P = f x := by
  classical
  let power : (ι → ℂ) → (ι → ℂ) := fun x i ↦ x i ^ w i
  have hp₀ : power 0 = 0 := by
    ext i
    exact zero_pow (hw i).ne'
  have hp : AnalyticAt ℂ power 0 := by
    apply AnalyticAt.pi
    intro i
    have h : AnalyticAt ℂ (fun x : ι → ℂ ↦ x i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).analyticAt 0
    exact h.pow (w i)
  have hg : AnalyticAt ℂ (f ∘ power) 0 := hf.comp_of_eq hp hp₀
  obtain ⟨P, hP, hEval⟩ := hg.exists_isHomogeneous_eval_eq (d := m) (fun c y ↦ by
    simpa only [Function.comp_apply, power, Pi.smul_apply, smul_eq_mul, mul_pow]
      using hScale c (power y))
  have hdiv (a : ι →₀ ℕ) (ha : a ∈ P.support) (i : ι) : w i ∣ a i := by
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / w i)
    have hζ : IsPrimitiveRoot ζ (w i) := Complex.isPrimitiveRoot_exp _ (hw i).ne'
    let r : ι → ℂ := fun j ↦ if j = i then ζ else 1
    let scaled : MvPolynomial ι ℂ :=
      ∑ b ∈ P.support, monomial b ((P.coeff b) * b.prod (fun j k ↦ r j ^ k))
    have hscaled : scaled = P := by
      apply MvPolynomial.funext
      intro y
      have hpow : power (fun j ↦ r j * y j) = power y := by
        ext j
        dsimp only [power]
        rw [mul_pow]
        by_cases hj : j = i
        · subst j
          rw [show r i = ζ by simp [r], hζ.pow_eq_one, one_mul]
        · rw [show r j = 1 by simp [r, hj], one_pow, one_mul]
      calc
        eval y scaled = eval (fun j ↦ r j * y j) P := by
          conv_rhs => rw [P.as_sum]
          simp only [scaled, map_sum, eval_monomial]
          apply Finset.sum_congr rfl
          intro b _
          simp_rw [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, mul_assoc]
        _ = eval y P := by rw [hEval, hEval, Function.comp_apply, Function.comp_apply, hpow]
    have he := congrArg (fun T : MvPolynomial ι ℂ ↦ T.coeff a) hscaled
    simp only [scaled, coeff_sum, coeff_monomial] at he
    rw [Finset.sum_eq_single a (fun b _ hb ↦ ite_eq_right hb)
      (fun h ↦ False.elim (h ha)), ite_eq_left rfl] at he
    have hr : a.prod (fun j k ↦ r j ^ k) = ζ ^ a i := by
      rw [Finsupp.prod_fintype _ _ (fun j ↦ pow_zero (r j))]
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [r, hj])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [r]
    rw [hr] at he
    exact hζ.dvd_of_pow_eq_one _ (mul_left_cancel₀ (mem_support_iff.mp ha) (he.trans (mul_one _).symm))
  let lower (a : ι →₀ ℕ) : ι →₀ ℕ :=
    Finsupp.onFinset a.support (fun i ↦ a i / w i) (fun i hi ↦
      Finsupp.mem_support_iff.mpr (fun hz ↦ hi (by simp [hz])))
  have hlower (a : ι →₀ ℕ) (ha : a ∈ P.support) (i : ι) : w i * lower a i = a i := by
    simpa [lower, Nat.mul_comm] using Nat.div_mul_cancel (hdiv a ha i)
  let Q : MvPolynomial ι ℂ := ∑ a ∈ P.support, monomial (lower a) (P.coeff a)
  refine ⟨Q, IsWeightedHomogeneous.sum _ _ _ (fun a ha ↦ ?_), fun x ↦ ?_⟩
  · apply isWeightedHomogeneous_monomial
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun i (c : ℕ) ↦ c • w i) (fun _ ↦ zero_smul ℕ _),
      hP.degree_eq_sum_deg_support ha]
    change (∑ i, lower a i * w i) = _
    simp_rw [Nat.mul_comm (lower a _), hlower a ha]
    exact (Finsupp.sum_fintype a (fun _ k ↦ k) (fun _ ↦ rfl)).symm
  · let y : ι → ℂ := fun i ↦ x i ^ ((w i : ℂ)⁻¹)
    have hy : power y = x := funext fun i ↦ Complex.cpow_nat_inv_pow _ (hw i).ne'
    calc
      eval x Q = eval y P := by
        rw [← hy]
        conv_rhs => rw [P.as_sum]
        simp only [Q, map_sum, eval_monomial]
        apply Finset.sum_congr rfl
        intro a ha
        congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp only [power, ← pow_mul, hlower a ha]
      _ = f x := by rw [hEval, Function.comp_apply, hy]
