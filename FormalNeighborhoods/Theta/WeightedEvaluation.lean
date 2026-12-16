module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections

/-! # Evaluation of weighted homogeneous expressions in theta sections -/

public section
noncomputable section
namespace FormalNeighborhoods

open MvPolynomial

/-- Evaluation of a polynomial in functions, then at a point. -/
theorem evaluate_functions_at {ι : Type*} (x : ι → ℂ → ℂ) (p : MvPolynomial ι ℂ) (z : ℂ) :
    eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p z = eval (fun i ↦ x i z) p := by
  let ez : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom _ z
  change (ez.comp (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x)) p = _
  rw [comp_eval₂Hom]
  rfl

theorem differentiable_eval_functions {ι : Type*} (x : ι → ℂ → ℂ)
    (hx : ∀ i, Differentiable ℂ (x i)) (p : MvPolynomial ι ℂ) :
    Differentiable ℂ (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [eval₂Hom_C]
    exact differentiable_const c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval₂Hom_X'] using hp.mul (hx i)

private theorem theta_section_one (τ : UpperHalfPlane) :
    (1 : ℂ → ℂ) ∈ TauCeti.thetaSections 0 τ 0 0 := by
  apply TauCeti.mem_thetaSections_iff.mpr
  refine ⟨differentiable_const 1, ?_, ?_⟩ <;> intro z <;> simp

private theorem theta_section_pow {τ : UpperHalfPlane} {a : ℕ} {u : ℂ → ℂ}
    (hu : u ∈ TauCeti.thetaSections a τ 0 0) (k : ℕ) :
    u^k ∈ TauCeti.thetaSections (k*a) τ 0 0 := by
  induction k with
  | zero => simpa using theta_section_one τ
  | succ k ih =>
    simpa only [pow_succ, Nat.succ_mul, Pi.mul_def, add_zero] using
      TauCeti.mul_mem_thetaSections ih hu

private theorem theta_section_prod {ι : Type*} {τ : UpperHalfPlane}
    (S : Finset ι) (k : ι → ℕ) (u : ι → ℂ → ℂ)
    (hu : ∀ i ∈ S, u i ∈ TauCeti.thetaSections (k i) τ 0 0) :
    ∏ i ∈ S, u i ∈ TauCeti.thetaSections (∑ i ∈ S, k i) τ 0 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using theta_section_one τ
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simpa only [Pi.mul_def, add_zero] using TauCeti.mul_mem_thetaSections (hu i (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)))

/-- Weighted polynomial evaluation respects the height of theta sections. -/
theorem evaluate_weighted_homogeneous {ι : Type*} (τ : UpperHalfPlane) (n : ℕ)
    (w : ι → ℕ) (x : ι → ℂ → ℂ)
    (hx : ∀ i, x i ∈ TauCeti.thetaSections (n*w i) τ 0 0)
    {p : MvPolynomial ι ℂ} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) :
    eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p ∈ TauCeti.thetaSections (n*m) τ 0 0 := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [eval₂Hom_monomial]
  have hweight := hp (mem_support_iff.mp hs)
  rw [Finsupp.weight_apply] at hweight
  simp only [Finsupp.sum, smul_eq_mul] at hweight
  have he : ∑ i ∈ s.support, s i * (n*w i) = n*m := by
    rw [← hweight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hprod := theta_section_prod s.support (fun i ↦ s i*(n*w i)) (fun i ↦ x i ^ s i)
    (fun i _ ↦ theta_section_pow (hx i) (s i))
  rw [he] at hprod
  exact Submodule.smul_mem _ _ hprod

end FormalNeighborhoods
