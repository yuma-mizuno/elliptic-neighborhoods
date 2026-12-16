module

public import FormalNeighborhoods.Theta.Tangent.Off
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tangent spaces from the pointwise Jacobian

Evaluation of the Jacobian at a boundary point relates its kernel to the weighted Euler vector and the derivative of the theta generators.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

namespace ThetaCone

/-- Jacobian in the affine coordinates at the point represented by the sections at (z). -/
def jacobianAt (D : ThetaCone d r k) (z : ℂ) : (Fin r → ℂ) →ₗ[ℂ] Fin k → ℂ where
  toFun v j := ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z * v i
  map_add' v u := by funext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' t v := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem jacobianAt_apply (D : ThetaCone d r k) (z : ℂ) (v : Fin r → ℂ) (j : Fin k) :
    jacobianAt D z v j = ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z * v i := rfl

/-- The weighted Euler direction lies in the kernel of the Jacobian at each theta evaluation. -/
theorem jacobianAt_euler (D : ThetaCone d r k) (z : ℂ) :
    jacobianAt D z (fun i ↦ (D.w i : ℂ) * D.x i z) = 0 := by
  let ev := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
  funext j
  have he : ev (D.R j) = 0 := by
    apply RingHom.mem_ker.mp
    rw [D.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hh := evaluatedEuler D.x (D.homogeneous j) z
  change _ = (D.e j : ℂ) * ev (D.R j) z at hh
  rw [he,Pi.zero_apply,mul_zero] at hh
  rw [jacobianAt_apply]
  calc
    _ = ∑ i, (D.w i : ℂ) * D.x i z * ev (pderiv i (D.R j)) z :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = _ := hh

/-- Differentiating a theta evaluation in the base direction gives a vector in the pointwise
Jacobian kernel. -/
theorem jacobianAt_base (D : ThetaCone d r k) (z : ℂ) :
    jacobianAt D z (fun i ↦ deriv (D.x i) z) = 0 := by
  let ev := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
  funext j
  have he : ev (D.R j) = 0 := by
    apply RingHom.mem_ker.mp
    rw [D.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hh := congrFun (deriv_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) (D.R j)) z
  change deriv (ev (D.R j)) z = _ at hh
  rw [he,deriv_zero] at hh
  simpa only [evaluatedGradient,Finset.sum_apply,Pi.mul_apply,jacobianAt_apply,Pi.zero_apply] using hh.symm

private def tangentAt (D : ThetaCone d r k) (z : ℂ) : (ℂ × ℂ) →ₗ[ℂ] (Fin r → ℂ) where
  toFun v i := v.1 * ((D.w i : ℂ) * D.x i z) + v.2 * deriv (D.x i) z
  map_add' u v := by funext i; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]; ring
  map_smul' t v := by funext i; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    RingHom.id_apply]; ring

private theorem tangentAt_injective (D : ThetaCone d r k) (z : ℂ) :
    Function.Injective (tangentAt D z) := by
  intro u v huv
  obtain ⟨i,j,hij⟩ := D.tangent_minor z
  have he (l : Fin r) : u.1 * ((D.w l : ℂ) * D.x l z) + u.2 * deriv (D.x l) z =
      v.1 * ((D.w l : ℂ) * D.x l z) + v.2 * deriv (D.x l) z := congrFun huv l
  have h₁ : (u.1-v.1) * ((D.w i : ℂ) * D.x i z * deriv (D.x j) z -
      (D.w j : ℂ) * D.x j z * deriv (D.x i) z) = 0 := by
    linear_combination deriv (D.x j) z * he i - deriv (D.x i) z * he j
  have h₂ : (u.2-v.2) * ((D.w i : ℂ) * D.x i z * deriv (D.x j) z -
      (D.w j : ℂ) * D.x j z * deriv (D.x i) z) = 0 := by
    linear_combination ((D.w i : ℂ) * D.x i z) * he j - ((D.w j : ℂ) * D.x j z) * he i
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hij))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right hij))

private theorem tangentAt_range_le (D : ThetaCone d r k) (z : ℂ) :
    LinearMap.range (tangentAt D z) ≤ LinearMap.ker (jacobianAt D z) := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  apply LinearMap.mem_ker.mpr
  have h : tangentAt D z (a,b) =
      a • (fun i ↦ (D.w i : ℂ) * D.x i z) + b • (fun i ↦ deriv (D.x i) z) := rfl
  rw [h, map_add, map_smul, map_smul, jacobianAt_euler, jacobianAt_base, smul_zero, smul_zero,add_zero]

theorem tangent_of_jacobianAt_surjective (D : ThetaCone d r k) (z : ℂ)
    (hs : Function.Surjective (D.jacobianAt z)) (v : Fin r → ℂ)
    (hv : D.jacobianAt z v = 0) :
    ∃ (a b : ℂ), ∀ i, v i = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z := by
  have hdim := (D.jacobianAt z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,
    Fintype.card_fin] at hdim
  have hcodim := D.codim
  have hT : Module.finrank ℂ (LinearMap.range (tangentAt D z)) = 2 := by
    rw [← (LinearEquiv.ofInjective _ (tangentAt_injective D z)).finrank_eq,Module.finrank_prod]
    simp
  have hEq : LinearMap.range (tangentAt D z) = LinearMap.ker (jacobianAt D z) :=
    Submodule.eq_of_le_of_finrank_eq (tangentAt_range_le D z) (by omega)
  obtain ⟨⟨a,b⟩,he⟩ := hEq.ge (LinearMap.mem_ker.mpr hv)
  exact ⟨a,b,fun i ↦ (congrFun he i).symm⟩

theorem jacobianAt_surjective_of_tangent (D : ThetaCone d r k) (z : ℂ)
    (ht : ∀ v : Fin r → ℂ, D.jacobianAt z v = 0 →
      ∃ (a b : ℂ), ∀ i, v i = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z) :
    Function.Surjective (D.jacobianAt z) := by
  have hEq : LinearMap.range (tangentAt D z) = LinearMap.ker (jacobianAt D z) := by
    apply le_antisymm (tangentAt_range_le D z)
    intro v hv
    obtain ⟨a,b,hv⟩ := ht v (LinearMap.mem_ker.mp hv)
    exact ⟨⟨a,b⟩,funext fun i ↦ (hv i).symm⟩
  have hT : Module.finrank ℂ (LinearMap.ker (jacobianAt D z)) = 2 := by
    rw [← hEq, ← (LinearEquiv.ofInjective _ (tangentAt_injective D z)).finrank_eq, Module.finrank_prod]
    simp
  have hdim := (D.jacobianAt z).finrank_range_add_finrank_ker
  rw [hT,Module.finrank_pi,Fintype.card_fin] at hdim
  have hcodim := D.codim
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi,Fintype.card_fin]
  omega

end ThetaCone
end FormalNeighborhoods
