module

public import FormalNeighborhoods.Analytic.PeriodicBezout
public import FormalNeighborhoods.Theta.Tangent.Global
import FormalNeighborhoods.Formal.Family.Calculus
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Periodic right inverses of Jacobian matrices

An entire period-one matrix of full row rank has an entire period-one right inverse. The
boundary Jacobian of the theta equations satisfies this rank condition, which allows the
generators to be lifted across the transverse filtration.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open Matrix Filter
open scoped Matrix

private theorem exists_nonsingular_minor {r k : ℕ} (A : Matrix (Fin k) (Fin r) ℂ)
    (hA : Function.Surjective fun v : Fin r → ℂ ↦ A *ᵥ v) :
    ∃ a : Fin k → Fin r, (A.submatrix id a).det ≠ 0 := by
  obtain ⟨a, ha⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (Matrix.mulVec_surjective_iff_linearIndependent_row.mp hA)
  exact ⟨a, ha⟩

/-- A periodic entire matrix of constant full row rank has a periodic entire right inverse. -/
theorem periodic_matrix_rightInverse {r k : ℕ} (A : ℂ → Matrix (Fin k) (Fin r) ℂ)
    (hA : ∀ j i, Differentiable ℂ (fun z ↦ A z j i))
    (pA : ∀ j i, Function.Periodic (fun z ↦ A z j i) (1 : ℂ))
    (hS : ∀ z, Function.Surjective fun v : Fin r → ℂ ↦ A z *ᵥ v) :
    ∃ R : ℂ → Matrix (Fin r) (Fin k) ℂ,
      (∀ i j, Differentiable ℂ (fun z ↦ R z i j) ∧ Function.Periodic (fun z ↦ R z i j) (1 : ℂ)) ∧
        ∀ z, A z * R z = 1 := by
  classical
  let J (a : Fin k → Fin r) (z : ℂ) := (A z).submatrix id a
  let f (a : Fin k → Fin r) (z : ℂ) := (J a z).det
  have hJp (a : Fin k → Fin r) (z : ℂ) : J a (z+1) = J a z := by
    ext j l
    exact pA j (a l) z
  have hfE (a : Fin k → Fin r) : Differentiable ℂ (f a) := fun z ↦
    (AnalyticAt.matrix_det (M := J a) (fun j l ↦ (hA j (a l)).analyticAt z)).differentiableAt
  have hfP (a : Fin k → Fin r) : Function.Periodic (f a) (1 : ℂ) :=
    fun z ↦ congrArg Matrix.det (hJp a z)
  obtain ⟨g,hg,hI⟩ := periodic_bezout hfE hfP (fun z ↦ exists_nonsingular_minor (A z) (hS z))
  let C (a : Fin k → Fin r) (z : ℂ) : Matrix (Fin r) (Fin k) ℂ :=
    Matrix.of fun i j ↦ ∑ l : Fin k, if a l = i then (J a z).adjugate l j else 0
  have hC (a : Fin k → Fin r) (z : ℂ) : A z * C a z = f a z • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    ext j l
    have hAdj := congrFun (congrFun (Matrix.mul_adjugate (J a z)) j) l
    rw [← hAdj]
    simp only [Matrix.mul_apply,C,Matrix.of_apply,Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp [J]
  let R (z : ℂ) : Matrix (Fin r) (Fin k) ℂ := ∑ a, g a z • C a z
  refine ⟨R,fun i j ↦ ⟨?_,?_⟩,?_⟩
  · intro z
    apply AnalyticAt.differentiableAt
    change AnalyticAt ℂ (fun z ↦ (∑ a, g a z • C a z) i j) z
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply analyticAt_finset_sum_apply
    intro a _
    refine ((hg a).1.analyticAt z).mul ?_
    change AnalyticAt ℂ (fun w ↦ ∑ l : Fin k, if a l = i then (J a w).adjugate l j else 0) z
    apply analyticAt_finset_sum_apply
    intro l _
    split_ifs
    · exact AnalyticAt.matrix_adjugate (M := J a) (fun j l ↦ (hA j (a l)).analyticAt z) l j
    · exact analyticAt_const
  · intro z
    simp only [R, (hg _).2 z,C,hJp _ z]
  · intro z
    simp_rw [R,Matrix.mul_sum,Matrix.mul_smul,hC,smul_smul]
    rw [← Finset.sum_smul]
    simp_rw [mul_comm (g _ z)]
    rw [hI z, one_smul]

/-- The boundary Jacobian of a theta cone has an entire period-one right inverse. -/
theorem ThetaCone.periodic_jacobian_rightInverse {d : Data} {r k : ℕ} (D : ThetaCone d r k) :
    ∃ R : ℂ → Matrix (Fin r) (Fin k) ℂ,
      (∀ i j, Differentiable ℂ (fun z ↦ R z i j) ∧ Function.Periodic (fun z ↦ R z i j) (1 : ℂ)) ∧
      ∀ z, (Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
        (MvPolynomial.pderiv i (D.R j)) z : Matrix (Fin k) (Fin r) ℂ) * R z = 1 := by
  let A (z : ℂ) : Matrix (Fin k) (Fin r) ℂ :=
    Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
      (MvPolynomial.pderiv i (D.R j)) z
  have hTheta (i : Fin r) := TauCeti.mem_thetaSections_iff.mp (D.generator_mem i)
  have hA (j : Fin k) (i : Fin r) : Differentiable ℂ (fun z ↦ A z j i) :=
    differentiable_eval_functions D.x (fun l ↦ (hTheta l).1) _
  have hP (j : Fin k) (i : Fin r) : Function.Periodic (fun z ↦ A z j i) (1 : ℂ) := by
    intro z
    simp [A,Matrix.of_apply,evaluate_functions_at, (hTheta _).2.1 z]
  have hS (z : ℂ) : Function.Surjective fun v : Fin r → ℂ ↦ A z *ᵥ v := D.jacobianAt_surjective z
  exact periodic_matrix_rightInverse A hA hP hS

end FormalNeighborhoods
