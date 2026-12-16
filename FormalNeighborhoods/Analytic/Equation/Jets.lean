module

public import FormalNeighborhoods.Analytic.JacobianRightInverse
public import FormalNeighborhoods.Formal.Family.Calculus
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Jets of polynomial evaluations

Polynomial evaluation respects transverse jet agreement. Its first variation at a given degree
is the polynomial Jacobian applied to the coefficient differences in that degree.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm Filter
open scoped Topology

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- The transverse constant coefficient of a polynomial evaluation is the evaluation on the constant
coefficients. -/
theorem coeff_zero_polyEval (F : ι → Series) (p : MvPolynomial ι ℂ) :
    coeff 0 (MvPolynomial.aeval F p) =
      MvPolynomial.aeval (fun i ↦ coeff 0 (F i)) p := by
  let c : Series →ₐ[ℂ] (ℂ → ℂ) :=
    { toRingHom := constantCoeff
      commutes' := fun c ↦ by
        change constantCoeff (algebraMap ℂ Series c) = _
        rw [PowerSeries.algebraMap_apply,constantCoeff_C] }
  have e : c.comp (MvPolynomial.aeval F) = MvPolynomial.aeval (fun i ↦ coeff 0 (F i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [c,coeff_zero_eq_constantCoeff_apply]
  have he := congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] (ℂ → ℂ) ↦ f p) e
  rwa [coeff_zero_eq_constantCoeff_apply]

omit [Fintype ι] in
/-- Agreement of the input series below a cutoff implies agreement of their polynomial evaluations
below that cutoff. -/
theorem polyEval_agree {F H : ι → Series} {m : ℕ} (h : ∀ i, AgreeBelow m (F i) (H i))
    (p : MvPolynomial ι ℂ) : AgreeBelow m (MvPolynomial.aeval F p) (MvPolynomial.aeval H p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact .refl _ _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.aeval_X] using hp.mul (h i)

/-- The first changed coefficient of polynomial evaluation is the Jacobian at the
constant terms, applied to the first changed coefficients of the inputs. -/
theorem coeff_polyEval_sub {F H : ι → Series} {m : ℕ} (hm₀ : 0 < m)
    (h : ∀ i, AgreeBelow m (F i) (H i))
    (p : MvPolynomial ι ℂ) :
    coeff m (MvPolynomial.aeval F p) - coeff m (MvPolynomial.aeval H p) =
      ∑ i, MvPolynomial.aeval (fun i ↦ coeff 0 (F i)) (MvPolynomial.pderiv i p) *
        (coeff m (F i) - coeff m (H i)) := by
  classical
  let a (i : ι) : ℂ → ℂ := coeff 0 (F i)
  have he (i : ι) : coeff 0 (H i) = a i := (h i 0 hm₀).symm
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    rw [add_sub_add_comm,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X]
    rw [coeff_mul_difference_general (polyEval_agree h p) (h i),hp,coeff_zero_polyEval]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.aeval_X, add_mul,Finset.sum_add_distrib]
    have h₀ : (∑ j, MvPolynomial.aeval a p * MvPolynomial.aeval a
        (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial ι ℂ)) *
        (coeff m (F j) - coeff m (H j))) =
        (coeff m (F i) - coeff m (H i)) * MvPolynomial.aeval a p := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        rw [MvPolynomial.pderiv_X_of_ne hj.symm,map_zero,mul_zero,zero_mul]
      · simp
    rw [show (fun i ↦ coeff 0 (F i)) = a by rfl, funext he]
    rw [h₀]
    rw [Finset.sum_mul]
    simp only [add_left_inj]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [Fintype ι] in
theorem JointAnalyticAt.polyEval {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {F : A → ι → Series} {t : A} (hF : ∀ i, JointAnalyticAt (fun t ↦ F t i) t)
    (p : MvPolynomial ι ℂ) : JointAnalyticAt (fun t ↦ MvPolynomial.aeval (F t) p) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro j z
    rw [show (fun q : A × ℂ ↦ coeff j (MvPolynomial.aeval (F q.1) (MvPolynomial.C c)) q.2) =
      (fun _ ↦ if j = 0 then c else 0) by
        funext q
        simp only [MvPolynomial.aeval_C,PowerSeries.algebraMap_apply,coeff_C]
        split_ifs <;> rfl]
    exact analyticAt_const
  | add p q hp hq =>
    intro j z
    exact ((hp j z).add (hq j z)).congr (Eventually.of_forall fun q ↦ by simp [Pi.add_apply])
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.aeval_X] using hp.mul (hF i)

end FormalNeighborhoods
