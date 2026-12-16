module

public import FormalNeighborhoods.Formal.Chart.Calculus
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Polynomial expressions and Taylor pullback -/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries MvPolynomial

/-- Entire coefficients are preserved by evaluation of a polynomial in entire series. -/
theorem Entire.aeval_polynomial {ι : Type*} (F : ι → Series) (hF : ∀ i, Entire (F i))
    (p : MvPolynomial ι ℂ) : Entire (aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro j z
    rw [aeval_C, PowerSeries.algebraMap_apply]
    change AnalyticAt ℂ (coeff j (PowerSeries.C (fun _ ↦ a))) z
    rw [PowerSeries.coeff_C]
    split_ifs <;> exact analyticAt_const
  | add p q hp hq =>
    intro j z
    rw [map_add, map_add]
    exact (hp j z).add (hq j z)
  | mul_X p i hp => simpa only [map_mul, aeval_X] using hp.mul (hF i)

/-- Taylor pullback commutes with polynomial evaluation for entire coefficients. -/
theorem Series.pull_aeval_entire {ι : Type*} {Z V : Series} (hV : coeff 0 V = 0)
    (F : ι → Series) (hF : ∀ i, Entire (F i)) (p : MvPolynomial ι ℂ) :
    pull Z V (aeval F p) = aeval (fun i ↦ pull Z V (F i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, PowerSeries.algebraMap_apply]
    exact pull_scalar Z V a
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    ext j z
    exact pull_add_at (fun k ↦ Entire.aeval_polynomial F hF p k _)
      (fun k ↦ Entire.aeval_polynomial F hF q k _) j
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X,
      pull_mul_entire hV (Entire.aeval_polynomial F hF p) (hF i), hp]

/-- Homogeneity also allows a common factor from the target algebra. -/
theorem aeval_mul_common {R S ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {p : MvPolynomial ι R} {n : ℕ} (hp : p.IsHomogeneous n) (s : S) (x : ι → S) :
    aeval (fun i ↦ s * x i) p = s ^ n * aeval x p := by
  classical
  simp only [aeval_def, eval₂_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hp.degree_eq_sum_deg_support hj]
  ring

end FormalNeighborhoods