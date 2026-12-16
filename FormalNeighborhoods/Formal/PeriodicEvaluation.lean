module

public import FormalNeighborhoods.Polar.Periodic

/-!
# Polynomial evaluation of periodic series

Evaluating a multivariate polynomial in periodic series preserves the
period of every coefficient. This applies both to equations of the cone
and to polynomial sections on a cubic.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries

/-- Polynomial expressions in series of period one still have period one. -/
theorem PeriodicSeries.aeval_polynomial {ι : Type*} (F : ι → Series)
    (hF : ∀ i, PeriodicSeries (F i)) (p : MvPolynomial ι ℂ) :
    PeriodicSeries (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro j z
    rw [MvPolynomial.aeval_C, PowerSeries.algebraMap_apply]
    change coeff j (C (fun _ ↦ a)) (z + 1) = coeff j (C (fun _ ↦ a)) z
    rw [coeff_C]
    split_ifs <;> rfl
  | add p q hp hq =>
    intro j z
    simp only [map_add, Pi.add_apply, hp j z, hq j z]
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul (hF i)

end FormalNeighborhoods
