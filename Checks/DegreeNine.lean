module

import Solution.MockModularity

/-!
# Checks of the degree-nine statements

The first example compares the named fields of a polar representative
with the four conditions on its coefficients and jet. The second checks
the Fourier indexing on the original component at height two. The phase
is −1/4 there, so the coefficient of index one multiplies q^(3/4).
-/

namespace DegreeNine

open PowerSeries

example (τ : ℂ) (w : Walls) (a : ℕ) (f : Sections τ a) (U : Series) :
    IsPolarRepresentative τ w a f U ↔
      Regular U ∧ coeff 0 U = f.val ∧ (∀ j > a, coeff j U = 0) ∧
        PowerSeries.jet (ℂ → ℂ) (a+1) (step τ w a a U) =
          PowerSeries.jet (ℂ → ℂ) (a+1) U := by
  constructor
  · intro h
    exact ⟨h.regular, h.leading, h.truncated, h.invariant⟩
  · rintro ⟨hr, hf, ht, hi⟩
    exact ⟨hr, hf, ht, hi⟩

example (τ : UpperHalfPlane) :
    HasSum (fun n : ℤ ↦
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (untwist (1 : Fin 2))).coeff n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) - 1/4) * (τ : ℂ)))
      (g τ 2 1) := by
  have hp : (phase 2 (1 : Fin 2).val : ℂ) = -(1/4) := by norm_num [phase]
  simpa only [hp, sub_eq_add_neg] using hasSum_fourier_g (1 : Fin 2) τ

#print axioms hasSum_fourier_g

end DegreeNine
