module

public import FormalNeighborhoods.DegreeNine.Theta.Kernel
public import FormalNeighborhoods.Theta.Product

/-! The unary kernel is the Fourier convolution of the two theta sections. -/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods
local notation "e" => Function.Periodic.qParam 1

private theorem convolution (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : ℤ) :
    HasSum (fun p : ℤ ↦
      (if p % (a : ℤ) = i.val then e (τ * (p : ℂ)^2 / (2 * a)) else 0) *
      (if (k-p) % (b : ℤ) = j.val then e (τ * ((k-p : ℤ) : ℂ)^2 / (2 * b)) else 0))
      (TauCeti.twistedFourierCoeff 0
        (fun z ↦ (theta τ hτ i).val z * (theta τ hτ j).val z) k) := by
  let d : Data := ⟨1, Nat.one_pos, τ, hτ⟩
  have H := sigma_product_coefficient d a b (i.cast (Nat.one_mul a).symm)
    (j.cast (Nat.one_mul b).symm) k
  simpa [thetaTerm, sigma, d, theta, gaussian, Function.Periodic.qParam, kappa,
    mul_div_assoc, mul_assoc] using H

/-- The product coefficient of two theta sections is the sum of a unary Gaussian over the
integers satisfying both input residue constraints. -/
theorem unary_theta (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    HasSum (fun l : ℤ ↦
      if l ≡ i.val [ZMOD a] ∧ (k.val : ℤ) - l ≡ j.val [ZMOD b] then
        e (τ * (((a : ℂ) + b) * l - a * (k.val : ℂ))^2 / (2 * a * b * ((a : ℂ) + b)))
      else 0) (kernel τ i j k) := by
  rw [kernel, dite_eq_left hτ]
  dsimp only
  rw [TauCeti.thetaSectionsBasis_repr_apply]
  refine ((convolution τ hτ i j k.val).div_const (gaussian τ (a+b) k.val)).congr_fun fun l ↦ ?_
  have hi : (i.val : ℤ) < a := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < b := by exact_mod_cast j.isLt
  simp only [Int.ModEq, Int.emod_eq_of_lt (by positivity) hi,
    Int.emod_eq_of_lt (by positivity) hj]
  split_ifs with h h' h'' <;> simp_all only [and_self, not_true_eq_false, and_false,
    false_and, zero_mul, mul_zero, zero_div]
  simp only [gaussian, Function.Periodic.qParam, Complex.ofReal_one, div_one,
    ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  push_cast
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
  have hab : (a : ℂ) + b ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr k.pos.ne'
  field_simp
  ring

end DegreeNine
