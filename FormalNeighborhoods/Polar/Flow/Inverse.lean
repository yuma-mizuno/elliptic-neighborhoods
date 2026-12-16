module

import TauCeti.Data.Nat.Choose.Cast
public import FormalNeighborhoods.Polar.Linear
import Mathlib.Data.Nat.Choose.Sum

/-!
# Inverse polar flows

Changing the sign of the Hamiltonian inverts its polar flow under the positive-order hypothesis that defines the formal exponential.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm Finset Function

private theorem divided_neg_wall (a : ℕ) {H U : Series} (eH : Entire H) (eU : Entire U) (i : ℕ) :
    divided a (-H) U i = ((-1 : ℚ)^i) • divided a H U i := by
  have he (k : ℕ) : (ad poleDerivative a (-H))^[k] U = ((-1 : ℂ)^k) • (ad poleDerivative a H)^[k] U := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ad_neg_left, ih,
        ad_complex_smul H a (eH.iterate_ad eU a k), pow_succ, neg_smul, mul_neg, mul_one]
  have hc : ((-1 : ℂ)^i) = (((-1 : ℚ)^i : ℚ) : ℂ) := by push_cast; rfl
  simp only [divided, he, hc, Rat.cast_smul_eq_qsmul]
  rw [smul_comm]

private theorem divided_double (a : ℕ) {H : Series} (eH : Entire H)
    {U : Series} (eU : Entire U) (c : ℚ) (i j : ℕ) :
    divided a H (c • (ad poleDerivative a H)^[j] U) i =
      ((i.factorial : ℚ)⁻¹ * c) • (ad poleDerivative a H)^[i+j] U := by
  let A := ad poleDerivative a H
  have hIter (n : ℕ) : A^[n] (c • A^[j] U) = c • A^[n+j] U := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.succ_add, Function.iterate_succ_apply']
      unfold A
      rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ,
        ad_complex_smul H a (eH.iterate_ad eU a (n+j))]
  unfold divided
  change (i.factorial : ℚ)⁻¹ • A^[i] (c • A^[j] U) = _
  rw [hIter, smul_smul]

private theorem entire_divided (a : ℕ) {H U : Series} (eH : Entire H) (eU : Entire U) (i : ℕ) :
    Entire (divided a H U i) := by
  unfold divided
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact (eH.iterate_ad eU a i).smul _

/-- Opposite wall Hamiltonians induce inverse maps on entire pole numerators. -/
theorem poleFlow_inverse (a : ℕ) {H U : Series} (eH : Entire H) (eU : Entire U)
    (hH : coeff 0 H = 0) : poleFlow a H (poleFlow a (-H) U) = U := by
  apply PowerSeries.ext
  intro m
  have hm := Nat.lt_succ_self m
  have hz : coeff 0 (-H) = 0 := by rw [map_neg, hH, neg_zero]
  have hAgree : AgreeBelow (m+1) (poleFlow a H (poleFlow a (-H) U))
      (poleFlow a H (∑ i ∈ range (m+1), divided a (-H) U i)) :=
    AgreeBelow.flow (D := poleDerivative) (a := a) (fun _ _ ↦ rfl) (poleFlow_jet a hz U m)
  rw [hAgree m hm]
  change coeff m (poleFlow a H (∑ i ∈ range (m+1), divided a (-H) U i)) = coeff m U
  have eN : Entire (-H) := fun j z ↦ by
    rw [map_neg]
    exact (eH j z).neg
  rw [poleFlow_sum a eH _ _ (fun i ↦ entire_divided a eN eU i), map_sum]
  simp_rw [poleFlow_jet a hH _ m m hm, map_sum, divided_neg_wall a eH eU]
  have hD (i j : ℕ) :
      coeff m (divided a H (((-1 : ℚ)^i) • divided a H U i) j) =
        ((j.factorial : ℚ)⁻¹ * (((-1 : ℚ)^i) * (i.factorial : ℚ)⁻¹)) •
          coeff m ((ad poleDerivative a H)^[j+i] U) := by
    have hIn : ((-1 : ℚ)^i) • divided a H U i =
        (((-1 : ℚ)^i) * (i.factorial : ℚ)⁻¹) • (ad poleDerivative a H)^[i] U := by
      rw [divided, smul_smul]
    rw [hIn, divided_double a eH eU, coeff_smul]
  simp_rw [hD]
  let f (p : ℕ × ℕ) := ((p.2.factorial : ℚ)⁻¹ * (((-1 : ℚ)^p.1) * (p.1.factorial : ℚ)⁻¹)) •
    coeff m ((ad poleDerivative a H)^[p.2+p.1] U)
  change ∑ i ∈ range (m+1), ∑ j ∈ range (m+1), f (i,j) = _
  rw [← sum_antidiagonal_eq_sum_square m f (fun p hp ↦ by
    dsimp [f]
    rw [coeff_iterate_ad_eq_zero poleDerivative poleDerivative_zero a H U hH _ _ (by omega), smul_zero])]
  have hTerm (k : ℕ) (p : ℕ × ℕ) (hp : p ∈ antidiagonal k) :
      f p = ((-1 : ℚ)^p.1 * (k.factorial : ℚ)⁻¹ * k.choose p.1) •
        coeff m ((ad poleDerivative a H)^[k] U) := by
    dsimp [f]
    rw [add_comm p.2, mem_antidiagonal.mp hp]
    congr 1
    rw [mul_assoc, Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp)]
    ring
  conv_lhs =>
    congr
    · rfl
    · intro k
      rw [sum_congr rfl (hTerm k), ← sum_smul]
  have hScalar (k : ℕ) : ∑ p ∈ antidiagonal k,
      (-1 : ℚ)^p.1 * (k.factorial : ℚ)⁻¹ * k.choose p.1 = if k = 0 then 1 else 0 := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ : ℕ ↦
      (-1 : ℚ)^i * (k.factorial : ℚ)⁻¹ * k.choose i)]
    simp_rw [mul_right_comm _ (k.factorial : ℚ)⁻¹]
    rw [← sum_mul]
    have hAlt := Int.alternating_sum_range_choose (n := k)
    have hCast := congrArg (fun z : ℤ ↦ (z : ℚ)) hAlt
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Int.cast_ite, Int.cast_zero] at hCast
    rw [hCast]
    split_ifs with hk <;> simp [hk]
  simp_rw [hScalar]
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Ordered product of the wall flows acting on a pole numerator. -/
abbrev foldWalls {d : Data} (h : Walls d) (a : ℕ)
    (ss : List ℚ) (U : Series) :=
  ss.foldr (fun s : ℚ ↦ poleFlow a (wall h s)) U

/-- Ordered product of the flows with negated Hamiltonians, in the given order. -/
abbrev foldInverseWalls {d : Data} (h : Walls d) (a : ℕ)
    (ss : List ℚ) (U : Series) :=
  ss.foldr (fun s : ℚ ↦ poleFlow a (-wall h s)) U

private theorem foldInverse_entire {d : Data} (h : Walls d) (a : ℕ)
    (ss : List ℚ) {U : Series} (eU : Entire U) : Entire (foldInverseWalls h a ss U) := by
  induction ss with
  | nil => exact eU
  | cons s ss ih =>
    have eB : Entire (-wall h s) := fun j z ↦ by
      rw [map_neg]
      exact (entire_wall h s j z).neg
    exact eB.poleFlow ih a

/-- Reversing the list and changing all signs inverts the ordered product. -/
theorem foldWalls_inverse {d : Data} (h : Walls d) (a : ℕ)
    (ss : List ℚ) {U : Series} (eU : Entire U) :
    foldWalls h a ss.reverse (foldInverseWalls h a ss U) = U := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [poleFlow_inverse a (entire_wall h s) (foldInverse_entire h a ss eU) (coeff_wall_zero h s)]
    exact ih

end FormalNeighborhoods
