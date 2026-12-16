module

public import FormalNeighborhoods.Formal.Chart.Calculus
import FormalNeighborhoods.Polar.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-! # The linear update to a pullback jet -/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

private theorem positive_pow_order (U : Series) (hU : coeff 0 U = 0) (k : ℕ) :
    AgreeBelow k (U^k) 0 := by
  induction k with
  | zero => exact agreeBelow_zero _ _
  | succ k ih =>
    rw [pow_succ]
    exact order_mul ih ((agreeBelow_one_iff _ _).mpr (by simpa using hU))

private theorem perturb_pow_order {U U' : Series} (hU : coeff 0 U = 0)
    (hU' : coeff 0 U' = 0) {m : ℕ} (he : AgreeBelow m (U'-U) 0) (k : ℕ) :
    AgreeBelow (m+k) (U'^(k+1)-U^(k+1)) 0 := by
  induction k with
  | zero => simpa only [add_zero, zero_add, pow_one] using he
  | succ k ih =>
    have h : U'^(k+1+1)-U^(k+1+1) = (U'^(k+1)-U^(k+1))*U' + U^(k+1)*(U'-U) := by
      simp only [pow_succ _ (k+1)]
      ring
    rw [h]
    have h₂ := order_mul (positive_pow_order U hU (k+1)) he
    rw [add_comm (k+1) m] at h₂
    simpa only [add_zero, add_assoc] using (order_mul ih
      ((agreeBelow_one_iff _ _).mpr (by simpa using hU'))).add h₂

private theorem perturb_monomial_order {A A' B B' : Series}
    (hA : coeff 0 A = 0) (hA' : coeff 0 A' = 0)
    (hB : coeff 0 B = 0) (hB' : coeff 0 B' = 0) {m i j : ℕ}
    (h₁ : AgreeBelow m (A'-A) 0) (h₂ : AgreeBelow m (B'-B) 0)
    (h : 2 ≤ i+j) : coeff m (A'^i * B'^j) = coeff m (A^i * B^j) := by
  have he : A'^i * B'^j - A^i * B^j =
      (A'^i-A^i)*B'^j + A^i*(B'^j-B^j) := by ring
  have hleft : AgreeBelow (m+1) ((A'^i-A^i)*B'^j) 0 := by
    cases i with
    | zero => simp [AgreeBelow.refl]
    | succ i =>
      exact (order_mul (perturb_pow_order hA hA' h₁ i) (positive_pow_order B' hB' j)).mono (by omega)
  have hright : AgreeBelow (m+1) (A^i*(B'^j-B^j)) 0 := by
    cases j with
    | zero => simp [AgreeBelow.refl]
    | succ j =>
      exact (order_mul (positive_pow_order A hA i) (perturb_pow_order hB hB' h₂ j)).mono (by omega)
  have hcoeff := (hleft.add hright) m (Nat.lt_succ_self _)
  rw [← he, zero_add, map_sub, map_zero, sub_eq_zero] at hcoeff
  exact hcoeff

/-- Changing only the order-m coefficients of the two arguments changes the order-m pullback
by the two first derivatives along the boundary. -/
theorem Series.coeff_pull_linear_update {Z Z' V V' F : Series} {m : ℕ}
    (hm : 0 < m) (hZ : AgreeBelow m Z' Z) (hV : AgreeBelow m V' V)
    (hV₀ : coeff 0 V = 0) (z : ℂ) :
    coeff m (Series.pull Z' V' F) z - coeff m (Series.pull Z V F) z =
      deriv (coeff 0 F) (coeff 0 Z z) * (coeff m Z' z - coeff m Z z) +
        coeff 1 F (coeff 0 Z z) * (coeff m V' z - coeff m V z) := by
  let A := Z - C (coeff 0 Z)
  let A' := Z' - C (coeff 0 Z)
  have hA₀ : coeff 0 A = 0 := by simp [A]
  have hA₀' : coeff 0 A' = 0 := by
    dsimp only [A']
    rw [map_sub, coeff_zero_C, hZ 0 hm, sub_self]
  have hV₀' : coeff 0 V' = 0 := (hV 0 hm).trans hV₀
  have hgA : AgreeBelow m (A'-A) 0 := agreeBelow_sub_zero_iff.mpr (hZ.sub (AgreeBelow.refl _ _))
  have hgV : AgreeBelow m (V'-V) 0 := agreeBelow_sub_zero_iff.mpr hV
  have hA (z : ℂ) : coeff m A' z - coeff m A z = coeff m Z' z - coeff m Z z := by
    simp [A, A', coeff_C_of_ne_zero hm.ne']
  simp only [Series.pull, coeff_mk, hZ 0 hm, ← Finset.sum_sub_distrib, ← mul_sub]
  change ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
    (iteratedDeriv k (coeff j F) (coeff 0 Z z) / ↑k.factorial) *
      (coeff m (A'^k * V'^j) z - coeff m (A^k * V^j) z) = _
  let f₀ := deriv (coeff 0 F) (coeff 0 Z z) * (coeff m Z' z - coeff m Z z)
  let f₁ := coeff 1 F (coeff 0 Z z) * (coeff m V' z - coeff m V z)
  have ht (j k : ℕ) :
      (iteratedDeriv k (coeff j F) (coeff 0 Z z) / ↑k.factorial) *
        (coeff m (A'^k * V'^j) z - coeff m (A^k * V^j) z) =
      (if j=0 ∧ k=1 then f₀ else 0) + (if j=1 ∧ k=0 then f₁ else 0) := by
    by_cases h : 2 ≤ k+j
    · have he := perturb_monomial_order hA₀ hA₀' hV₀ hV₀' hgA hgV h
      rw [he, sub_self, mul_zero, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · have hor : (j=0 ∧ k=0) ∨ (j=0 ∧ k=1) ∨ (j=1 ∧ k=0) := by omega
      rcases hor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp
      · simp [f₀, hA z]
      · simp [f₁]
  simp_rw [ht, Finset.sum_add_distrib]
  have H0 : ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      (if j=0 ∧ k=1 then f₀ else 0) = f₀ := by
    rw [Finset.sum_eq_single 0]
    · simp only [true_and, Nat.sub_zero]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro j _ hj
        simp [hj]
      · simp [hm]
    · intro j _ hj
      simp [hj]
    · simp
  have H1 : ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      (if j=1 ∧ k=0 then f₁ else 0) = f₁ := by
    rw [Finset.sum_eq_single 1]
    · simp only [true_and, Nat.add_sub_cancel]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · simp [hm]
    · intro j _ hj
      simp [hj]
    · simp [hm]
  exact congrArg₂ (·+·) H0 H1

theorem PeriodicSeries.power {U : Series} (hU : PeriodicSeries U) (n : ℕ) :
    PeriodicSeries (U^n) := by
  induction n with
  | zero =>
    intro j z
    rw [pow_zero, coeff_one]
    split_ifs <;> rfl
  | succ n ih => simpa only [pow_succ] using ih.mul hU

/-- Pullbacks of periodic coefficients are periodic when the base coordinate has a periodic
shift away from its leading translation. -/
theorem Series.pull_periodic_of_shift {Z V F : Series} {t : ℂ}
    (hZ : coeff 0 Z = fun z ↦ z+t) (pZ : PeriodicSeries (Z-C (coeff 0 Z)))
    (pV : PeriodicSeries V) (pF : PeriodicSeries F) :
    PeriodicSeries (Series.pull Z V F) := by
  intro m z
  simp only [Series.pull, coeff_mk, hZ]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  rw [show z+1+t = (z+t)+1 by ring, (pF j).iteratedDeriv k (z+t)]
  have he := ((pZ.power k).mul (pV.power j)) m z
  simpa only [hZ] using congrArg (fun x ↦ iteratedDeriv k (coeff j F) (z+t) / ↑k.factorial * x) he

end FormalNeighborhoods