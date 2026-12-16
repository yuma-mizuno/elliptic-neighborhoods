module

import TauCeti.Data.Nat.Choose.Cast
import TauCeti.Algebra.BigOperators.Finset.Range
public import FormalNeighborhoods.Polar.Entire
import Mathlib.Data.Nat.Choose.Sum

/-! The mixed Leibniz rule on pole numerators and its exponential. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm Finset
variable {d : Data} {H U V : Series}

theorem poleD_mul (eU : Entire U) (eV : Entire V) :
    liftCoeff poleDerivative (U*V) =
      liftCoeff poleDerivative U * V + U * liftCoeff poleDerivative V := by
  ext j z
  simp only [liftCoeff, coeff_mk, poleDerivative, map_add, coeff_mul, Pi.add_apply,
    Finset.sum_apply, Pi.mul_apply]
  rw [deriv_sum (fun p _ ↦ ((eU p.1 z).differentiableAt.mul (eV p.2 z).differentiableAt)),
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [deriv_mul (eU p.1 z).differentiableAt (eV p.2 z).differentiableAt]
  ring

theorem euler_mul (U V : Series) : euler (U*V) = euler U * V + U * euler V := by
  rw [euler, Derivation.leibniz, euler, euler, smul_eq_mul, smul_eq_mul]
  ring

theorem ad_mul (H : Series) (a b : ℕ) (eU : Entire U) (eV : Entire V) :
    ad poleDerivative (a+b) H (U*V) =
      ad poleDerivative a H U * V + U * ad poleDerivative b H V := by
  simp only [ad, euler_mul, poleD_mul eU eV, nsmul_eq_mul, Nat.cast_add]
  ring

theorem Entire.iterate_ad (eH : Entire H) (eU : Entire U) (a i : ℕ) :
    Entire ((ad poleDerivative a H)^[i] U) := by
  induction i with
  | zero => exact eU
  | succ i ih => rw [Function.iterate_succ_apply']; exact eH.adPole ih a

theorem ad_sum {ι : Type} (s : Finset ι) (G : ι → Series) (eG : ∀ i, Entire (G i))
    (H : Series) (a : ℕ) :
    ad poleDerivative a H (∑ i ∈ s, G i) = ∑ i ∈ s, ad poleDerivative a H (G i) := by
  have e : euler (∑ i ∈ s, G i) = ∑ i ∈ s, euler (G i) := by
    ext j
    simp [coeff_euler, mul_sum]
  have h : liftCoeff poleDerivative (∑ i ∈ s, G i) = ∑ i ∈ s, liftCoeff poleDerivative (G i) := by
    ext j z
    simp only [liftCoeff, coeff_mk, poleDerivative, map_sum, Finset.sum_apply]
    rw [deriv_sum (fun i _ ↦ (eG i j z).differentiableAt), Finset.sum_div]
  simp only [ad, h, e, Finset.mul_sum, Finset.smul_sum, Finset.sum_sub_distrib, mul_sub]

theorem ad_nsmul (H : Series) (a b : ℕ) (eU : Entire U) :
    ad poleDerivative a H (b • U) = b • ad poleDerivative a H U := by
  simpa using ad_sum (range b) (fun _ ↦ U) (fun _ ↦ eU) H a

theorem Entire.nat_smul {U : Series} (eU : Entire U) (m : ℕ) : Entire (m • U) := by
  intro j z
  rw [map_nsmul, nsmul_eq_mul]
  exact analyticAt_const.mul (eU j z)

private theorem iterate_product (a b : ℕ) (eH : Entire H) (eU : Entire U) (eV : Entire V) (j : ℕ) :
    (ad poleDerivative (a+b) H)^[j] (U*V) =
      ∑ p ∈ antidiagonal j, j.choose p.1 •
        ((ad poleDerivative a H)^[p.1] U * (ad poleDerivative b H)^[p.2] V) := by
  let D := ad poleDerivative a H
  let E := ad poleDerivative b H
  have ent (i k : ℕ) : Entire (D^[i] U * E^[k] V) :=
    (eH.iterate_ad eU a i).mul (eH.iterate_ad eV b k)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (M := Series) (fun i j ↦ D^[i] U * E^[j] V) j,
      Function.iterate_succ_apply' (ad poleDerivative (a+b) H), ih]
    have hh := ad_sum (antidiagonal j)
      (fun p : ℕ × ℕ ↦ j.choose p.1 • (D^[p.1] U * E^[p.2] V))
      (fun p ↦ (ent p.1 p.2).nat_smul _) H (a+b)
    rw [hh, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [ad_nsmul _ _ _ (ent p.1 p.2), ad_mul H a b (eH.iterate_ad eU a p.1)
      (eH.iterate_ad eV b p.2), nsmul_add, add_comm, Function.iterate_succ_apply',
      Function.iterate_succ_apply', j.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm]

theorem sum_antidiagonal_eq_sum_square {A : Type*} [AddCommMonoid A]
    (m : ℕ) (f : ℕ × ℕ → A) (hf : ∀ p : ℕ × ℕ, m < p.1 + p.2 → f p = 0) :
    ∑ k ∈ range (m + 1), ∑ p ∈ antidiagonal k, f p =
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), f (i, j) := by
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact TauCeti.sum_range_triangle (m+1) (fun i j ↦ f (i,j)) (fun i j h ↦ hf (i,j) h)

/-- The `i`th iterate of the polar Hamiltonian derivation divided by `i!`, as it occurs in the
flow. -/
def divided (a : ℕ) (H U : Series) (i : ℕ) : Series :=
  (i.factorial : ℚ)⁻¹ • (ad poleDerivative a H)^[i] U

private theorem divided_mul (a b : ℕ) (eH : Entire H) (eU : Entire U) (eV : Entire V) (i : ℕ) :
    divided (a+b) H (U*V) i =
      ∑ p ∈ antidiagonal i, divided a H U p.1 * divided b H V p.2 := by
  unfold divided
  rw [iterate_product a b eH eU eV, smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_mul_smul_comm,
    Nat.inv_factorial_mul_choose _ _ _ (mem_antidiagonal.mp hp)]

private theorem divided_order (a : ℕ) (hH : coeff 0 H = 0) (U : Series) (i j : ℕ) (hj : j < i) :
    coeff j (divided a H U i) = 0 := by
  rw [divided, coeff_smul, coeff_iterate_ad_eq_zero poleDerivative poleDerivative_zero a H U hH i j hj,
    smul_zero]

theorem poleFlow_jet (a : ℕ) (hH : coeff 0 H = 0) (U : Series) (m : ℕ) :
    AgreeBelow (m+1) (poleFlow a H U) (∑ i ∈ range (m+1), divided a H U i) := by
  intro j hj
  change coeff j (flow poleDerivative a H U) = _
  rw [coeff_flow, map_sum]
  simp only [divided, coeff_smul]
  exact sum_subset (range_mono (by omega)) fun i _ hi ↦ by
    rw [coeff_iterate_ad_eq_zero poleDerivative poleDerivative_zero a H U hH i j
      (by simp only [mem_range] at hi; omega), smul_zero]

theorem poleFlow_mul (a b : ℕ) (eH : Entire H) (eU : Entire U) (eV : Entire V)
    (hH : coeff 0 H = 0) :
    poleFlow (a+b) H (U*V) = poleFlow a H U * poleFlow b H V := by
  apply PowerSeries.ext
  intro m
  have hm := Nat.lt_succ_self m
  rw [poleFlow_jet (a+b) hH _ m m hm, ((poleFlow_jet a hH U m).mul (poleFlow_jet b hH V m)) m hm]
  simp only [divided_mul a b eH eU eV, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_antidiagonal_eq_sum_square
  intro p hp
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hq := Finset.mem_antidiagonal.mp hq
  by_cases e : q.1 < p.1
  · rw [divided_order a hH U _ _ e, zero_mul]
  · rw [divided_order b hH V p.2 q.2 (by omega), mul_zero]

theorem poleStandardStep_mul (h : Walls d) (ss : List ℚ) (a b : ℕ) {U V : Series}
    (eU : Entire U) (eV : Entire V) :
    poleStandardStep h ss (a+b) (U*V) = poleStandardStep h ss a U * poleStandardStep h ss b V := by
  induction ss with
  | nil =>
    change deckNumerator d (a+b) (U*V) = deckNumerator d a U * deckNumerator d b V
    ext m z
    simp only [coeff_mul, coeff_mk, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add, pow_add]
    ring
  | cons s ss ih =>
    simp only [poleStandardStep_cons, ih]
    exact poleFlow_mul a b (entire_wall h s) (eU.poleStandardStep h ss a)
      (eV.poleStandardStep h ss b) (coeff_wall_zero h s)

end FormalNeighborhoods
