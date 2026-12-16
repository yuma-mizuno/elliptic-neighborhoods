module

public import FormalNeighborhoods.Formal.SubstitutionOrder
public import FormalNeighborhoods.Polar.PoleAlgebra

/-!
# Transverse order of Hamiltonian wall flows

A Hamiltonian of positive transverse order raises the order of its input. The first coefficient altered by the flow is determined by the single Hamiltonian derivation.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem ad_order {H F : Series} {m k : ℕ} (a : ℕ) (hH : AgreeBelow m H 0)
    (hF : AgreeBelow k F 0) : AgreeBelow (m+k) (ad poleDerivative a H F) 0 := by
  have hE {P : Series} {n : ℕ} (he : AgreeBelow n P 0) : AgreeBelow n (euler P) 0 :=
    fun j hj ↦ by rw [coeff_euler, he j hj, map_zero, mul_zero]
  have hL {P : Series} {n : ℕ} (he : AgreeBelow n P 0) : AgreeBelow n (liftCoeff poleDerivative P) 0 :=
    fun j hj ↦ by rw [liftCoeff, coeff_mk, he j hj, map_zero, poleDerivative_zero]
  have hP : AgreeBelow k (euler F - a • F) 0 := fun j hj ↦ by
    rw [map_sub, hE hF j hj, map_nsmul, hF j hj, map_zero, nsmul_zero, sub_self]
  have he := (order_mul (hE hH) (hL hF)).sub (order_mul (hL hH) hP)
  simpa only [ad, sub_self] using he

theorem iterate_ad_order {H F : Series} {m k : ℕ} (a i : ℕ) (hH : AgreeBelow m H 0)
    (hF : AgreeBelow k F 0) : AgreeBelow (i*m+k) ((ad poleDerivative a H)^[i] F) 0 := by
  induction i with
  | zero => simpa only [zero_mul, zero_add, Function.iterate_zero_apply] using hF
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, add_assoc, add_left_comm (i*m)]
    exact ad_order a hH ih

theorem poleFlow_leading {H F : Series} {m k : ℕ} (a : ℕ) (hm : 0 < m)
    (hH : AgreeBelow m H 0) (hF : AgreeBelow k F 0) :
    AgreeBelow (m+k+1) (poleFlow a H F) (F + ad poleDerivative a H F) := by
  intro j hj
  change coeff j (flow poleDerivative a H F) = _
  rw [coeff_flow, map_add]
  cases j with
  | zero =>
    have h := ad_order a hH hF 0 (by omega)
    rw [← coeff_flow, h, map_zero, add_zero, coeff_flow_zero]
  | succ j =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have he (i : ℕ) : coeff (j+1) ((ad poleDerivative a H)^[i+2] F) = 0 := by
      rw [iterate_ad_order a (i + 2) hH hF _ (by have hm' := Nat.zero_lt_of_lt hm; nlinarith), map_zero]
    simp only [he, smul_zero, Finset.sum_const_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, one_smul, Function.iterate_zero_apply, Function.iterate_one]
    exact add_comm _ _

theorem poleFlow_identity_below {H F : Series} {m k : ℕ} (a : ℕ) (hm : 0 < m)
    (hH : AgreeBelow m H 0) (hF : AgreeBelow k F 0) : AgreeBelow (m+k) (poleFlow a H F) F := by
  intro j hj
  rw [poleFlow_leading a hm hH hF j (by omega), map_add, ad_order a hH hF j hj, map_zero, add_zero]

theorem adPole_input_raises {H F G : Series} {m k : ℕ} (a : ℕ) (hH : AgreeBelow m H 0)
    (eF : Entire F) (eG : Entire G) (hFG : AgreeBelow k F G) :
    AgreeBelow (m+k) (ad poleDerivative a H F) (ad poleDerivative a H G) := by
  apply agreeBelow_sub_zero_iff.mp
  rw [← adPole_sub eF eG]
  exact ad_order a hH (agreeBelow_sub_zero_iff.mpr hFG)

end FormalNeighborhoods
