module

public import FormalNeighborhoods.Polar.Product
public import FormalNeighborhoods.Polar.Periodic
public import FormalNeighborhoods.Polar.Wall.Difference
import TauCeti.Analysis.Fourier.Decay

/-! The transverse residue vanishes on Hamiltonian derivatives.
It is consequently invariant under every wall and the full period. -/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm MeasureTheory
variable {d : Data} {H U : Series}

private theorem poleD_euler (eH : Entire H) :
    liftCoeff poleDerivative (euler H) = euler (liftCoeff poleDerivative H) := by
  ext j z
  simp only [liftCoeff, coeff_mk, coeff_euler, Pi.mul_apply, Pi.natCast_apply, poleDerivative]
  change deriv (fun w ↦ (j : ℂ) * coeff j H w) z / kappa = _
  rw [deriv_const_mul _ (eH j z).differentiableAt, mul_div_assoc]

theorem coeff_ad_residue (a : ℕ) (eH : Entire H) (eU : Entire U) :
    coeff a (ad poleDerivative a H U) = poleDerivative (coeff a (euler H * U)) := by
  have he : ad poleDerivative a H U = liftCoeff poleDerivative (euler H * U) -
      euler (liftCoeff poleDerivative H * U) + a • (liftCoeff poleDerivative H * U) := by
    rw [ad, poleD_mul eH.euler eU, poleD_euler eH, euler_mul]
    simp only [nsmul_eq_mul]
    ring
  rw [he, map_add, map_sub, coeff_euler, map_nsmul, nsmul_eq_mul, sub_add_cancel,
    liftCoeff, coeff_mk]

theorem transverseCT_ad (a : ℕ) (eH : Entire H) (eU : Entire U)
    (pH : PeriodicSeries H) (pU : PeriodicSeries U) :
    transverseCT a (ad poleDerivative a H U) = 0 := by
  rw [transverseCT, coeff_ad_residue a eH eU]
  exact integral_poleDerivative_zero ((eH.euler.mul eU) a) ((pH.euler.mul pU) a)

theorem transverseCT_poleFlow (a : ℕ) (eH : Entire H) (eU : Entire U)
    (pH : PeriodicSeries H) (pU : PeriodicSeries U) :
    transverseCT a (poleFlow a H U) = transverseCT a U := by
  let G (i : ℕ) := (ad poleDerivative a H)^[i] U
  have eG (i : ℕ) : Entire (G i) := eH.iterate_ad eU a i
  have pG (i : ℕ) : PeriodicSeries (G i) := by
    induction i with
    | zero => exact pU
    | succ i ih => unfold G; rw [Function.iterate_succ_apply']; exact pH.adPole ih a
  let c (i : ℕ) := algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹
  have e (z : ℂ) : coeff a (poleFlow a H U) z =
      ∑ i ∈ Finset.range (a+1), c i * coeff a (G i) z := by
    change coeff a (flow poleDerivative a H U) z = _
    simp only [coeff_flow, Finset.sum_apply, Algebra.smul_def]
    rfl
  have hc (i : ℕ) : Continuous (fun t : ℝ ↦ c i * coeff a (G i) (t : ℂ)) :=
    continuous_const.mul (((eG i).continuous a).comp Complex.continuous_ofReal)
  rw [transverseCT]
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun i (t : ℝ) ↦ c i * coeff a (G i) (t : ℂ))
    (fun i _ ↦ (hc i).intervalIntegrable 0 1), Finset.sum_eq_single 0]
  · simp [c, G, transverseCT]
  · intro i _ hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [intervalIntegral.integral_const_mul]
    have hj : G (j+1) = ad poleDerivative a H (G j) := Function.iterate_succ_apply' _ _ _
    rw [hj, ← show transverseCT a (ad poleDerivative a H (G j)) =
      (∫ t : ℝ in 0..1, coeff a (ad poleDerivative a H (G j)) (t : ℂ)) from rfl,
      transverseCT_ad a eH (eG j) pH (pG j), mul_zero]
  · simp

theorem transverseCT_poleStandardStep (h : Walls d) (ss : List ℚ) (a : ℕ) {U : Series}
    (eU : Entire U) (pU : PeriodicSeries U) :
    transverseCT a (poleStandardStep h ss a U) = transverseCT a U := by
  induction ss with
  | nil =>
    have hp : Function.Periodic (coeff a U) ((1 : ℝ) : ℂ) := by simpa using pU a
    have hd : Differentiable ℂ (coeff a U) := fun z ↦ (eU a z).differentiableAt
    have e (z : ℂ) : coeff a (poleStandardStep h [] a U) z = coeff a U (z + d.τ) := by
      change coeff a (deckNumerator d a U) z = _
      rw [coeff_mk, ← mul_pow, mul_inv_cancel₀ (d.factor_nonzero _ _), one_pow, one_mul]
    unfold transverseCT
    simp_rw [e]
    exact hp.intervalIntegral_comp_add_eq_of_differentiable hd d.τ
  | cons s ss ih =>
    rw [poleStandardStep_cons, transverseCT_poleFlow a (entire_wall h s)
      (eU.poleStandardStep h ss a) (periodic_wall h s) (pU.poleStandardStep h ss a), ih]

end FormalNeighborhoods
