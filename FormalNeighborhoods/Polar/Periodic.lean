module

public import FormalNeighborhoods.Polar.Entire
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Periodicity of polar series

Periodicity in the affine coordinate is preserved coefficientwise by the Hamiltonian derivation, the wall flow, and the full standard action.
-/

public section
noncomputable section
namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem PeriodicSeries.sub {U V : Series} (hU : PeriodicSeries U) (hV : PeriodicSeries V) :
    PeriodicSeries (U - V) := by
  intro j z
  simp only [map_sub, Pi.sub_apply, hU j z, hV j z]

theorem PeriodicSeries.mul {U V : Series} (hU : PeriodicSeries U) (hV : PeriodicSeries V) :
    PeriodicSeries (U * V) := by
  intro j z
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply, hU _ z, hV _ z]

private theorem PeriodicSeries.lift_poleDerivative {U : Series} (hU : PeriodicSeries U) :
    PeriodicSeries (liftCoeff poleDerivative U) := by
  intro j z
  simp only [liftCoeff, coeff_mk, poleDerivative]
  have he : (fun z : ℂ ↦ coeff j U (z+1)) = coeff j U := funext (hU j)
  rw [← deriv_comp_add_const, he]

theorem PeriodicSeries.euler {U : Series} (hU : PeriodicSeries U) :
    PeriodicSeries (euler U) := by
  intro j z
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, hU j z]

private theorem PeriodicSeries.nsmul {U : Series} (hU : PeriodicSeries U) (a : ℕ) :
    PeriodicSeries (a • U) := by
  intro j z
  simp only [map_nsmul, Pi.smul_apply, hU j z]

theorem PeriodicSeries.adPole {H U : Series} (hH : PeriodicSeries H)
    (hU : PeriodicSeries U) (a : ℕ) : PeriodicSeries (ad poleDerivative a H U) :=
  (hH.euler.mul hU.lift_poleDerivative).sub (hH.lift_poleDerivative.mul (hU.euler.sub (hU.nsmul a)))

theorem PeriodicSeries.poleFlow {H U : Series} (hH : PeriodicSeries H) (hU : PeriodicSeries U)
    (a : ℕ) : PeriodicSeries (poleFlow a H U) := by
  have hit (i : ℕ) : PeriodicSeries ((ad poleDerivative a H)^[i] U) := by
    induction i with
    | zero => exact hU
    | succ i ih => rw [Function.iterate_succ_apply']; exact hH.adPole ih a
  intro j z
  change coeff j (flow poleDerivative a H U) (z+1) = coeff j (flow poleDerivative a H U) z
  simp only [coeff_flow, Finset.sum_apply, Pi.smul_apply, hit _ j z]

private theorem PeriodicSeries.deckNumerator {d : Data} {U : Series} (hU : PeriodicSeries U) (a : ℕ) :
    PeriodicSeries (deckNumerator d a U) := by
  intro j z
  have hperiod : d.factor (0, 1) (z+1) = d.factor (0, 1) z := by
    rw [Data.factor, Data.factor, TauCeti.thetaFactor_zero_one, TauCeti.thetaFactor_zero_one]
    conv_rhs =>
      rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (-(d.n : ℤ)),
        ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [coeff_mk, hperiod, add_right_comm z 1 d.τ, hU j (z+d.τ)]

theorem PeriodicSeries.poleStandardStep {d : Data} {U : Series} (hU : PeriodicSeries U)
    (h : Walls d) (ss : List ℚ) (a : ℕ) : PeriodicSeries (poleStandardStep h ss a U) := by
  induction ss with
  | nil => exact hU.deckNumerator a
  | cons s ss ih => exact (periodic_wall h s).poleFlow ih a

end FormalNeighborhoods
