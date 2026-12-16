module

public import FormalNeighborhoods.DegreeNine.Cusp.Matrix
public import FormalNeighborhoods.Algebra.LaurentRecurrence
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal Laurent inversion of the cusp matrix

The inverse normalized cusp matrix has nonnegative order in each entry.
Its action on a Laurent vector preserves a common lower bound and is
triangular in the coefficient index.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (normalized_system_coeff)
open Matrix PowerSeries
open scoped Matrix

private theorem ofPowerSeries_orderTop_nonneg (P : PowerSeries ℚ) :
    (0 : WithTop ℤ) ≤ (HahnSeries.ofPowerSeries ℤ ℚ P).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro j hj
  change ((P : LaurentSeries ℚ)).coeff j = 0
  rw [PowerSeries.coeff_coe, ite_eq_left]
  exact_mod_cast hj

private theorem cuspMatrixSeries_det_unit {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m) (L : ℕ) :
    IsUnit (cuspMatrixSeries (m := m) L).det := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det, cuspMatrixSeries_constantCoeff hm L, Matrix.det_one]
  exact isUnit_one

/-- Every entry of the inverse normalized cusp matrix is a power series in the ramified cusp
coordinate. -/
theorem cuspMatrixLaurent_inv_orderTop_nonneg {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m) (L : ℕ)
    (p j : Fin (9*m)) : (0 : WithTop ℤ) ≤ (((cuspMatrixLaurent L)⁻¹) p j).orderTop := by
  let P := cuspMatrixSeries (m := m) L
  let f := HahnSeries.ofPowerSeries ℤ ℚ
  have hP : IsUnit P.det := cuspMatrixSeries_det_unit hm L
  have hQ : f.mapMatrix P⁻¹ * f.mapMatrix P = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul P hP, map_one]
  have hM : IsUnit (f.mapMatrix P).det := by
    rw [← f.map_det]
    exact hP.map f
  have he : f.mapMatrix P⁻¹ = (f.mapMatrix P)⁻¹ := by
    have h := congrArg (fun A : Matrix (Fin (9*m)) (Fin (9*m)) (LaurentSeries ℚ) ↦
      A * (f.mapMatrix P)⁻¹) hQ
    simpa only [mul_assoc, Matrix.mul_nonsing_inv (f.mapMatrix P) hM, mul_one, one_mul] using h
  change (0 : WithTop ℤ) ≤ (((f.mapMatrix P)⁻¹) p j).orderTop
  rw [← he]
  exact ofPowerSeries_orderTop_nonneg _

/-- Subtracting the identity from the normalized Laurent matrix leaves only entries of strictly
positive order. -/
theorem cuspMatrixLaurent_residual_orderTop {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (L : ℕ) (p j : Fin (9*m)) : (1 : WithTop ℤ) ≤ ((cuspMatrixLaurent L-1) p j).orderTop := by
  let P := cuspMatrixSeries (m := m) L
  let f := HahnSeries.ofPowerSeries ℤ ℚ
  have hB : f.mapMatrix (P-1) = cuspMatrixLaurent L - 1 := by
    rw [map_sub, map_one]
  rw [← hB]
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro d hd
  have hd' : d < 1 := by exact_mod_cast hd
  by_cases h0 : d < 0
  · exact HahnSeries.le_orderTop_iff_forall.mp (ofPowerSeries_orderTop_nonneg ((P-1) p j)) _ (by exact_mod_cast h0)
  · have he : d = 0 := by omega
    subst d
    change (HahnSeries.ofPowerSeries ℤ ℚ ((P-1) p j)).coeff (↑(0 : ℕ) : ℤ) = 0
    rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h := cuspMatrixSeries_constantCoeff hm L
    change (PowerSeries.constantCoeff (R := ℚ)).mapMatrix P = 1 at h
    have hh : (PowerSeries.constantCoeff (R := ℚ)).mapMatrix (P-1) = 0 := by
      rw [map_sub, h, map_one, sub_self]
    exact congrFun (congrFun hh p) j

/-- Inverting the normalized cusp matrix does not lower a common Laurent
order bound on the right-hand side. -/
theorem cuspMatrixLaurent_solution_orderTop {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (L : ℕ) {l : ℤ} {R : Fin (9*m) → LaurentSeries ℚ} (hR : ∀ j, (l : WithTop ℤ) ≤ (R j).orderTop)
    (p : Fin (9*m)) : (l : WithTop ℤ) ≤ (((cuspMatrixLaurent L)⁻¹ *ᵥ R) p).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro d hd
  change (∑ j, (cuspMatrixLaurent L)⁻¹ p j * R j).coeff d = 0
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hA := cuspMatrixLaurent_inv_orderTop_nonneg hm L p j
  have h := HahnSeries.orderTop_add_le_mul (x := ((cuspMatrixLaurent L)⁻¹ p j)) (y := R j)
  have hB := (add_le_add hA (hR j)).trans h
  exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hd.trans_le (by simpa only [zero_add] using hB))

/-- Each Laurent coefficient of the normalized system is its right-hand-side coefficient minus a
convolution with strictly earlier solution coefficients. -/
theorem cuspMatrixLaurent_solution_coeff {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (L : ℕ) {l : ℤ} {R : Fin (9*m) → LaurentSeries ℚ} (hR : ∀ j, (l : WithTop ℤ) ≤ (R j).orderTop)
    (p : Fin (9*m)) (d : ℤ) :
    let X := (cuspMatrixLaurent L)⁻¹ *ᵥ R
    (X p).coeff d = (R p).coeff d -
      ∑ j, ∑ e ∈ Finset.Icc 1 (d-l), ((cuspMatrixLaurent L-1) p j).coeff e * (X j).coeff (d-e) := by
  intro X
  apply normalized_system_coeff (cuspMatrixLaurent_residual_orderTop hm L)
    (cuspMatrixLaurent_solution_orderTop hm L hR) _ p d
  rw [show (1+(cuspMatrixLaurent L-1)) = cuspMatrixLaurent L by abel]
  change cuspMatrixLaurent L *ᵥ ((cuspMatrixLaurent L)⁻¹ *ᵥ R) = R
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (cuspMatrixLaurent_det_ne_zero hm L)),
    Matrix.one_mulVec]

end DegreeNine
