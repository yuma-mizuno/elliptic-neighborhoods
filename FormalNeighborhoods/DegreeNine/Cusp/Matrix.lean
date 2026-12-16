module

public import FormalNeighborhoods.Algebra.ZMod
public import FormalNeighborhoods.Analysis.LaurentSystem
public import FormalNeighborhoods.DegreeNine.Cusp.Parameters
import FormalNeighborhoods.Analysis.NormalTaylorSum

/-!
# The normalized cusp matrix

Each matrix entry is indexed by theta modes in a residue class and has a
quadratic exponent in the shift index. The matrix has identity constant term
and admits both an analytic realization and a power series over the rationals.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent)

open PowerSeries Filter Function
open scoped Topology

theorem cuspRowDifference_pos {m : ℕ} (hm : 0 < m) (p : ℕ) :
    0 < cuspRowDifference m p :=
  Nat.sub_pos_of_lt (Nat.mod_lt p hm)

theorem cuspRowDifference_le (m p : ℕ) : cuspRowDifference m p ≤ m := Nat.sub_le _ _

/-- The quadratic cusp exponent of a shift in the normalized bracket row, expressed in the
ramified coordinate. -/
def cuspRowExponent (m p ramification : ℕ) (h : ℤ) : ℕ :=
  ramification * (((cuspRowDifference m p : ℤ) + 9*((m : ℤ)-1)*h)^2 -
    (cuspRowDifference m p : ℤ)^2).toNat

theorem natAbs_le_cuspRowExponent {m : ℕ} (hm : 2 ≤ m) (p : ℕ)
    {ramification : ℕ} (hr : 0 < ramification) (h : ℤ) :
    h.natAbs ≤ cuspRowExponent m p ramification h := by
  let Δ : ℤ := cuspRowDifference m p
  let B : ℤ := 9*((m : ℤ)-1)
  have hB : 0 < B := by dsimp [B]; omega
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hD : 0 ≤ B-2*Δ-1 := by
    have hd : Δ ≤ (m : ℤ) := by
      change (cuspRowDifference m p : ℤ) ≤ (m : ℤ)
      exact_mod_cast cuspRowDifference_le m p
    dsimp [B]
    omega
  have hI : (h.natAbs : ℤ) ≤ (Δ+B*h)^2-Δ^2 := by
    by_cases h0 : h = 0
    · simp [h0]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [Int.ofNat_natAbs_of_nonpos hneg.le]
      have hB' : 0 ≤ B*(-h)-1 := by nlinarith [mul_nonneg hB.le (show 0 ≤ -h-1 by omega)]
      have hD' : 0 ≤ B*(-h)-2*Δ-1 := by nlinarith [mul_nonneg hB.le (show 0 ≤ -h-1 by omega)]
      nlinarith [mul_nonneg (show 0 ≤ -h by omega) hD',
        mul_nonneg (show 0 ≤ B-1 by omega)
          (mul_nonneg (show 0 ≤ -h by omega) (show 0 ≤ B*(-h)-2*Δ by omega))]
    · rw [Int.ofNat_natAbs_of_nonneg hpos.le]
      have hB' : 0 ≤ B*h-1 := by nlinarith [mul_nonneg hB.le (show 0 ≤ h-1 by omega)]
      nlinarith [mul_nonneg (show 0 ≤ B-1 by omega) (mul_nonneg hpos.le (show 0 ≤ B*h by positivity)),
        mul_nonneg hpos.le hB', mul_nonneg hΔ (show 0 ≤ B*h by positivity)]
  exact le_trans (by omega : h.natAbs ≤ ((Δ+B*h)^2-Δ^2).toNat) (Nat.le_mul_of_pos_left _ hr)

/-- The column reached from row `p` by a shift of `9*h` modulo the row length `9*m`. -/
def cuspRowColumn {m : ℕ} [NeZero (9*m)] (p : Fin (9*m)) (h : ℤ) : Fin (9*m) :=
  (ZMod.finEquiv (9*m)).symm ((p.val : ZMod (9*m)) + (9 : ZMod (9*m)) * (h : ZMod (9*m)))

private theorem cuspRowColumn_zero {m : ℕ} [NeZero (9*m)] (p : Fin (9*m)) :
    cuspRowColumn p 0 = p := by
  unfold cuspRowColumn
  simp only [Int.cast_zero, mul_zero, add_zero]
  apply Fin.ext
  rw [ZMod.finEquiv_symm_val, ZMod.val_natCast, Nat.mod_eq_of_lt p.isLt]

/-- The normalized bracket weight of one shift, with value zero in columns outside its residue
class. -/
def cuspRowWeight {m : ℕ} [NeZero (9*m)] (p j : Fin (9*m)) (h : ℤ) : ℚ :=
  if cuspRowColumn p h = j then
    ((cuspRowDifference m p.val : ℚ) + 9*((m : ℚ)-1)*(h : ℚ)) / cuspRowDifference m p.val
  else 0

private theorem cuspRowWeight_zero {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m) (p j : Fin (9*m)) :
    cuspRowWeight p j 0 = if p = j then 1 else 0 := by
  have hp : (cuspRowDifference m p.val : ℚ) ≠ 0 := by
    exact_mod_cast (cuspRowDifference_pos (by omega : 0 < m) p.val).ne'
  simp only [cuspRowWeight, cuspRowColumn_zero, Int.cast_zero, mul_zero, add_zero, div_self hp]

/-- Normalized cusp matrix in the variable whose width is
(18m(m-1)) times the supplied ramification factor. -/
def cuspMatrix {m : ℕ} [NeZero (9*m)] (ramification : ℕ) (z : ℂ) :
    Matrix (Fin (9*m)) (Fin (9*m)) ℂ := fun p j ↦
  ∑' h : ℤ, (cuspRowWeight p j h : ℂ) * z^(cuspRowExponent m p.val ramification h)

/-- Its rational power series, with the finite coefficient cutoff from the
quadratic exponent bound. -/
def cuspMatrixSeries {m : ℕ} [NeZero (9*m)] (ramification : ℕ) :
    Matrix (Fin (9*m)) (Fin (9*m)) (PowerSeries ℚ) := fun p j ↦ PowerSeries.mk fun n ↦
  ∑ h ∈ Finset.Icc (-(n : ℤ)) n, if n = cuspRowExponent m p.val ramification h then
    cuspRowWeight p j h else 0

theorem cuspMatrix_zero {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    {ramification : ℕ} (hr : 0 < ramification) : cuspMatrix (m := m) ramification 0 = 1 := by
  ext p j
  rw [cuspMatrix, tsum_eq_single 0]
  · simp only [cuspRowExponent, mul_zero, add_zero, sub_self, Int.toNat_zero, pow_zero, mul_one,
      cuspRowWeight_zero hm, Matrix.one_apply]
    split_ifs with hpj <;> simp_all
  · intro h hh
    have hp : h.natAbs ≠ 0 := by simpa using hh
    simp [zero_pow (Nat.ne_of_gt ((Nat.pos_of_ne_zero hp).trans_le
      (natAbs_le_cuspRowExponent hm p.val hr h)))]

/-- The constant matrix of the normalized rational power series is the identity. -/
theorem cuspMatrixSeries_constantCoeff {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (ramification : ℕ) :
    (PowerSeries.constantCoeff (R := ℚ)).mapMatrix (cuspMatrixSeries (m := m) ramification) = 1 := by
  ext p j
  simp [cuspMatrixSeries, constantCoeff_mk, cuspRowExponent, cuspRowWeight_zero hm,
    Matrix.one_apply, eq_comm]

private theorem cuspRowWeight_bound {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    (p j : Fin (9*m)) (h : ℤ) :
    ‖(cuspRowWeight p j h : ℂ)‖ ≤ (1+9*(m : ℝ)) * (2 : ℝ)^h.natAbs := by
  have hΔ : (1 : ℝ) ≤ cuspRowDifference m p.val := by
    exact_mod_cast cuspRowDifference_pos (by omega : 0 < m) p.val
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hNat (n : ℕ) : 1+n ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have hh : (1+h.natAbs : ℝ) ≤ (2 : ℝ)^h.natAbs := by exact_mod_cast hNat h.natAbs
  unfold cuspRowWeight
  split_ifs
  · push_cast
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (div_le_self (norm_nonneg _) hΔ).trans ?_
    calc
      _ ≤ ‖((cuspRowDifference m p.val : ℂ))‖ + ‖9*((m : ℂ)-1)*(h : ℂ)‖ := norm_add_le _ _
      _ ≤ (1+9*(m : ℝ)) * (1+h.natAbs) := by
        have hD : (cuspRowDifference m p.val : ℝ) ≤ m := by exact_mod_cast cuspRowDifference_le m p.val
        simp only [norm_mul, Complex.norm_natCast, Complex.norm_ofNat, Complex.norm_intCast]
        have hcast : |(h : ℝ)| = (h.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), hcast]
        nlinarith [mul_nonneg (show 0 ≤ (h.natAbs : ℝ) by positivity) (show 0 ≤ (m : ℝ) by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  · push_cast
    simp only [norm_zero]
    positivity

/-- Each analytic matrix entry has the corresponding rational power series as its Taylor
expansion at the cusp. -/
theorem cuspMatrix_analyticAt {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    {ramification : ℕ} (hr : 0 < ramification) (p j : Fin (9*m)) :
    AnalyticAt ℂ (fun z ↦ cuspMatrix ramification z p j) 0 ∧
      TauCeti.taylorSeries (fun z ↦ cuspMatrix ramification z p j) 0 =
        PowerSeries.map (algebraMap ℚ ℂ) (cuspMatrixSeries ramification p j) := by
  let S := Metric.ball (0 : ℂ) (1/4)
  let u (h : ℤ) := (1+9*(m : ℝ)) * (1/2 : ℝ)^h.natAbs
  have hu₀ : Summable (fun h : ℤ ↦ (1/2 : ℝ)^h.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using summable_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have hu : Summable u := hu₀.mul_left _
  refine FormalNeighborhoods.rational_taylorSeries_monomials
    (S := S) Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
    (cuspRowExponent m p.val ramification) (cuspRowWeight p j) hu ?_ (fun n ↦ Finset.Icc (-n : ℤ) n) ?_
  · intro h z hz
    have hZ : ‖z‖ ≤ 1/4 := (by simpa only [S, Metric.mem_ball, dist_zero_right] using hz :
      ‖z‖ < 1/4).le
    have hpow : ‖z‖^(cuspRowExponent m p.val ramification h) ≤ (1/4 : ℝ)^h.natAbs :=
      (pow_le_pow_left₀ (norm_nonneg _) hZ _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (natAbs_le_cuspRowExponent hm p.val hr h))
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ((1+9*(m : ℝ)) * (2 : ℝ)^h.natAbs) * (1/4 : ℝ)^h.natAbs :=
        mul_le_mul (cuspRowWeight_bound hm p j h) hpow (by positivity) (by positivity)
      _ = u h := by dsimp [u]; rw [mul_assoc, ← mul_pow]; norm_num
  · intro n h he
    have hB := natAbs_le_cuspRowExponent hm p.val hr h
    rw [he] at hB
    exact Finset.mem_Icc.mpr (by omega)

/-- The formal coefficient matrix viewed over the rational Laurent field. -/
abbrev cuspMatrixLaurent {m : ℕ} [NeZero (9*m)] (ramification : ℕ) :
    Matrix (Fin (9*m)) (Fin (9*m)) (LaurentSeries ℚ) :=
  (HahnSeries.ofPowerSeries ℤ ℚ).mapMatrix (cuspMatrixSeries ramification)

theorem cuspMatrixLaurent_det_ne_zero {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m) (ramification : ℕ) :
    (cuspMatrixLaurent (m := m) ramification).det ≠ 0 := by
  have hD : (cuspMatrixSeries (m := m) ramification).det ≠ 0 := by
    intro h
    have he := (PowerSeries.constantCoeff (R := ℚ)).map_det (cuspMatrixSeries (m := m) ramification)
    rw [h, map_zero, cuspMatrixSeries_constantCoeff hm ramification, Matrix.det_one] at he
    exact zero_ne_one he
  change ((HahnSeries.ofPowerSeries ℤ ℚ).mapMatrix (cuspMatrixSeries (m := m) ramification)).det ≠ 0
  rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_det]
  intro hz
  apply hD
  exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ)) (hz.trans (map_zero _).symm)

theorem cuspMatrix_laurentSeries {m : ℕ} [NeZero (9*m)] (hm : 2 ≤ m)
    {L : ℕ} (hL : 0 < L) (p j : Fin (9*m)) :
    TauCeti.meromorphicGerms.laurentSeries 0
      (TauCeti.meromorphicGerms.mk (fun t ↦ cuspMatrix L t p j)
        ((cuspMatrix_analyticAt hm hL p j).1.meromorphicAt)) =
      rationalLaurent (cuspMatrixLaurent L p j) := by
  rw [TauCeti.meromorphicGerms.laurentSeries_mk_of_analyticAt (cuspMatrix_analyticAt hm hL p j).1,
    (cuspMatrix_analyticAt hm hL p j).2]
  change _ = HahnSeries.mapRingHom (algebraMap ℚ ℂ) (HahnSeries.ofPowerSeries ℤ ℚ (cuspMatrixSeries L p j))
  rw [HahnSeries.mapRingHom_apply, HahnSeries.map_ofPowerSeries]

end DegreeNine
