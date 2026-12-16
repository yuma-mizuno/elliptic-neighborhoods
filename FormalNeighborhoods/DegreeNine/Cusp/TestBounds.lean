module

public import FormalNeighborhoods.DegreeNine.Cusp.Wall.Induction
public import FormalNeighborhoods.DegreeNine.Cusp.FormalRecurrence

/-!
# Support bounds for the explicit coefficient checks

At width 1080 the Gaussian bounds place all modes relevant through height
five in the window from −100 to 100. The normalized obstruction has a
controlled Laurent lower order in this range.
-/

public section
noncomputable section
namespace DegreeNine

theorem testWidth_dvd {j : ℕ} (hj : 0 < j) (hJ : j ≤ 5) : 18*j ∣ 1080 := by
  interval_cases j <;> decide

theorem testWidth_pair_dvd {m : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5) : 18*m*(m-1) ∣ 1080 := by
  interval_cases m <;> decide

theorem cuspModeOrder_test_lower (a j : ℕ) (p : ℤ) :
    -(1215 : ℤ)*j ≤ cuspModeOrder 1080 0 a j p := by
  unfold cuspModeOrder modeOrderBound
  simp only [Nat.cast_zero,zero_mul,sub_zero]
  apply Int.le_floor.mpr
  push_cast
  have h : 0 ≤ translatedSquare (9*(j : ℚ)/2) p / (18*a) := by
    unfold translatedSquare
    positivity
  linarith

theorem cuspRowScaleExponent_test_le {m L : ℕ} (hm : 2 ≤ m) (hL : (1080 : ℕ) = 18*m*(m-1)*L)
    (p : ℕ) : cuspRowScaleExponent L m p ≤ 120 := by
  have h := selected_row_leading_exponent_le hm (cuspRowDifference_le m p)
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < 18*(m : ℚ)*((m : ℚ)-1) := mul_pos (by positivity) (by linarith)
  apply le_of_not_gt
  intro hGt
  have hL' : (1080 : ℚ) = 18*(m : ℚ)*((m : ℚ)-1)*L := by
    have h := congrArg (fun x : ℕ ↦ (x : ℚ)) hL
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at h
    exact h
  have hG : (120 : ℚ) < (L : ℚ)*(cuspRowDifference m p : ℚ)^2 := by
    unfold cuspRowScaleExponent at hGt
    exact_mod_cast hGt
  have hD := (div_le_iff₀ hpos).mp h
  have hc : (L : ℚ) * (18*(m : ℚ)*((m : ℚ)-1)/9) = 120 := by
    linarith [show (L : ℚ) * (18*(m : ℚ)*((m : ℚ)-1)/9) =
      (18*(m : ℚ)*((m : ℚ)-1)*L)/9 by ring]
  have hLe := mul_le_mul_of_nonneg_left hD (show (0 : ℚ) ≤ L by positivity)
  have he : (L : ℚ) * (1/9 * (18*(m : ℚ)*((m : ℚ)-1))) = 120 := by
    linarith [show (L : ℚ) * (1/9 * (18*(m : ℚ)*((m : ℚ)-1))) =
      (L : ℚ) * (18*(m : ℚ)*((m : ℚ)-1)/9) by ring]
  rw [he] at hLe
  exact (not_lt_of_ge hLe) hG

theorem cuspModeOrder_test_abs_le_hundred {m a j : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (ha : 0 < a) (hA : a < m) (hj : j ≤ m) {p : ℤ}
    (hp : (cuspModeOrder 1080 0 a j p : ℚ) ≤ (1080 : ℚ)*jetCutoff m j) : |p| ≤ 100 := by
  by_contra! h
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hM' : (m : ℚ) ≤ 5 := by exact_mod_cast hM
  have hA' : (a : ℚ) ≤ 4 := by exact_mod_cast (by omega : a ≤ 4)
  have hj' : (j : ℚ) ≤ 5 := by exact_mod_cast (hj.trans hM)
  have hh : (100 : ℚ) < |(p : ℚ)| := by exact_mod_cast h
  have hfloor := Int.lt_floor_add_one ((1080 : ℚ)*modeOrderBound a j p)
  simp only [cuspModeOrder,Nat.cast_zero,zero_mul,sub_zero] at hp
  have hp0 : (⌊(1080 : ℚ)*modeOrderBound a j p⌋ : ℚ) ≤ 1080*jetCutoff m j := by simpa using hp
  have hp' : modeOrderBound a j p < jetCutoff m j+1/1080 := by
    linarith only [hfloor,hp0]
  unfold modeOrderBound translatedSquare jetCutoff testCutoff at hp'
  have hn : (0 : ℚ) ≤ |(p : ℚ)|-9*j/2 := by linarith
  rw [max_eq_left hn] at hp'
  have hsq : (|(p : ℚ)|-9*j/2)^2 / (18*a) ≤ 33 + 45/8 := by linarith
  have hbound := (div_le_iff₀ (by positivity : 0 < (18 : ℚ)*a)).mp hsq
  have hmin : (77 : ℚ) < |(p : ℚ)|-9*j/2 := by linarith
  have hlo := (sq_lt_sq₀ (show (0 : ℚ) ≤ 77 by norm_num) hn).mpr hmin
  linarith

/-- Every elliptic index needed by an obstruction coefficient in the test
range lies in the same fixed interval for all four heights. -/
theorem cuspObstruction_test_support {m a b j k : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (ha : 0 < a) (hA : a < m) (hjk : j+k = m) {n : ℤ} {p : ℤ}
    (hN : (n : ℚ) ≤ 1080*(testCutoff m+1/9))
    (hp : cuspModeOrder 1080 0 a j p+cuspModeOrder 1080 0 b k (-p) ≤ n) :
    p ∈ Finset.Icc (-100 : ℤ) 100 := by
  have hK := cuspModeOrder_test_lower b k (-p)
  have hL : (cuspModeOrder 1080 0 a j p : ℚ) ≤ (n : ℚ)+1215*k := by
    exact_mod_cast (by omega : cuspModeOrder 1080 0 a j p ≤ n+1215*(k : ℤ))
  have hmk : ((m : ℚ)-j) = k := by exact_mod_cast (show (m : ℤ)-j = k by omega)
  have hCut : (cuspModeOrder 1080 0 a j p : ℚ) ≤ 1080*jetCutoff m j := by
    unfold jetCutoff
    linarith
  exact Finset.mem_Icc.mpr (abs_le.mp (cuspModeOrder_test_abs_le_hundred hm hM ha hA (by omega) hCut))

/-- The first exponent to be checked can be chosen before the cancellation of
negative powers in the reconstructed wall. -/
theorem cuspObstruction_test_zero_below {m L : ℕ} (hm : 2 ≤ m)
    (hL : (1080 : ℕ) = 18*m*(m-1)*L) (p : ℕ) {n : ℤ}
    (hn : (n : ℚ) < 1080*testFloor m) {j : ℕ × ℕ}
    (hj : j ∈ Finset.HasAntidiagonal.antidiagonal m) (l : ℤ) :
    ¬ cuspModeOrder 1080 0 1 j.1 l + cuspModeOrder 1080 0 (m-1) j.2 (-l) ≤
      n+cuspRowScaleExponent L m p := by
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  have hR := cuspRowScaleExponent_test_le hm hL p
  have h₁ := cuspModeOrder_test_lower 1 j.1 l
  have h₂ := cuspModeOrder_test_lower (m-1) j.2 (-l)
  have ht : (n : ℚ) < -(1215 : ℚ)*m-120 := by
    unfold testFloor at hn
    linarith
  have ht' : n < -(1215 : ℤ)*m-120 := by exact_mod_cast ht
  omega

end DegreeNine
