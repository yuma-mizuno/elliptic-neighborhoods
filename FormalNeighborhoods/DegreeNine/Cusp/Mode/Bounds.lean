module

public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for finite cusp coefficient windows

Gaussian exponents give lower bounds for the modes of polar numerators and
for the possible loss of precision under a wall shift. The cutoff at each
height leaves enough coefficients for the higher rows through height five.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

/-- The largest unramified cusp exponent retained in a height-`m` wall row for the explicit
coefficient checks. -/
def testCutoff (m : ℕ) : ℚ := 10 + 6*(5-(m : ℚ))

/-- A common lower bound for exponents in the normalized obstruction row at height `m`. -/
def testFloor (m : ℕ) : ℚ := -9*(m : ℚ)/8 - 1/9

/-- The unramified cusp cutoff for transverse degree `j` of a jet used in the height-`m`
coefficient check. -/
def jetCutoff (m j : ℕ) : ℚ := testCutoff m + 1/9 + 9*((m : ℚ)-j)/8

/-- The square of the distance from a real mode index to the interval of radius `r`, expressed
over the rationals. -/
def translatedSquare (r p : ℚ) : ℚ := (max (|p|-r) 0)^2

/-- Quadratic lower bound on the (q)-order of a mode of a degree-nine
pole numerator. -/
def modeOrderBound (a j : ℕ) (p : ℤ) : ℚ :=
  translatedSquare (9*(j : ℚ)/2) p / (18*a) - 9*(j : ℚ)/8

theorem selected_row_leading_exponent_le {m δ : ℕ} (hm : 2 ≤ m) (hδ : δ ≤ m) :
    (δ : ℚ)^2 / (18*m*((m : ℚ)-1)) ≤ 1/9 := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hδ' : (δ : ℚ) ≤ m := by exact_mod_cast hδ
  have hden : 0 < 18*(m : ℚ)*((m : ℚ)-1) :=
    mul_pos (by positivity) (by linarith)
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg ((m : ℚ)-δ),
    mul_nonneg (sub_nonneg.mpr hδ') (by positivity : 0 ≤ (m : ℚ)+δ),
    mul_nonneg (sub_nonneg.mpr hm') (by positivity : 0 ≤ (m : ℚ))]

theorem selected_row_higher_exponent_pos {m δ : ℕ} (hm : 2 ≤ m) (hδ : δ ≤ m)
    {h : ℤ} (hh : h ≠ 0) :
    (δ : ℚ)^2 < ((δ : ℚ) + 9*((m : ℚ)-1)*(h : ℚ))^2 := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hδ' : (δ : ℚ) ≤ m := by exact_mod_cast hδ
  have hb : (0 : ℚ) ≤ δ := by positivity
  have hlarge : (2 : ℚ)*δ < 9*((m : ℚ)-1) := by linarith
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have hh' : (h : ℚ) ≤ -1 := by exact_mod_cast (by omega : h ≤ -1)
    have ht := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 9*((m : ℚ)-1) by linarith)
    have hlt : (δ : ℚ) + 9*((m : ℚ)-1)*h < -(δ : ℚ) := by linarith
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (-(δ : ℚ)) -
      ((δ : ℚ)+9*((m : ℚ)-1)*h) + 2*(δ : ℚ) by linarith)]
  · have hh' : (1 : ℚ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    have ht := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 9*((m : ℚ)-1) by linarith)
    have hlt : (δ : ℚ) < (δ : ℚ) + 9*((m : ℚ)-1)*h := by linarith
    exact (sq_lt_sq₀ hb (hb.trans hlt.le)).mpr hlt

theorem wall_gaussian_loss_le {h : ℕ} (hh : 0 < h) {p : ℚ} (hp : |p| ≤ 9*(h : ℚ)/2) :
    p^2 / (18*h) ≤ 9*(h : ℚ)/8 := by
  rw [← sq_abs p]
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < 18*h)).mpr
  have hs := (sq_le_sq₀ (abs_nonneg p) (by positivity : (0 : ℚ) ≤ 9*h/2)).mpr hp
  linarith

private theorem translatedSquare_shift {r b p l : ℚ} (hb : |l| ≤ b) :
    translatedSquare (r+b) (p-l) ≤ translatedSquare r p := by
  unfold translatedSquare
  apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
  refine max_le ?_ (le_max_right _ _)
  have ht := abs_sub p l
  exact (by linarith : |p-l|-(r+b) ≤ |p|-r).trans (le_max_left _ _)

theorem modeOrderBound_wall {a j h : ℕ} {p l : ℤ} (hl : (|l| : ℚ) ≤ 9*h/2) :
    modeOrderBound a (j+h) (p-l) ≤ modeOrderBound a j p - 9*(h : ℚ)/8 := by
  unfold modeOrderBound
  have ht := translatedSquare_shift (r := 9*(j : ℚ)/2) (p := p) (l := l)
    (b := 9*(h : ℚ)/2) (by exact_mod_cast hl)
  push_cast
  rw [show 9*((j : ℚ)+h)/2 = 9*(j : ℚ)/2 + 9*(h : ℚ)/2 by ring]
  have he := div_le_div_of_nonneg_right ht (show (0 : ℚ) ≤ 18*a by positivity)
  linarith

private theorem translatedSquare_difference_le {r p s : ℚ} (hr : 0 ≤ r) (hs : |s| ≤ |p|) :
    translatedSquare r p - translatedSquare r s ≤ p^2-s^2 := by
  rw [← sq_abs p, ← sq_abs s]
  unfold translatedSquare
  by_cases hp : |p| ≤ r
  · rw [max_eq_right (sub_nonpos.mpr hp), max_eq_right (sub_nonpos.mpr (hs.trans hp))]
    nlinarith [(sq_le_sq₀ (abs_nonneg s) (abs_nonneg p)).mpr hs]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hp))]
    by_cases hsr : |s| ≤ r
    · rw [max_eq_right (sub_nonpos.mpr hsr)]
      have hsq := (sq_le_sq₀ (abs_nonneg s) hr).mpr hsr
      nlinarith [mul_nonneg hr (sub_nonneg.mpr (le_of_not_ge hp))]
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hsr))]
      nlinarith [mul_nonneg hr (sub_nonneg.mpr hs)]

theorem modeOrderBound_positive_deck {a j k : ℕ} (hk : 0 < k) (hka : k ≤ 9*a)
    {p s : ℤ} (hs : |s| ≤ |p|) :
    modeOrderBound a j p ≤ modeOrderBound a j s + ((p : ℚ)^2-(s : ℚ)^2)/(2*k) := by
  have ha : 0 < a := by omega
  have hQ : |(s : ℚ)| ≤ |(p : ℚ)| := by exact_mod_cast hs
  have hDelta : 0 ≤ (p : ℚ)^2-(s : ℚ)^2 := by
    rw [← sq_abs (p : ℚ), ← sq_abs (s : ℚ), sub_nonneg]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hQ
  have hA := translatedSquare_difference_le (r := 9*(j : ℚ)/2) (by positivity) hQ
  have hB := div_le_div_of_nonneg_right hA (show (0 : ℚ) ≤ 18*a by positivity)
  have hC : ((p : ℚ)^2-(s : ℚ)^2)/(18*a) ≤ ((p : ℚ)^2-(s : ℚ)^2)/(2*k) :=
    div_le_div_of_nonneg_left hDelta (by positivity) (by exact_mod_cast (by omega : 2*k ≤ 18*a))
  unfold modeOrderBound
  rw [sub_div] at hB
  linarith

theorem lower_wall_test_cutoff {m h : ℕ} (hM : m ≤ 5) (hh : h < m) :
    testCutoff m + 1/9 + 9*(m : ℚ)/8 < testCutoff h := by
  have hm : (m : ℚ) ≤ 5 := by exact_mod_cast hM
  have hh' : (h : ℚ)+1 ≤ m := by exact_mod_cast hh
  unfold testCutoff
  linarith

/-- Any mode whose Gaussian lower order can reach the coefficient window at heights two through
five lies between −100 and 100. -/
theorem coefficient_test_mode_le_hundred {m a j : ℕ} (hm : 2 ≤ m) (hM : m ≤ 5)
    (ha : 0 < a) (hA : a < m) (hj : j ≤ m) {p : ℤ}
    (hp : modeOrderBound a j p ≤ jetCutoff m j) : |p| ≤ 100 := by
  by_contra! h
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have hM' : (m : ℚ) ≤ 5 := by exact_mod_cast hM
  have hA' : (a : ℚ) ≤ 4 := by exact_mod_cast (by omega : a ≤ 4)
  have hj' : (j : ℚ) ≤ 5 := by exact_mod_cast (hj.trans hM)
  have hh : (100 : ℚ) < |(p : ℚ)| := by exact_mod_cast h
  unfold modeOrderBound translatedSquare jetCutoff testCutoff at hp
  have hn : (0 : ℚ) ≤ |(p : ℚ)|-9*j/2 := by linarith
  rw [max_eq_left hn] at hp
  have hsq : (|(p : ℚ)|-9*j/2)^2 / (18*a) ≤ 33 + 45/8 := by linarith
  have hbound := (div_le_iff₀ (by positivity : (0 : ℚ) < 18*a)).mp hsq
  have hmin : (77 : ℚ) < |(p : ℚ)|-9*j/2 := by linarith
  have hlo := (sq_lt_sq₀ (show (0 : ℚ) ≤ 77 by norm_num) hn).mpr hmin
  linarith

end DegreeNine
