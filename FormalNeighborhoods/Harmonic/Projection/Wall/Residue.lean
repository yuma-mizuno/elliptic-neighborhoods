module

public import FormalNeighborhoods.Harmonic.Action
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Horizontal integration of the formal residue and its invariance under walls. -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter MeasureTheory Complex Series
open scoped Interval Topology

variable {d : Data}
/-- The Hamiltonian action on the numerator of a Laurent series with pole bound m. -/
def poleBracket (m : ℕ) (H F : Series) : Series :=
  bracket H F + C (fun _ ↦ kappa⁻¹ * (m : ℂ)) * dz H * F

theorem PeriodicSeries.deck_iff {F : Series} :
    PeriodicSeries F ↔ deckPull d (1,0) F = F := by
  constructor
  · intro h
    ext j z
    simpa only [coeff_deckPull_int, Int.cast_one] using h j z
  · intro h j z
    simpa only [coeff_deckPull_int, Int.cast_one] using congrFun (congrArg (coeff j) h) z

theorem PeriodicSeries.dz {F : Series} (h : PeriodicSeries F) : PeriodicSeries (dz F) := by
  intro j z
  simp only [coeff_dz]
  have he := deriv_comp_add_const (coeff j F) (1 : ℂ) z
  rw [show (fun w : ℂ ↦ coeff j F (w+1)) = coeff j F from funext (h j)] at he
  exact he.symm

theorem PeriodicSeries.poleBracket (d : Data) {H F : Series} (hH : PeriodicSeries H) (hF : PeriodicSeries F) :
    PeriodicSeries (poleBracket m H F) := by
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  rw [_root_.FormalNeighborhoods.poleBracket, deckPull_add, deckPull_int_bracket, deck_mul, deck_mul, deckPull_C_const,
    PeriodicSeries.deck_iff.mp hH, PeriodicSeries.deck_iff.mp hF,
    PeriodicSeries.deck_iff.mp hH.dz]

private theorem entire_scalar (a : ℂ) : Entire (C (fun _ ↦ a)) := by
  intro j z
  rw [coeff_C]
  split <;> exact analyticAt_const

theorem entire_poleBracket {H F : Series} (hH : Entire H) (hF : Entire F) :
    Entire (poleBracket m H F) :=
  (entire_bracket hH hF).add (((entire_scalar _).mul hH.dz).mul hF)

private theorem coeff_residue_bracket (m : ℕ) {H F : Series} (hH : Entire H) (hF : Entire F) (z : ℂ) :
    coeff m (poleBracket m H F) z = kappa⁻¹ * deriv (coeff m (euler H * F)) z := by
  rw [poleBracket, mul_assoc (C _) (dz H) F, bracket]
  simp only [map_add, coeff_C_mul, Pi.add_apply, Pi.mul_apply, map_sub, Pi.sub_apply]
  simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
  have hderiv : deriv (∑ p ∈ Finset.antidiagonal m, coeff p.1 (euler H) * coeff p.2 F) z =
      ∑ p ∈ Finset.antidiagonal m, deriv (coeff p.1 (euler H) * coeff p.2 F) z := by
    exact deriv_sum fun p _ ↦ ((hH.euler p.1 z).differentiableAt.mul (hF p.2 z).differentiableAt)
  rw [hderiv, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : (p.1 : ℂ) + (p.2 : ℂ) = (m : ℂ) := by
    exact_mod_cast Finset.mem_antidiagonal.mp hp
  have hh : deriv (coeff p.1 (euler H) * coeff p.2 F) z =
      (p.1 : ℂ) * deriv (coeff p.1 H) z * coeff p.2 F z +
      (p.1 : ℂ) * coeff p.1 H z * deriv (coeff p.2 F) z := by
    rw [deriv_mul (hH.euler p.1 z).differentiableAt (hF p.2 z).differentiableAt, coeff_euler]
    change deriv (fun w ↦ (p.1 : ℂ) * coeff p.1 H w) z * coeff p.2 F z + _ = _
    rw [deriv_const_mul _ (hH p.1 z).differentiableAt]
    rfl
  rw [hh]
  simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, coeff_dz, ← hsum]
  ring

theorem transverseCT_poleBracket (m : ℕ) {H F : Series}
    (hH : Entire H) (hF : Entire F) (pH : PeriodicSeries H) (pF : PeriodicSeries F) :
    transverseCT m (poleBracket m H F) = 0 := by
  let q := coeff m (euler H * F)
  have hq : Differentiable ℂ q := fun z ↦ (hH.euler.mul hF m z).differentiableAt
  have hp : Function.Periodic q (1 : ℂ) := by
    intro z
    change coeff m (euler H * F) (z + 1) = _
    simp only [q, coeff_mul, Finset.sum_apply, Pi.mul_apply, coeff_euler, Pi.natCast_apply, pH _ z, pF _ z]
  have hd (r : ℝ) : HasDerivAt (fun r : ℝ ↦ q (r : ℂ)) (deriv q r) r :=
    (hq (r : ℂ)).hasDerivAt.comp_ofReal
  have hcont : Continuous (deriv q) := by
    rw [continuous_iff_continuousAt]
    intro z
    change ContinuousAt (deriv (coeff m (euler H * F))) z
    rw [← coeff_dz]
    exact ((hH.euler.mul hF).dz m z).continuousAt
  have hdcont : Continuous (fun r : ℝ ↦ deriv q (r : ℂ)) := hcont.comp continuous_ofReal
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun r : ℝ ↦ q (r : ℂ)) (f' := fun r : ℝ ↦ deriv q (r : ℂ))
    (fun r _ ↦ hd r) (hdcont.intervalIntegrable _ _)
  have h1 : q 1 = q 0 := by simpa only [zero_add] using hp 0
  unfold transverseCT
  simp_rw [coeff_residue_bracket m hH hF]
  rw [intervalIntegral.integral_const_mul, hh, ofReal_one, ofReal_zero, h1, sub_self, mul_zero]

theorem entire_iterate_poleBracket (m j : ℕ) {H F : Series} (hH : Entire H) (hF : Entire F) :
    Entire ((poleBracket m H)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact entire_poleBracket hH ih

variable {F G H : Series}
theorem poleBracket_leibniz (m : ℕ) (hF : Entire F) (hG : Entire G) :
    poleBracket m H (F*G) = bracket H F * G + F * poleBracket m H G := by
  unfold poleBracket
  rw [bracket_leibniz hF hG]
  ring

end FormalNeighborhoods
