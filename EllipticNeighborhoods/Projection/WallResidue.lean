module

public import EllipticNeighborhoods.Walls.Step
public import EllipticNeighborhoods.Projection.Basis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Horizontal integration of the formal residue and its invariance under walls. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter MeasureTheory Complex Series
open scoped Interval Topology

variable {d : Data}

/-- The Laurent constant term of a regular series divided by the transverse
coordinate to the power m. The horizontal variable is the logarithmic coordinate. -/
def transverseCT (m : ℕ) (F : Series) : ℂ :=
  ∫ r : ℝ in 0..1, coeff m F (r : ℂ)

theorem circleLaurentCoeff_real_integral (f : ℂ → ℂ) (j : ℤ) :
    TauCeti.circleLaurentCoeff f 0 1 j =
      ∫ r : ℝ in 0..1, Complex.exp (-kappa * (j : ℂ) * r) * f (Complex.exp (kappa * r)) := by
  let g : ℂ → ℂ := fun z ↦ z ^ (-j) * f z
  have hc : TauCeti.circleLaurentCoeff f 0 1 j = Real.circleAverage g 0 1 := by
    rw [Real.circleAverage_eq_circleIntegral (by norm_num : (1 : ℝ) ≠ 0), TauCeti.circleLaurentCoeff_def]
    congr 1
    apply circleIntegral.integral_congr zero_le_one
    intro w hw
    have hn : w ≠ 0 := by
      intro e
      subst w
      simp at hw
    simp only [sub_zero, smul_eq_mul, g, ← mul_assoc, ← zpow_neg_one w, ← zpow_add₀ hn]
    rw [show (-1 : ℤ) + -j = -j - 1 by omega]
  rw [hc, Real.circleAverage_def]
  let r : ℝ := 2 * Real.pi
  let q : ℝ → ℂ := fun θ ↦ g (circleMap 0 1 θ)
  have hr : r ≠ 0 := by dsimp [r]; positivity
  have h := intervalIntegral.integral_comp_mul_left (f := q) (a := 0) (b := 1) hr
  rw [mul_zero, mul_one] at h
  change r⁻¹ • (∫ θ in 0..r, q θ) = _
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  have he : circleMap 0 1 (r*t) = Complex.exp (kappa * (t : ℂ)) := by
    simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_mul, r, kappa, ofReal_ofNat]
    congr 1
    ring
  change q (r*t) = _
  rw [show q (r*t) = g (circleMap 0 1 (r*t)) from rfl, he]
  simp only [g, ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

/-- The Hamiltonian action on the numerator of a Laurent series with pole bound m. -/
def poleBracket (m : ℕ) (H F : Series) : Series :=
  bracket H F + C (fun _ ↦ kappa⁻¹ * (m : ℂ)) * dz H * F

/-- The finite exponential for the action on the numerator of a Laurent series. -/
def poleFlow (m : ℕ) (H F : Series) : Series :=
  PowerSeries.mk fun k z ↦ ∑ j ∈ Finset.range (k+1),
    coeff k ((poleBracket m H)^[j] F) z / j.factorial

def PeriodicSeries (F : Series) : Prop :=
  ∀ j, Function.Periodic (coeff j F) (1 : ℂ)

theorem PeriodicSeries.deck_iff {F : Series} :
    PeriodicSeries F ↔ deckPull d (1,0) F = F := by
  constructor
  · intro h
    ext j z
    simpa only [coeff_deckPull_int, Int.cast_one] using h j z
  · intro h j z
    simpa only [coeff_deckPull_int, Int.cast_one] using congrFun (congrArg (coeff j) h) z

theorem PeriodicSeries.wall (h : Walls d) (s : ℚ) : PeriodicSeries (wall h s) :=
  PeriodicSeries.deck_iff.mpr (deckPull_int_wall 1 h s)

theorem PeriodicSeries.dz {F : Series} (h : PeriodicSeries F) : PeriodicSeries (dz F) := by
  intro j z
  simp only [coeff_dz]
  have he := deriv_comp_add_const (coeff j F) (1 : ℂ) z
  rw [show (fun w : ℂ ↦ coeff j F (w+1)) = coeff j F from funext (h j)] at he
  exact he.symm

theorem PeriodicSeries.poleBracket (d : Data) {H F : Series} (hH : PeriodicSeries H) (hF : PeriodicSeries F) :
    PeriodicSeries (poleBracket m H F) := by
  apply (PeriodicSeries.deck_iff (d := d)).mpr
  rw [_root_.EllipticNeighborhoods.poleBracket, deckPull_add, deckPull_int_bracket, deck_mul, deck_mul, deckPull_C_const,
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

theorem transverseCT_poleFlow (d : Data) (m : ℕ) {H F : Series}
    (hH : Entire H) (hF : Entire F) (pH : PeriodicSeries H) (pF : PeriodicSeries F) :
    transverseCT m (poleFlow m H F) = transverseCT m F := by
  have hp (j : ℕ) : PeriodicSeries ((poleBracket m H)^[j] F) := by
    induction j with
    | zero => exact pF
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact pH.poleBracket d ih
  have hterms (j : ℕ) :
      IntervalIntegrable (fun r : ℝ ↦ coeff m ((poleBracket m H)^[j] F) (r : ℂ) / (j.factorial : ℂ))
        volume 0 1 :=
    (((continuous_iff_continuousAt.mpr fun z ↦
      (entire_iterate_poleBracket m j hH hF m z).continuousAt).comp continuous_ofReal).div_const _)
      |>.intervalIntegrable _ _
  have h (j : ℕ) (hj : j ≠ 0) : transverseCT m ((poleBracket m H)^[j] F) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply']
    exact transverseCT_poleBracket m hH (entire_iterate_poleBracket m j hH hF) pH (hp j)
  unfold transverseCT poleFlow
  simp only [coeff_mk]
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ hterms j),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp
  · intro j _ hj
    rw [intervalIntegral.integral_div, show (∫ r : ℝ in 0..1,
      coeff m ((poleBracket m H)^[j] F) (r : ℂ)) = 0 from h j hj, zero_div]

theorem transverseCT_onLog (m : ℕ) (F : Series) :
    transverseCT m (onLog F) = TauCeti.circleLaurentCoeff (coeff m F) 0 1 0 := by
  rw [circleLaurentCoeff_real_integral]
  simp [transverseCT, onLog]

theorem transverseCT_wall_term (ξ : Walls d) (s : ℚ) (m : ℕ) (F : Series)
    (hF : hol {0}ᶜ F) :
    transverseCT m (wall ξ s * onLog F) =
      ∑ k ∈ Finset.range (m+1),
        if 0 < k ∧ (⌊s*k⌋ : ℚ) = s*k then
          ξ.entry k ⌊s*k⌋ * Complex.exp (-kappa * d.τ * (⌊s*k⌋ : ℤ)^2 / (2 * d.n * k)) *
            TauCeti.circleLaurentCoeff (coeff (m-k) F) 0 1 ⌊s*k⌋
        else 0 := by
  classical
  have hLog (j : ℕ) : Continuous (coeff j (onLog F)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rw [onLog, coeff_mk]
    have hn : Complex.exp (kappa*z) ∈ ({0} : Set ℂ)ᶜ := Complex.exp_ne_zero _
    have ha := (hF j).analyticOnNhd (isOpen_compl_singleton) _ hn
    have hc : Continuous (fun w : ℂ ↦ Complex.exp (kappa*w)) := by fun_prop
    exact (ha.continuousAt.comp (f := fun w : ℂ ↦ Complex.exp (kappa*w)) (x := z) hc.continuousAt)
  have hInt (k : ℕ) : IntervalIntegrable
      (fun r : ℝ ↦ coeff k (wall ξ s) (r : ℂ) * coeff (m-k) (onLog F) (r : ℂ)) volume 0 1 :=
    (((continuous_iff_continuousAt.mpr fun z ↦ (entire_wall ξ s k z).continuousAt).mul
      (hLog (m-k))).comp continuous_ofReal).intervalIntegrable _ _
  unfold transverseCT
  simp_rw [coeff_mul, Finset.sum_apply, Pi.mul_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hInt k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let p : ℤ := ⌊s*k⌋
  by_cases hk : 0 < k ∧ (p : ℚ) = s*k
  · rw [ite_eq_left hk, circleLaurentCoeff_real_integral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    have hk' : 0 < k ∧ (⌊s*k⌋ : ℚ) = s*k := hk
    simp only [wall, onLog, coeff_mk, ite_eq_left hk']
    rw [show -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * k) + p * (r : ℂ)) =
      -kappa * d.τ * (p : ℂ)^2 / (2 * d.n * k) + (-kappa * p * r) by ring, Complex.exp_add]
    dsimp [p]
    ring
  · have hk' : ¬ (0 < k ∧ (⌊s*k⌋ : ℚ) = s*k) := hk
    simp only [wall, coeff_mk, ite_eq_right hk', zero_mul, intervalIntegral.integral_zero]

end EllipticNeighborhoods
