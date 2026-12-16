module

public import FormalNeighborhoods.Formal.Chart.Periodic
public import FormalNeighborhoods.Polar.CutChange

/-!
# Formal charts for a change of slope cut

The ordered product of the walls between two cuts defines a chart intertwining the corresponding standard deck actions. Its boundary data and logarithmic Jacobian are fixed.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

variable {d : Data} {μ ν : ℝ}

private theorem identity_act (F : Series) : (ChartMap.mk Series.base 1).act F = F := by
  ext m z
  change coeff m (Series.pull (C id) ((X : Series) * 1) F) z = _
  rw [mul_one, Series.coeff_pull_C]
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
  · simp [coeff_X_pow]
  · intro j _ hj
    rw [coeff_X_pow, ite_eq_right (Ne.symm hj)]
    simp

/-- The chart given by the ordered wall flows in the specified finite slope list. -/
def finiteCutChart (h : Walls d) : List ℚ → ChartMap
  | [] => ⟨Series.base, 1⟩
  | s :: ss => (flowChart (wall h s)).compose (finiteCutChart h ss)

theorem finiteCutChart_regular (h : Walls d) (ss : List ℚ) :
    Entire (finiteCutChart h ss).Z ∧ Entire (finiteCutChart h ss).R ∧
      PeriodicSeries ((finiteCutChart h ss).Z - Series.base) ∧ PeriodicSeries (finiteCutChart h ss).R := by
  induction ss with
  | nil =>
    refine ⟨Entire.base, ?_, ?_, ?_⟩
    · intro j z
      change AnalyticAt ℂ (coeff j (1 : Series)) z
      rw [coeff_one]
      split_ifs <;> exact analyticAt_const
    · change PeriodicSeries (Series.base - Series.base)
      rw [sub_self]
      intro j z
      simp
    · intro j z
      change coeff j (1 : Series) (z+1) = coeff j (1 : Series) z
      rw [coeff_one]
      split_ifs <;> rfl
  | cons s ss ih =>
    have h := flowChart_regular (entire_wall h s) (periodic_wall h s)
    refine ⟨ChartMap.act_entire h.1 h.2.1 ih.1, h.2.1.mul (ChartMap.act_entire h.1 h.2.1 ih.2.1), ?_⟩
    exact ChartMap.compose_periodic ih.1 h.2.2.1 h.2.2.2 ih.2.2.1 ih.2.2.2

theorem finiteCutChart_leading (h : Walls d) (ss : List ℚ) :
    coeff 0 (finiteCutChart h ss).Z = id ∧ coeff 0 (finiteCutChart h ss).R = 1 := by
  induction ss with
  | nil => exact ⟨coeff_zero_C id, by simp [finiteCutChart]⟩
  | cons s ss ih =>
    have ⟨hZ,hR⟩ := flowChart_leading (wall h s) (coeff_wall_zero h s)
    constructor <;> funext z
    · simp only [finiteCutChart, ChartMap.compose, ChartMap.act, Series.coeff_zero_pull, hZ, ih.1, id_eq]
    · have hMul (A B : Series) : coeff 0 (A * B) = coeff 0 A * coeff 0 B := by simp
      simp only [finiteCutChart, ChartMap.compose, hMul, ChartMap.act, Series.coeff_zero_pull,
        hZ, ih.2, hR, Pi.mul_apply, Pi.one_apply, mul_one]

theorem finiteCutChart_logJac (h : Walls d) (ss : List ℚ) :
    (finiteCutChart h ss).logJac = (finiteCutChart h ss).R := by
  induction ss with
  | nil =>
    change (ChartMap.mk Series.base 1).logJac = 1
    have hD : dz Series.base = 1 := Series.Axis.horizontal_base
    have hE : euler Series.base = 0 := by simp [euler, Series.base]
    simp only [ChartMap.logJac, hD, hE, mul_zero, sub_zero, mul_one]
    simp [euler]
  | cons s ss ih =>
    have hReg := finiteCutChart_regular h ss
    have hFlow := flowChart_regular (entire_wall h s) (periodic_wall h s)
    rw [finiteCutChart, ChartMap.compose_logJac hFlow.1 hFlow.2.1 hReg.1 hReg.2.1, ih,
      flowChart_logJac (entire_wall h s) (coeff_wall_zero h s), ChartMap.compose, mul_comm]

theorem finiteCutChart_substitution (h : Walls d) (ss : List ℚ) {F : Series} (eF : Entire F) :
    (finiteCutChart h ss).act F = wallPrefix h ss F := by
  induction ss with
  | nil => exact identity_act F
  | cons s ss ih =>
    have hReg := finiteCutChart_regular h ss
    rw [finiteCutChart, ChartMap.compose_act hReg.1 hReg.2.1 eF,
      flowChart_substitution (entire_wall h s) (coeff_wall_zero h s)
        (ChartMap.act_entire hReg.1 hReg.2.1 eF), ih]
    rfl

private theorem finiteCutChart_depth (h : Walls d) {M N : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ N tt) (hNM : N ≤ M) :
    AgreeBelow (N+1) (finiteCutChart h (cutPrefix ν ss)).Z (finiteCutChart h (cutPrefix ν tt)).Z ∧
      AgreeBelow (N+1) (finiteCutChart h (cutPrefix ν ss)).R (finiteCutChart h (cutPrefix ν tt)).R := by
  classical
  have he {F : Series} {k : ℕ} (eF : Entire F) (hF : AgreeBelow k F 0) :
      AgreeBelow (N+1+k) ((finiteCutChart h (cutPrefix ν ss)).act F)
        ((finiteCutChart h (cutPrefix ν tt)).act F) := by
    rw [finiteCutChart_substitution h _ eF, finiteCutChart_substitution h _ eF, ← cutPrefix_depth hs ht hNM]
    exact wallPrefix_filter_raised h _ eF hF
  constructor
  · simpa only [ChartMap.act_base, add_zero] using he Entire.base (agreeBelow_zero _ _)
  · have hX := he Entire.X ((agreeBelow_one_iff _ _).mpr (by simp))
    simp only [ChartMap.act_transverse] at hX
    exact AgreeBelow.of_x_mul_series hX

/-- The full formal chart between two cuts, obtained from the ordered wall actions between them. -/
def cutChart (h : Walls d) (μ ν : ℝ) : ChartMap :=
  ⟨PowerSeries.mk fun j ↦ coeff j (finiteCutChart h (cutPrefix ν (chosenSlopes d μ j))).Z,
    PowerSeries.mk fun j ↦ coeff j (finiteCutChart h (cutPrefix ν (chosenSlopes d μ j))).R⟩

theorem cutChart_agree (h : Walls d) {M : ℕ} {ss : List ℚ} (hs : IsSlopeList d μ M ss) :
    AgreeBelow (M+1) (cutChart h μ ν).Z (finiteCutChart h (cutPrefix ν ss)).Z ∧
      AgreeBelow (M+1) (cutChart h μ ν).R (finiteCutChart h (cutPrefix ν ss)).R := by
  constructor <;> intro j hj <;> rw [cutChart, coeff_mk]
  · exact ((finiteCutChart_depth (ν := ν) h hs (chosenSlopes_spec d μ j) (by omega)).1
      j (Nat.lt_succ_self j)).symm
  · exact ((finiteCutChart_depth (ν := ν) h hs (chosenSlopes_spec d μ j) (by omega)).2
      j (Nat.lt_succ_self j)).symm

theorem cutChart_regular (h : Walls d) (μ ν : ℝ) :
    Entire (cutChart h μ ν).Z ∧ Entire (cutChart h μ ν).R ∧
      PeriodicSeries ((cutChart h μ ν).Z - Series.base) ∧ PeriodicSeries (cutChart h μ ν).R := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j z
    rw [(cutChart_agree (ν := ν) h (chosenSlopes_spec d μ j)).1 j (Nat.lt_succ_self j)]
    exact (finiteCutChart_regular h _).1 j z
  · intro j z
    rw [(cutChart_agree (ν := ν) h (chosenSlopes_spec d μ j)).2 j (Nat.lt_succ_self j)]
    exact (finiteCutChart_regular h _).2.1 j z
  · intro j z
    simp only [map_sub, Pi.sub_apply, (cutChart_agree (ν := ν) h (chosenSlopes_spec d μ j)).1 j (Nat.lt_succ_self j)]
    exact (finiteCutChart_regular h _).2.2.1 j z
  · intro j
    rw [(cutChart_agree (ν := ν) h (chosenSlopes_spec d μ j)).2 j (Nat.lt_succ_self j)]
    exact (finiteCutChart_regular h _).2.2.2 j

theorem cutChart_leading (h : Walls d) (μ ν : ℝ) :
    coeff 0 (cutChart h μ ν).Z = id ∧ coeff 0 (cutChart h μ ν).R = 1 := by
  obtain ⟨hZ,hR⟩ := cutChart_agree (ν := ν) h (chosenSlopes_spec d μ 0)
  have he := finiteCutChart_leading h (cutPrefix ν (chosenSlopes d μ 0))
  exact ⟨(hZ 0 Nat.zero_lt_one).trans he.1, (hR 0 Nat.zero_lt_one).trans he.2⟩

theorem cutChart_logJac (h : Walls d) (μ ν : ℝ) : (cutChart h μ ν).logJac = (cutChart h μ ν).R := by
  apply PowerSeries.ext
  intro j
  obtain ⟨hZ,hR⟩ := cutChart_agree (ν := ν) h (chosenSlopes_spec d μ j)
  rw [ChartMap.logJac_agree hZ hR j (Nat.lt_succ_self j), finiteCutChart_logJac, hR j (Nat.lt_succ_self j)]

theorem cutChart_act_agree (h : Walls d) {M : ℕ} {ss : List ℚ} (hs : IsSlopeList d μ M ss)
    {F : Series} (eF : Entire F) :
    AgreeBelow (M+1) ((cutChart h μ ν).act F) (wallPrefix h (cutPrefix ν ss) F) := by
  obtain ⟨hZ,hR⟩ := cutChart_agree (ν := ν) h hs
  rw [← finiteCutChart_substitution h _ eF]
  exact ChartMap.act_agree_chart hZ hR F

/-- When the cuts differ by at most one deck window, the chart of the intervening walls
intertwines the corresponding standard actions. -/
theorem cutChart_intertwines (h : Walls d) (hμν : μ ≤ ν) (hν : ν ≤ μ + d.n) {F : Series} (eF : Entire F) :
    (standardChart h μ).act ((cutChart h μ ν).act F) = (cutChart h μ ν).act ((standardChart h ν).act F) := by
  apply PowerSeries.ext
  intro j
  obtain ⟨ss, hs⟩ := exists_isSlopeList d μ j
  obtain ⟨tt, ht⟩ := exists_isSlopeList d ν j
  have eA := cutChart_regular h μ ν
  have eS := standardChart_regular h ν
  have hC := cutChart_act_agree (ν := ν) h hs eF
  have hS := standardChart_act_agree h ht eF
  have hFold := foldr_flow_agree poleDerivative 0 (j+1) hS (wall h) (wall h) (fun _ _ _ ↦ rfl)
    (cutPrefix ν ss)
  have hInput : AgreeBelow (j+1) (standardStep h ss ((cutChart h μ ν).act F))
      (standardStep h ss (wallPrefix h (cutPrefix ν ss) F)) :=
    poleStandardStep_input_agree h ss 0 (j+1) hC
  rw [standardChart_act_agree h hs (ChartMap.act_entire eA.1 eA.2.1 eF) j (Nat.lt_succ_self j),
    hInput j (Nat.lt_succ_self j),
    standardStep_cutPrefix h hs ht hμν hν eF,
    cutChart_act_agree (ν := ν) h hs (ChartMap.act_entire eS.1 eS.2.1 eF) j (Nat.lt_succ_self j)]
  exact (hFold j (Nat.lt_succ_self j)).symm

end FormalNeighborhoods
