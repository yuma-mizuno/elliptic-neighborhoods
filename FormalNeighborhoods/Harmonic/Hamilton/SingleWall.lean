module

public import FormalNeighborhoods.Harmonic.Hamilton.Approximation
public import FormalNeighborhoods.Harmonic.Hamilton.Horizontal.Bounds
import TauCeti.Analysis.Calculus.IntervalIntegral.ParametricPrimitive

/-! Exact transport at one rational slope and convergence to its wall automorphism. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

variable {d : Data} {m : ℕ} {a b : ℝ}

/-- The horizontal center of the Gaussian attached to a rational wall slope. -/
def wallCenter (d : Data) (q : ℚ) : ℝ := -(q : ℝ) / d.n

/-- The degree-dependent concentration parameter of a wall Gaussian at the given depth. -/
def wallWidth (d : Data) (t : ℝ) (m : ℕ) := (d.n * m : ℝ) * (d.τ.im + Real.exp t)

theorem wallWidth_pos (d : Data) (t : ℝ) (hm : 0 < m) : 0 < wallWidth d t m := by
  have hn := d.hn
  have hτ := d.hτ
  unfold wallWidth
  positivity

/-- The Gaussian weight applied to the single wall Hamiltonian. -/
def wallWeight (d : Data) (q : ℚ) (t : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  gaussianDensity (wallWidth d t m) (s - wallCenter d q)

theorem wallWeight_smooth (d : Data) (q : ℚ) (t : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (wallWeight d q t m) := by
  exact Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (fun s : ℝ ↦ gaussianDensity (wallWidth d t m) (s - wallCenter d q)) by
      unfold gaussianDensity; fun_prop)

/-- The integral of a wall's Gaussian weight over the given horizontal interval. -/
def wallMass (d : Data) (q : ℚ) (a t : ℝ) (m : ℕ) (s : ℝ) : ℂ :=
  ∫ r in a..s, wallWeight d q t m r

theorem wallMass_smooth (d : Data) (q : ℚ) (a t : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (wallMass d q a t m) := by
  unfold wallMass
  simpa only [show (∞ : WithTop ℕ∞) + 1 = ∞ by simp] using
    intervalIntegral.contDiff_primitive_of_contDiff (wallWeight_smooth d q t m) a

theorem wallMass_tendsto {q : ℚ} (ha : a < wallCenter d q) (hb : wallCenter d q < b)
    (hm : 0 < m) : Tendsto (fun t ↦ wallMass d q a t m b) atTop (𝓝 1) := by
  have hn := d.hn
  have hw : Tendsto (fun t ↦ wallWidth d t m) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_const_nhds.add_atTop Real.tendsto_exp_atTop)
  have he := Complex.continuous_ofReal.continuousAt.tendsto.comp ((rho_interval_mass ha hb).comp hw)
  simp only [wallMass,wallWeight,intervalIntegral.integral_ofReal]
  simp only [intervalIntegral.integral_of_le (ha.trans hb).le, ← integral_Icc_eq_integral_Ioc]
  simpa only [Function.comp_def, Complex.ofReal_one] using he

/-- The time-dependent Hamiltonian path obtained by weighting a single wall by its Gaussian profile.
-/
def singleWall (h : Walls d) (q : ℚ) (t : ℝ) : HamiltonPath :=
  wallPath h q (wallWeight d q t) fun j ↦ (wallWeight_smooth d q t j).continuous

/-- The constant Hamiltonian path obtained by weighting each degree of the wall by its integrated
Gaussian mass on the interval. -/
def integratedWall (h : Walls d) (q : ℚ) (a b t : ℝ) : HamiltonPath :=
  constPath (scaledWall h q (fun m ↦ wallMass d q a t m b)) (scaledWall_positive _ _ _)

theorem transport_singleWall (h : Walls d) (q : ℚ) (a b t : ℝ) (F : entireSeries) :
    transport (singleWall h q t) a b F = transport (integratedWall h q a b t) 0 1 F := by
  refine transport_wallPath h q _ (wallMass d q a t) (wallWeight_smooth d q t)
    (wallMass_smooth d q a t) ?_ a b (by simp [wallMass]) F
  intro j s
  have hc := (wallWeight_smooth d q t j).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem bounded_singleWall (h : Walls d) (q : ℚ) (m : ℕ) (a b : ℝ) :
    BoundedPaths m a b (singleWall h q) := by
  apply boundedPaths_of_coeff
  intro j _ R _
  by_cases hj : j = 0
  · subst j
    refine ⟨0,le_rfl,fun t ↦ ?_⟩
    simp only [HamiltonPath.positive]
    exact massBound_zero _ _ _ le_rfl
  obtain ⟨C,hC,hb⟩ := discBound_exists j R (⟨wall h q,entire_wall _ _⟩ : entireSeries)
  refine ⟨C,hC,fun t ↦ ?_⟩
  have he := gaussianDensity_massBound a b R (wallWidth_pos d t (Nat.pos_of_ne_zero hj))
    (wallCenter d q)
  rw [← mul_one C]
  apply he.scale hC
  intro s _ z hz
  change ‖coeff j (scaledWall h q (fun m ↦ wallWeight d q t m s)).val z‖ ≤ _
  rw [coeff_scaledWall,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb j le_rfl z hz) (norm_nonneg _)

/-- The constant path with the unweighted wall Hamiltonian. -/
def wallConst (h : Walls d) (q : ℚ) : HamiltonPath :=
  constPath ⟨wall h q,entire_wall _ _⟩ (wall_positive _ _)

theorem integratedWall_close (h : Walls d) (q : ℚ) (ha : a < wallCenter d q)
    (hb : wallCenter d q < b) (m : ℕ) :
    ClosePaths m 0 1 (integratedWall h q a b) (fun _ ↦ wallConst h q) := by
  apply closePaths_of_coeff
  intro j _ R _ ε hε
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [HamiltonPath.positive,Pi.zero_apply,sub_zero]
    exact Eventually.of_forall fun _ ↦ massBound_zero _ _ _ hε.le
  obtain ⟨C,hC,hb'⟩ := discBound_exists j R (⟨wall h q,entire_wall _ _⟩ : entireSeries)
  filter_upwards [Metric.tendsto_nhds.mp (wallMass_tendsto ha hb hj) (ε/(C+1)) (by positivity)]
    with t ht
  refine ⟨fun _ ↦ ε,continuous_const,?_,by simp⟩
  intro s _ z hz
  change ‖coeff j (scaledWall h q (fun k ↦ wallMass d q a t k b)).val z - coeff j (wall h q) z‖ ≤ ε
  rw [coeff_scaledWall,← sub_one_mul,norm_mul]
  rw [dist_eq_norm] at ht
  apply le_trans (mul_le_mul_of_nonneg_left
    ((hb' j le_rfl z hz).trans (show C ≤ C+1 by linarith)) (norm_nonneg _))
  exact ((lt_div_iff₀ (by positivity : 0 < C+1)).mp ht).le

/-- Transport across a single wall converges to the corresponding wall flow as the Gaussian becomes
concentrated. -/
theorem singleWall_limit (h : Walls d) (q : ℚ) (ha : a < wallCenter d q)
    (hb : wallCenter d q < b) (m : ℕ) (F : entireSeries) :
    TendsThrough m (fun t ↦ transport (singleWall h q t) a b F) (wallAlgHom h q F) := by
  have he : wallAlgHom h q F = transport (wallConst h q) 0 1 F := by
    apply Subtype.ext
    change rayFlow h q F.val = _
    rw [rayFlow_eq_flow,wallConst,transport_constant]
  simp_rw [transport_singleWall,he]
  exact transport_approximation (boundedPaths_const _ _ _ _) (integratedWall_close h q ha hb m)
    (.const _ _) (.const _ _)

end FormalNeighborhoods
