module

public import FormalNeighborhoods.Completion.Primitive
public import FormalNeighborhoods.Completion.Regular
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Regularity and decay of the inhomogeneous term at each height. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology ComplexConjugate

variable {d : Data}

/-- The complex half-period formed from the difference between the upper and lower parameters. -/
def halfPeriod (d : Data) (u : ℂ) : ℂ := (d.τ - u) / (2 * Complex.I)
/-- The logarithmic square root of the complex half-period on the lower-parameter domain. -/
def rootPeriod (d : Data) (u : ℂ) : ℂ := Complex.exp (Complex.log (halfPeriod d u) / 2)

theorem halfPeriod_re (d : Data) (u : ℂ) :
    (halfPeriod d u).re = (d.τ.im - u.im) / 2 := by
  rw [halfPeriod, ← div_div, Complex.div_I]
  simp [Complex.div_ofNat_im]

theorem halfPeriod_pos (d : Data) {u : ℂ} (hu : u.im < 0) : 0 < (halfPeriod d u).re := by
  rw [halfPeriod_re]
  linarith [d.hτ]

theorem halfPeriod_ne_zero (d : Data) {u : ℂ} (hu : u.im < 0) : halfPeriod d u ≠ 0 :=
  fun h ↦ (halfPeriod_pos d hu).ne' (congrArg Complex.re h)

theorem rootPeriod_sq (d : Data) {u : ℂ} (hu : u.im < 0) :
    rootPeriod d u ^ 2 = halfPeriod d u := by
  rw [rootPeriod, sq, ← Complex.exp_add, add_halves, Complex.exp_log (halfPeriod_ne_zero d hu)]

theorem norm_rootPeriod (d : Data) {u : ℂ} (hu : u.im < 0) :
    ‖rootPeriod d u‖ = Real.sqrt ‖halfPeriod d u‖ := by
  rw [← rootPeriod_sq d hu, norm_pow, Real.sqrt_sq (norm_nonneg _)]

theorem norm_div_halfPeriod_le (d : Data) {u z : ℂ} (h : u.im < 0)
    {C : ℝ} (hC : 0 ≤ C) (hu : ‖z‖ ≤ C) :
    ‖z / (halfPeriod d u * rootPeriod d u)‖ ≤ 4 * C / ((-u.im) * Real.sqrt (-u.im)) := by
  have hneg := neg_pos.mpr h
  have hp := norm_pos_iff.mpr (halfPeriod_ne_zero d h)
  have hy : -u.im ≤ 2 * ‖halfPeriod d u‖ := by
    have := (halfPeriod d u).re_le_norm
    rw [halfPeriod_re] at this
    linarith [d.hτ]
  have hs : Real.sqrt (-u.im) ≤ 2 * Real.sqrt ‖halfPeriod d u‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith
  rw [norm_div, norm_mul, norm_rootPeriod d h, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * (2 * ‖halfPeriod d u‖ * (2 * Real.sqrt ‖halfPeriod d u‖)) :=
      mul_le_mul hu (mul_le_mul hy hs (by positivity) (by positivity)) (by positivity) hC
    _ = _ := by ring

theorem halfPeriod_decay (d : Data) {g : ℂ → ℂ} (hg : RegularBelow g) :
    DecaysBelow (fun u ↦ g u / (halfPeriod d u * rootPeriod d u)) := by
  obtain ⟨C, hC, e⟩ := hg.bound
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [e, tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with u hu h
  change u.im < 0 at h
  exact norm_div_halfPeriod_le d h hC hu

/-- The numerator of the anomaly obtained by summing the products of lower-degree rows against the
theta structure constants. -/
def anomalyNumerator (d : Data) (H : ℂ → Walls d) (m : ℕ) (k : Fin (d.n * m)) (u : ℂ) : ℂ :=
  (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * Complex.I) *
    ∑ a : Fin m,
      let b := m-a.val
      let r : Fin (d.n*(a.val+b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
      (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
        ∑ i : Fin (d.n*a.val), ∑ j : Fin (d.n*b),
          (∑' p : ℤ, starTerm d u a.val b i j r.val p) * H u a.val i * H u b j

theorem regular_anomalyNumerator (hp : ProductFormula d) {H : ℂ → Walls d}
    {m : ℕ} (hH : ∀ a < m, ∀ j, RegularBelow (fun u ↦ H u a j)) (k : Fin (d.n * m)) :
    RegularBelow (anomalyNumerator d H m k) := by
  unfold anomalyNumerator
  refine (RegularBelow.const _).mul (RegularBelow.sum _ fun a _ ↦ ?_)
  dsimp only
  refine (RegularBelow.const _).mul (RegularBelow.sum _ fun i _ ↦
    RegularBelow.sum _ fun j _ ↦ ?_)
  have ha : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ by
    have hi := Nat.zero_lt_of_lt i.isLt
    rw [h, Nat.mul_zero] at hi
    omega
  exact ((regular_starMatrix hp i j (k.cast (by rw [Nat.add_sub_of_le a.isLt.le]))).mul
    (hH _ a.isLt i)).mul (hH _ (by omega) j)

theorem anomaly_eq_div (hp : ProductFormula d) (H : ℂ → Walls d) (m : ℕ)
    (k : Fin (d.n * m)) {u : ℂ} (hu : u.im < 0) :
    anomaly d u (H u) m k = anomalyNumerator d H m k u /
      (halfPeriod d u * rootPeriod d u) := by
  unfold anomaly anomalyNumerator
  rw [dite_eq_left hu]
  dsimp only
  rw [mul_div_right_comm, div_div, ← mul_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(hp u hu a.val (m - a.val) i j (k.cast (by rw [Nat.add_sub_of_le a.isLt.le]))).tsum_eq]

theorem anomaly_primitive (hp : ProductFormula d) {H : ℂ → Walls d}
    {m : ℕ} (hH : ∀ a < m, ∀ j, RegularBelow (fun u ↦ H u a j)) (k : Fin (d.n * m))
    (c : ℂ) : ∃ F : ℂ → ℂ, (∀ u : ℂ, u.im < 0 → HasDerivAt F (anomaly d u (H u) m k) u) ∧
        Tendsto F (comap Complex.im atBot) (𝓝 c) := by
  have hg := regular_anomalyNumerator hp hH k
  have hd (u : ℂ) (hu : u.im < 0) : DifferentiableAt ℂ
      (fun z ↦ anomalyNumerator d H m k z / (halfPeriod d z * rootPeriod d z)) u := by
    have hy : DifferentiableAt ℂ (halfPeriod d) u := by unfold halfPeriod; fun_prop
    have hlog := hy.clog (Or.inl (halfPeriod_pos d hu))
    exact (hg.diff u hu).div (hy.mul (hlog.div_const 2).cexp)
      (mul_ne_zero (halfPeriod_ne_zero d hu) (Complex.exp_ne_zero _))
  obtain ⟨F, hF, hf⟩ := primitiveAtMinusIInfinity hd (halfPeriod_decay d hg) c
  refine ⟨F, fun u hu ↦ ?_, hf⟩
  rw [anomaly_eq_div hp H m k hu]
  exact hF u hu

end FormalNeighborhoods
