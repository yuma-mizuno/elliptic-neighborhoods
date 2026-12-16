module

public import FormalNeighborhoods.Completion.Joint
public import FormalNeighborhoods.Completion.Uniform
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Families with varying period

On every compact set of parameters, the numerator of the differential equation
is uniformly bounded near the lower end. This estimate propagates to the next
row by the uniform primitive theorem.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open Filter
open scoped Topology

namespace WallFamily
variable {n r : ℕ} (F : WallFamily n r)

/-- The upper and wall parameters paired with an independent lower parameter. -/
abbrev Input (r : ℕ) := Parameters r × ℂ

/-- Analyticity on the extended domain and eventual boundedness toward the lower end uniformly on
compact sets of the other parameters. -/
structure Regular (f : Input r → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f F.extendedDomain
  bound : ∀ K ⊆ F.domain, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ u in comap Complex.im atBot, ∀ p ∈ K, ‖f (p,u)‖ ≤ C

namespace Regular
variable {F} {f g : Input r → ℂ}

theorem const (a : ℂ) : F.Regular (fun _ ↦ a) :=
  ⟨analyticOnNhd_const, fun _ _ _ ↦ ⟨‖a‖, norm_nonneg _, Eventually.of_forall fun _ _ _ ↦ le_rfl⟩⟩

theorem below {f : ℂ → ℂ} (h : RegularBelow f) : F.Regular (fun q ↦ f q.2) := by
  constructor
  · have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have ha : DifferentiableOn ℂ f {z : ℂ | z.im < 0} :=
      fun z hz ↦ (h.diff z hz).differentiableWithinAt
    exact fun q hq ↦ (ha.analyticOnNhd ho _ hq.2).comp_of_eq (f := Prod.snd) analyticAt_snd rfl
  · obtain ⟨C,hC,e⟩ := h.bound
    exact fun _ _ _ ↦ ⟨C,hC,e.mono fun _ hu _ _ ↦ hu⟩

theorem mul (hf : F.Regular f) (hg : F.Regular g) : F.Regular (fun q ↦ f q * g q) := by
  refine ⟨hf.analytic.mul hg.analytic, fun K hK hc ↦ ?_⟩
  obtain ⟨C, hC, e⟩ := hf.bound K hK hc
  obtain ⟨D, hD, e'⟩ := hg.bound K hK hc
  refine ⟨C * D, by positivity, ?_⟩
  filter_upwards [e, e'] with u hu hu'
  intro p hp
  rw [norm_mul]
  exact mul_le_mul (hu p hp) (hu' p hp) (norm_nonneg _) hC

theorem add (hf : F.Regular f) (hg : F.Regular g) : F.Regular (fun q ↦ f q + g q) := by
  refine ⟨hf.analytic.add hg.analytic, fun K hK hc ↦ ?_⟩
  obtain ⟨C, hC, e⟩ := hf.bound K hK hc
  obtain ⟨D, hD, e'⟩ := hg.bound K hK hc
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [e, e'] with u hu hu'
  exact fun p hp ↦ (norm_add_le _ _).trans (add_le_add (hu p hp) (hu' p hp))

theorem sum {ι : Type} (s : Finset ι) {G : ι → Input r → ℂ}
    (h : ∀ i ∈ s, F.Regular (G i)) : F.Regular (fun q ↦ ∑ i ∈ s, G i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (F := F) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem of_limit {H : Parameters r → ℂ → ℂ} {g : Parameters r → ℂ}
    (hH : AnalyticOnNhd ℂ (fun q ↦ H q.1 q.2) F.extendedDomain)
    (ht : F.HasLimit H g) (hg : AnalyticOnNhd ℂ g F.domain) :
    F.Regular (fun q ↦ H q.1 q.2) := by
  refine ⟨hH, fun K hK hc ↦ ?_⟩
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hg.continuousOn.mono hK)
  refine ⟨|B|+1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht K hK hc) 1 one_pos] with u hu
  intro p hp
  have he := hu p hp
  rw [dist_comm, dist_eq_norm] at he
  exact (norm_le_norm_sub_add (H p u) (g p)).trans (by linarith [hB p hp, le_abs_self B])

end Regular

/-- Parameter-dependent theta rows of all degrees for a wall family and its lower parameter. -/
abbrev Rows (n r : ℕ) := Parameters r → ℂ → (m : ℕ) → Fin (n*m) → ℂ

/-- Only the degree enters the Fourier series defining the numerator. -/
def refData : Data := ⟨n, F.positive, Complex.I, by simp⟩

theorem numerator_regular (H : Rows n r) {m : ℕ}
    (low : ∀ a < m, ∀ i, F.Regular (fun q ↦ H q.1 q.2 a i))
    (k : Fin (n*m)) :
    F.Regular (fun q ↦ anomalyNumerator F.refData (H q.1) m k q.2) := by
  unfold anomalyNumerator
  refine (Regular.const _).mul (Regular.sum _ fun a _ ↦ ?_)
  dsimp only
  refine (Regular.const _).mul (Regular.sum _ fun i _ ↦ Regular.sum _ fun j _ ↦ ?_)
  have ha : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ by
    have hi := Nat.zero_lt_of_lt i.isLt
    simp [refData, h] at hi
  exact ((Regular.below (regular_starMatrix (productFormula F.refData) i j
    (k.cast (by rw [Nat.add_sub_of_le a.isLt.le]; rfl)))).mul (low _ a.isLt i)).mul (low _ (by omega) j)

/-- The complex half-period formed from the upper and lower parameters. -/
def period (q : Input r) : ℂ := (q.1.1 - q.2) / (2 * Complex.I)
/-- The analytic right-hand side obtained from a numerator by dividing by the half-period and its
logarithmic square root. -/
def rhs (f : Input r → ℂ) (q : Input r) : ℂ :=
  f q / (period q * Complex.exp (Complex.log (period q) / 2))

theorem analytic_rhs {f : Input r → ℂ} (hf : F.Regular f) :
    AnalyticOnNhd ℂ (rhs f) F.extendedDomain := by
  intro q hq
  have ha : AnalyticAt ℂ period q :=
    ((analyticAt_fst.comp analyticAt_fst).sub analyticAt_snd).div
      analyticAt_const (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hpos : 0 < (period q).re := halfPeriod_pos (F.data q.1 hq.1) hq.2
  have hn : period q ≠ 0 := halfPeriod_ne_zero (F.data q.1 hq.1) hq.2
  exact (hf.analytic q hq).div (ha.mul (((ha.clog (Or.inl hpos)).div
    analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).cexp)) (mul_ne_zero hn (Complex.exp_ne_zero _))

theorem regular_solution (H : Rows n r)
    (sol : ∀ p hp, IsCompletion (d := F.data p hp) (F.walls p) (H p))
    (m : ℕ) (k : Fin (n*m)) :
    F.Regular (fun q ↦ H q.1 q.2 m k) ∧
      F.HasLimit (fun p u ↦ H p u m k) (fun p ↦ F.walls p m k) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let f := fun q : Input r ↦ anomalyNumerator F.refData (H q.1) m k q.2
    have hf : F.Regular f := F.numerator_regular H (fun a ha i ↦ (ih a ha i).1) k
    have hd (p : Parameters r) (hp : p ∈ F.domain) (u : ℂ) (hu : u.im < 0) :
        HasDerivAt (fun v ↦ H p v m k) (rhs f (p,u)) u := by
      have e := (sol p hp).equation m k u hu
      rw [anomaly_eq_div (productFormula (F.data p hp)) (H p) m k hu] at e
      exact e
    have ht : F.HasLimit (fun p u ↦ H p u m k) (fun p ↦ F.walls p m k) := by
      intro K hK hc
      obtain ⟨C,hC,e⟩ := hf.bound K hK hc
      refine uniform_primitive_limit (F := fun p u ↦ H p u m k) (f := fun p u ↦ rhs f (p,u))
        (fun p hp ↦ hd p (hK hp)) (fun p hp ↦ (sol p (hK hp)).initial m k)
        (show 0 ≤ 4 * C by positivity) ?_
      filter_upwards [e, tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with u he hu
      exact fun p hp ↦ norm_div_halfPeriod_le (F.data p (hK hp)) hu hC (he p hp)
    exact ⟨Regular.of_limit (F.analytic_primitive (F.holomorphic m k) (F.analytic_rhs hf)
      hd ht) ht (F.holomorphic m k), ht⟩

end WallFamily

/-- A holomorphic wall family has a unique completion jointly analytic in its parameters and the
independent lower variable. -/
theorem existsUnique_familyCompletion {n r : ℕ} (F : WallFamily n r) :
    ∃! H, F.IsHolomorphicCompletion H := by
  classical
  let H : WallFamily.Rows n r := fun p ↦ if hp : p ∈ F.domain then
    completion (d := F.data p hp) (F.walls p) else 0
  have sol (p) (hp : p ∈ F.domain) :
      IsCompletion (d := F.data p hp) (F.walls p) (H p) := by
    have e : H p = completion (d := F.data p hp) (F.walls p) := dite_eq_left hp
    rw [e]
    exact completion_spec (d := F.data p hp) _
  have outside (p) (hp : p ∉ F.domain) : H p = 0 := dite_eq_right hp
  have h := F.regular_solution H sol
  refine ⟨H, ⟨outside, sol, fun m k ↦ (h m k).1.analytic, fun m k ↦ (h m k).2⟩, ?_⟩
  intro G hG
  funext p
  by_cases hp : p ∈ F.domain
  · exact (hG.2.1 p hp).unique (sol p hp)
  · rw [hG.1 p hp, outside p hp]

end FormalNeighborhoods
