module

public import FormalNeighborhoods.Completion.Walls
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Regularity of the conjugate product matrix on the lower half-plane. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology ComplexConjugate

/-- Holomorphic in the lower half-plane and uniformly bounded near its lower end. -/
structure RegularBelow (f : ℂ → ℂ) : Prop where
  diff : ∀ u : ℂ, u.im < 0 → DifferentiableAt ℂ f u
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in comap Complex.im atBot, ‖f u‖ ≤ C

namespace RegularBelow

variable {f g : ℂ → ℂ}

theorem const (a : ℂ) : RegularBelow (fun _ ↦ a) :=
  ⟨fun _ _ ↦ differentiableAt_const _, ‖a‖, norm_nonneg _, Eventually.of_forall fun _ ↦ le_rfl⟩

theorem of_limit (a : ℂ) (hf : ∀ u : ℂ, u.im < 0 → DifferentiableAt ℂ f u)
    (h : Tendsto f (comap Complex.im atBot) (𝓝 a)) : RegularBelow f := by
  refine ⟨hf, ‖a‖ + 1, by positivity, ?_⟩
  exact (h.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hz ↦ hz.le

theorem mul (hf : RegularBelow f) (hg : RegularBelow g) :
    RegularBelow (fun z ↦ f z * g z) := by
  obtain ⟨C, hC, e⟩ := hf.bound
  obtain ⟨D, hD, e'⟩ := hg.bound
  refine ⟨fun u hu ↦ (hf.diff u hu).mul (hg.diff u hu), C * D, by positivity, ?_⟩
  filter_upwards [e, e'] with z hz hz'
  rw [norm_mul]
  exact mul_le_mul hz hz' (norm_nonneg _) hC

theorem add (hf : RegularBelow f) (hg : RegularBelow g) :
    RegularBelow (fun z ↦ f z + g z) := by
  obtain ⟨C, hC, e⟩ := hf.bound
  obtain ⟨D, hD, e'⟩ := hg.bound
  refine ⟨fun u hu ↦ (hf.diff u hu).add (hg.diff u hu), C + D, by positivity, ?_⟩
  filter_upwards [e, e'] with z hz hz'
  exact (norm_add_le _ _).trans (add_le_add hz hz')

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, RegularBelow (F i)) : RegularBelow (fun z ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem indicator_one : RegularBelow (fun u : ℂ ↦ if u.im < 0 then 1 else 0) := by
  refine RegularBelow.of_limit 1 (fun u hu ↦ ?_) ?_
  · apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hu)] with z hz
    exact ite_eq_left hz
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with z hz
    exact (ite_eq_left hz).symm

end RegularBelow

variable {d : Data} {a b : ℕ}

private theorem norm_starTerm_mono (i : Fin (d.n*a)) (j : Fin (d.n*b)) (k p : ℤ)
    {u v : ℂ} (h : u.im ≤ v.im) :
    ‖starTerm d u a b i j k p‖ ≤ ‖starTerm d v a b i j k p‖ := by
  let r := (((a : ℝ) + b) * p - a * (k : ℝ))^2 / (2 * d.n * a * b * ((a : ℝ) + b))
  have hr : 0 ≤ r := by unfold r; positivity
  have eq (z : ℂ) :
      -kappa * z * (((a : ℂ) + b) * p - a * (k : ℂ))^2 /
        (2 * d.n * a * b * ((a : ℂ) + b)) = -kappa * z * (r : ℂ) := by
    unfold r
    push_cast
    rw [mul_div_assoc]
  unfold starTerm
  split
  · rw [eq, eq, Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
    simp [kappa, Complex.mul_re, Complex.mul_im]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hr
  · exact le_rfl

/-- Uniform convergence below any fixed horizontal line follows by comparison
with the absolutely summable series at one point of that line. -/
theorem regular_starMatrix (hp : ProductFormula d) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k : Fin (d.n*(a+b))) :
    RegularBelow (fun z ↦ ∑' p : ℤ, starTerm d z a b i j k.val p) := by
  have hs (z : ℂ) (hz : z.im < 0) := (hp z hz a b i j k).summable.norm
  constructor
  · intro u hu
    let v : ℂ := ⟨0, u.im / 2⟩
    have hv : v.im < 0 := by change u.im / 2 < 0; linarith
    have ho : IsOpen {z : ℂ | z.im < v.im} := isOpen_lt Complex.continuous_im continuous_const
    refine (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun p z ↦ starTerm d z a b i j k.val p) (hs v hv) ?_ ho
      (fun p z hz ↦ norm_starTerm_mono i j k.val p (le_of_lt hz))).differentiableAt
        (ho.mem_nhds (show u.im < v.im by change u.im < u.im / 2; linarith))
    intro p
    unfold starTerm
    split <;> fun_prop
  · let v := -Complex.I
    have hv : v.im < 0 := by simp [v]
    refine ⟨∑' p, ‖starTerm d v a b i j k.val p‖, tsum_nonneg fun _ ↦ norm_nonneg _, ?_⟩
    filter_upwards [tendsto_comap.eventually (eventually_le_atBot v.im)] with z hz
    have h := hs z (lt_of_le_of_lt hz hv)
    exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum
      (fun p ↦ norm_starTerm_mono i j k.val p hz) (hs v hv))

end FormalNeighborhoods
