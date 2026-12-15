module

public import EllipticNeighborhoods.Completion.Walls
import TauCeti.Analysis.Complex.HasPrimitives.SimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! A primitive normalized at the lower end of the half-plane. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter
open scoped Topology

/-- A uniform tail bound, with no restriction on the real part. -/
def DecaysBelow (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in comap Complex.im atBot,
    ‖f z‖ ≤ C / ((-z.im) * Real.sqrt (-z.im))

private theorem primitive_diameter {F : ℂ → ℂ} {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (bound : ∀ a : ℝ, B ≤ a → ∀ u v : ℂ, u.im ≤ -a → v.im ≤ -a →
      dist (F u) (F v) ≤ C / (a * Real.sqrt a) * dist u v)
    (n : ℕ) {a : ℝ} (ha : B ≤ a) (u v : ℂ) (hu : u.im ≤ -a) (hv : v.im ≤ -a)
    (h : dist u v ≤ 4 ^ n * a) : dist (F u) (F v) ≤ 12 * C / Real.sqrt a := by
  induction n generalizing a u v with
  | zero =>
    have ha' := hB.trans_le ha
    apply (bound a ha u v hu hv).trans
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C / (a * Real.sqrt a))).trans
    rw [pow_zero, one_mul, div_mul_eq_div_div_swap, div_mul_cancel₀ _ ha'.ne']
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  | succ n ih =>
    have ha' := hB.trans_le ha
    let t : ℂ := ⟨0, 3 * a⟩
    have step (x : ℂ) (hx : x.im ≤ -a) :
        dist (F x) (F (x - t)) ≤ 3 * C / Real.sqrt a := by
      apply (bound a ha x (x - t) hx (by simp only [Complex.sub_im, t]; linarith)).trans
      have ht : dist x (x - t) = 3 * a := by
        rw [dist_eq_norm, sub_sub_cancel]
        have e : t = ((3 * a : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [t]
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      rw [ht]
      exact le_of_eq (by field_simp)
    have mid := ih (a := 4 * a) (by linarith) (u - t) (v - t)
      (by simp only [Complex.sub_im, t]; linarith)
      (by simp only [Complex.sub_im, t]; linarith)
      (by rw [dist_sub_right, ← mul_assoc, ← pow_succ]; exact h)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at mid
    refine (dist_triangle4 _ (F (u - t)) (F (v - t)) _).trans ?_
    rw [dist_comm (F (v - t)) (F v)]
    apply (add_le_add (add_le_add (step u hu) mid) (step v hv)).trans
    exact le_of_eq (by ring)

/-- Compare two points far down the half-plane by moving both down by three times
their common depth. The bound halves on each step, independently of their separation. -/
theorem tendsto_primitive_below {F f : ℂ → ℂ}
    (hF : ∀ z : ℂ, z.im < 0 → HasDerivAt F (f z) z) (hf : DecaysBelow f) :
    ∃ c : ℂ, Tendsto F (comap Complex.im atBot) (𝓝 c) := by
  obtain ⟨C, hC, htail⟩ := hf
  obtain ⟨s, hs, hsub⟩ := mem_comap.mp htail
  obtain ⟨r, hr⟩ := mem_atBot_sets.mp hs
  let B := max 1 (-r)
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have bound (a : ℝ) (ha : B ≤ a) (u v : ℂ) (hu : u.im ≤ -a) (hv : v.im ≤ -a) :
      dist (F u) (F v) ≤ C / (a * Real.sqrt a) * dist u v := by
    have ha' := hB.trans_le ha
    have hder (z : ℂ) (hz : z.im ≤ -a) := hF z (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_halfSpace_im_le (-a)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hder z hz).differentiableAt) ?_ hv hu
    intro z hz
    change z.im ≤ -a at hz
    rw [(hder z hz).deriv]
    have hza : a ≤ -z.im := by linarith
    have hr' : -r ≤ a := (le_max_right _ _).trans ha
    have h₁ : ‖f z‖ ≤ C / ((-z.im) * Real.sqrt (-z.im)) := hsub (hr z.im (by linarith))
    exact h₁.trans (div_le_div_of_nonneg_left hC (by positivity)
      (mul_le_mul hza (Real.sqrt_le_sqrt hza) (Real.sqrt_nonneg _) (ha'.le.trans hza)))
  have := im_atBot_neBot
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := ((eventually_ge_atTop B).and
    ((Real.tendsto_sqrt_atTop.const_div_atTop (12 * C)).eventually (gt_mem_nhds hε))).exists
  have ha' := hB.trans_le ha
  refine ⟨F '' {u : ℂ | u.im ≤ -a}, ?_, ?_⟩
  · exact mem_map.mpr (Filter.mem_of_superset
      (tendsto_comap.eventually (eventually_le_atBot (-a))) (Set.subset_preimage_image _ _))
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist u v / a) (by norm_num : (1 : ℝ) < 4)
    exact (primitive_diameter hB hC bound n ha u v hu hv ((div_lt_iff₀ ha').mp hn).le).trans_lt he

/-- The additive constant is fixed by the limit along the entire lower end. -/
theorem primitiveAtMinusIInfinity {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, z.im < 0 → DifferentiableAt ℂ f z) (hf : DecaysBelow f) (a : ℂ) :
    ∃ F : ℂ → ℂ, (∀ z : ℂ, z.im < 0 → HasDerivAt F (f z) z) ∧
      Tendsto F (comap Complex.im atBot) (𝓝 a) := by
  have ho : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have h : DifferentiableOn ℂ f {z : ℂ | z.im < 0} :=
    fun z hz ↦ (hd z hz).differentiableWithinAt
  obtain ⟨G, hG⟩ := h.isExactOn_of_isSimplyConnected ho
    ((convex_halfSpace_im_lt 0).isSimplyConnected ⟨-Complex.I, by simp⟩)
  obtain ⟨c, hc⟩ := tendsto_primitive_below hG hf
  refine ⟨fun z ↦ G z - c + a, fun z hz ↦ ((hG z hz).sub_const c).add_const a, ?_⟩
  simpa only [sub_self, zero_add] using (hc.sub_const c).add_const a

end EllipticNeighborhoods
