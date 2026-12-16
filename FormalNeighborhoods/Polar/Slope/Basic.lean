module

public import FormalNeighborhoods.Formal.Wall.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval

/-!
# Ordered slopes in a finite wall window

A finite jet sees only slopes whose product with one of its positive degrees is integral. Sorting those slopes in the cut window gives a unique list, and smaller depths are obtained by filtering.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open Finset

/-- Every finite transverse depth and real cut admit a sorted list of the relevant wall slopes. -/
theorem exists_isSlopeList (d : Data) (μ : ℝ) (M : ℕ) : ∃ ss, IsSlopeList d μ M ss := by
  classical
  let B : ℤ := ⌈(|μ| + (d.n : ℝ)) * M⌉
  let bounds (s : ℚ) : Prop :=
    μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)
  let S := (((range (M + 1)) ×ˢ Icc (-B) B).image fun t : ℕ × ℤ ↦
    (t.2 : ℚ) / (t.1 : ℚ)).filter bounds
  refine ⟨S.sort, List.sortedLT_iff_pairwise.mp S.sortedLT_sort, ?_⟩
  intro s
  rw [mem_sort, mem_filter]
  refine ⟨And.right, fun hs ↦ ⟨?_, hs⟩⟩
  obtain ⟨hμ, hμ', m, hm, hmM, p, hp⟩ := hs
  have hp' : (s : ℝ) * (m : ℝ) = (p : ℝ) := by exact_mod_cast hp
  have hμ₀ := neg_abs_le μ
  have hμ₁ := le_abs_self μ
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM
  have hd₀ : (0 : ℝ) ≤ d.n := Nat.cast_nonneg _
  have hs₀ : |(s : ℝ)| ≤ |μ| + d.n := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpB : |(p : ℝ)| ≤ (B : ℝ) := by
    calc
      _ = |(s : ℝ)| * (m : ℝ) := by rw [← hp', abs_mul, abs_of_nonneg hm₀]
      _ ≤ (|μ| + d.n) * M := mul_le_mul hs₀ hmM' hm₀ (add_nonneg (abs_nonneg _) hd₀)
      _ ≤ _ := Int.le_ceil _
  have hpB₀ : -B ≤ p := by exact_mod_cast (abs_le.mp hpB).1
  have hpB₁ : p ≤ B := by exact_mod_cast (abs_le.mp hpB).2
  exact mem_image.mpr ⟨⟨m, p⟩, mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hmM),
    mem_Icc.mpr ⟨hpB₀, hpB₁⟩⟩, (div_eq_iff (by exact_mod_cast hm.ne')).2 hp.symm⟩

theorem IsSlopeList.eq {d : Data} {μ : ℝ} {M : ℕ} {ss tt : List ℚ}
    (hs : IsSlopeList d μ M ss) (ht : IsSlopeList d μ M tt) : ss = tt := by
  exact hs.1.eq_of_mem_iff ht.1 fun s ↦ (hs.2 s).trans (ht.2 s).symm

/-- The slope has integral product with at least one positive degree through the chosen height. -/
def HitsDegree (M : ℕ) (s : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

theorem IsSlopeList.filter_hitsDegree {d : Data} {μ : ℝ} {M N : ℕ} {ss : List ℚ}
    (hs : IsSlopeList d μ M ss) (hNM : N ≤ M) :
    letI := Classical.decPred (HitsDegree N)
    IsSlopeList d μ N (ss.filter fun s ↦ decide (HitsDegree N s)) := by
  classical
  refine ⟨hs.1.filter _, fun s ↦ ?_⟩
  rw [List.mem_filter, decide_eq_true_eq, hs.2]
  constructor
  · rintro ⟨⟨hl, hu, _⟩, hN⟩
    exact ⟨hl, hu, hN⟩
  · rintro ⟨hl, hu, hN⟩
    exact ⟨⟨hl, hu, (by
      obtain ⟨j, hj, hjN, p, hp⟩ := hN
      exact ⟨j, hj, hjN.trans hNM, p, hp⟩)⟩, hN⟩

end FormalNeighborhoods
