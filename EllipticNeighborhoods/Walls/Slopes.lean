module

public import EllipticNeighborhoods.Walls.Standard

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval

/-! Enumeration of the finitely many slopes contributing at a finite height. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open Finset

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

end EllipticNeighborhoods
