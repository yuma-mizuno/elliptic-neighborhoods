module

public import EllipticNeighborhoods.Analysis.Modes
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Compact bounds for the integer modes of the vertical Gaussian. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Set

/-- A compact set of center parameters separated from the indicated centers has a uniform gap
from all those centers. -/
theorem exists_center_gap {D : ℝ} {K : Set ℝ} (hK : IsCompact K)
    {P : Set ℤ} (h : ∀ s ∈ K, ∀ p ∈ P, s ≠ -(p : ℝ) / D) :
    ∃ δ > 0, ∀ s ∈ K, ∀ p ∈ P, δ ≤ |s + (p : ℝ) / D| := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · exact ⟨1, zero_lt_one, fun _ hs ↦ hs.elim⟩
  rcases P.eq_empty_or_nonempty with rfl | hPn
  · exact ⟨1, zero_lt_one, fun _ _ _ hp ↦ hp.elim⟩
  let L := (fun r : ℝ ↦ (-D⁻¹) • r) '' (((↑) : ℤ → ℝ) '' P)
  have he (r : ℝ) : (-D⁻¹) • r = -r / D := by
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have hclosed : IsClosed L :=
    isClosedMap_smul₀ _ _ (Real.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete P))
  have hLn : L.Nonempty := (hPn.image _).image _
  obtain ⟨a, ha, hamin⟩ := hK.exists_isMinOn hKn (Metric.continuous_infDist_pt L).continuousOn
  have hdis (s : ℝ) (hs : s ∈ K) : s ∉ L := by
    rintro ⟨_, ⟨p,hp,rfl⟩, rfl⟩
    exact h _ hs p hp (he p)
  refine ⟨Metric.infDist a L, (hclosed.notMem_iff_infDist_pos hLn).mp (hdis a ha), ?_⟩
  intro s hs p hp
  have hpL : -(p : ℝ) / D ∈ L := ⟨p, ⟨p, hp, rfl⟩, he p⟩
  calc
    Metric.infDist a L ≤ Metric.infDist s L := hamin hs
    _ ≤ dist s (-(p : ℝ) / D) := Metric.infDist_le_dist_of_mem hpL
    _ = _ := by rw [Real.dist_eq, neg_div, sub_neg_eq_add]

/-- At depth one, the integer modes have a common summable majorant on bounded ranges of the
center parameter and of the logarithm of the base norm, with any fixed polynomial weight. -/
theorem exists_mode_majorant {d : Data} {m : ℕ} (hm : 0 < m) (S R : ℝ) (k : ℕ) :
    ∃ M : ℤ → ℝ, Summable M ∧ (∀ p, 0 ≤ M p) ∧
      ∀ (p : ℤ) {s : ℝ} {x : ℂ}, |s| ≤ S → x ≠ 0 → |Real.log ‖x‖| ≤ R →
        (1 + |(p : ℝ)|) ^ k * ‖mode d m p s (verticalParameter d.τ 1) x‖ ≤ M p := by
  let u := verticalParameter d.τ 1
  let D : ℝ := d.n * m
  let B := d.τ.im + 1
  let K := ‖Complex.sqrt (gaussianY d.τ u)‖
  let N := Real.sqrt (2 * D) * K
  let c := Real.pi / D
  let E := 2 * Real.pi * B * S + R
  let M := fun p : ℤ ↦ N * ((1 + |(p : ℝ)|) ^ k *
    Real.exp (-c * (p : ℝ) ^ 2 + E * |(p : ℝ)|))
  have hD : 0 < D := mul_pos (by exact_mod_cast d.hn) (by exact_mod_cast hm)
  have hc : 0 < c := div_pos Real.pi_pos hD
  have hu : u.im = -1 := by simp [u, verticalParameter]
  refine ⟨M, (summable_gaussian_polynomial hc E k).mul_left N, fun p ↦ by
    dsimp [M,N,K]
    positivity, ?_⟩
  intro p s x hs hx hR
  have hb : d.τ.im - u.im ≤ B := by rw [hu, sub_neg_eq_add]
  have h := mode_bound hm p hx zero_lt_one (le_of_eq hu) hb hs hR (le_refl K)
  have h' : ‖mode d m p s u x‖ ≤ N * Real.exp (-c * (p : ℝ) ^ 2 + E * |(p : ℝ)|) := by
    simpa only [c, E, N, D, mul_one] using h
  dsimp only [M, E]
  rw [mul_left_comm N]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

/-- Away from the centers in any set of integer indices, the depth-dependent modes are jointly
dominated by a summable majorant times an exponential in the depth. -/
theorem exists_offCenter_majorant {d : Data} {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ)
    (S R : ℝ) (k : ℕ) :
    ∃ c > 0, ∃ M : ℤ → ℝ, Summable M ∧ (∀ p, 0 ≤ M p) ∧
      ∀ (p : ℤ) {s : ℝ} {x : ℂ} {β : ℝ}, |s| ≤ S → x ≠ 0 → |Real.log ‖x‖| ≤ R →
        1 ≤ β → δ ≤ |s + (p : ℝ) / (d.n * m)| →
          (1 + |(p : ℝ)|) ^ k * ‖mode d m p s (verticalParameter d.τ β) x‖ ≤
            Real.exp (-c * (β - 1)) * M p := by
  obtain ⟨M, hsum, hM, hbound⟩ := exists_mode_majorant (d := d) hm S R k
  obtain ⟨C,c,hC,hc,hoff⟩ := mode_offCenter (d := d) hm hδ
  refine ⟨c,hc, fun p ↦ C * M p, hsum.mul_left C,
    fun p ↦ mul_nonneg hC.le (hM p), ?_⟩
  intro p s x β hs hx hR hβ hdist
  calc
    _ ≤ C * Real.exp (-c * (β - 1)) *
        ((1 + |(p : ℝ)|) ^ k * ‖mode d m p s (verticalParameter d.τ 1) x‖) := hoff p s x β k hβ hdist
    _ ≤ C * Real.exp (-c * (β - 1)) * M p :=
      mul_le_mul_of_nonneg_left (hbound p hs hx hR) (by positivity)
    _ = _ := by ring

end EllipticNeighborhoods
