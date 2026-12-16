module

public import FormalNeighborhoods.Completion.Equation
public import FormalNeighborhoods.Analysis.LowerHalfPlane

/-! Triangularity and uniqueness for the holomorphic anomaly equation. -/

public section
noncomputable section

namespace FormalNeighborhoods

open Filter
open scoped Topology

variable {d : Data} {h h' : Walls d} {H G : ℂ → Walls d}

theorem anomaly_congr_below {m : ℕ} (u : ℂ) (k : Fin (d.n * m))
    (hξ : ∀ a < m, h a = h' a) : anomaly d u h m k = anomaly d u h' m k := by
  unfold anomaly
  split
  · dsimp only
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val = 0
    · have : IsEmpty (Fin (d.n * a.val)) := by rw [ha, Nat.mul_zero]; infer_instance
      simp
    rw [hξ _ a.isLt, hξ (m - a.val) (by omega)]
  · rfl

theorem IsCompletion.sub_eq (hH : IsCompletion h H) (hG : IsCompletion h' G)
    {m : ℕ} (low : ∀ a < m, h a = h' a) (k : Fin (d.n * m))
    (u : ℂ) (hu : u.im < 0) : H u m k - G u m k = h m k - h' m k := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    refine sub_eq_of_same_deriv (hH.initial m k) (hG.initial m k) ?_ u hu
    intro z hz
    refine ⟨_, hH.equation m k z hz, ?_⟩
    have eq (a : ℕ) (ha : a < m) : H z a = G z a := by
      funext j
      apply sub_eq_zero.mp
      rw [ih a ha (fun b hb ↦ low b (hb.trans ha)) j z hz, low a ha, sub_self]
    rw [anomaly_congr_below z k eq]
    exact hG.equation m k z hz

theorem IsCompletion.unique (hH : IsCompletion h H) (hG : IsCompletion h G) : H = G := by
  funext u
  rcases lt_or_ge u.im 0 with hu | hu
  · funext m k
    exact sub_eq_zero.mp ((hH.sub_eq hG (fun _ _ ↦ rfl) k u hu).trans (sub_self _))
  · rw [hH.outside u hu, hG.outside u hu]

theorem IsCompletion.one (hH : IsCompletion h H) (k : Fin (d.n * 1))
    (u : ℂ) (hu : u.im < 0) : H u 1 k = h 1 k := by
  have e := sub_eq_of_same_deriv (hH.initial 1 k)
    (tendsto_const_nhds (x := (0 : ℂ))) (fun z hz ↦
      ⟨0, by simpa only [anomaly_one] using hH.equation 1 k z hz, hasDerivAt_const _ _⟩) u hu
  simpa using e

theorem isCompletion_zero (d : Data) : IsCompletion (d := d) 0 0 := by
  refine ⟨fun _ _ ↦ rfl, fun m k u _ ↦ ?_, fun _ _ ↦ tendsto_const_nhds⟩
  simpa [anomaly] using hasDerivAt_const u (0 : ℂ)

end FormalNeighborhoods
