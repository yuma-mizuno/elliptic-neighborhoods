module

public import TauCeti.Analysis.Complex.Cousin
public import TauCeti.Analysis.Complex.Laurent.Expansion

/-! Two analytic inputs for formal coordinates on the punctured plane. -/
public section

namespace EllipticNeighborhoods

open TauCeti

/-- A single array of Laurent coefficients works for every positive radius. -/
theorem summable_laurent_all_radii {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) :
    ∀ r : ℝ, 0 < r → Summable (fun j : ℤ ↦ ‖circleLaurentCoeff f 0 1 j‖ * r ^ j) := by
  intro r hr
  exact (hf.hasLaurentSeriesOnAnnulus_compl_singleton zero_lt_one).summable_norm_mul_zpow
    hr ENNReal.ofReal_lt_top

/-- Correct provisional lifts when the difference of the i-th and j-th lifts
has leading coefficient c i j. W may encode a pair of additive errors. -/
theorem split_lift_error {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) {c : ι → ι → ℂ → W}
    (hc : ∀ i j, DifferentiableOn ℂ (c i j) (U i ∩ U j))
    (hcycle : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, c i j z + c j k z + c k i z = 0) :
    ∃ b : ι → ℂ → W, (∀ i, DifferentiableOn ℂ (b i) (U i)) ∧
      ∀ i j, ∀ z ∈ U i ∩ U j, c i j z - b i z + b j z = 0 := by
  obtain ⟨b, hb, he⟩ := exists_differentiableOn_sub_eq_of_cocycle hU hc hcycle
  refine ⟨b, hb, fun i j z hz ↦ ?_⟩
  rw [← he i j z hz, sub_right_comm, sub_self, zero_sub, neg_add_cancel]

end EllipticNeighborhoods
