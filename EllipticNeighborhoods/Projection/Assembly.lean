module

public import EllipticNeighborhoods.HarmonicCoordinatesTheorem
public import EllipticNeighborhoods.Projection.Change
public import EllipticNeighborhoods.Projection.Result

/-! Assembly of the projection comparison theorem from the comparison of the two projections. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open scoped ComplexConjugate

theorem projectionComparison_of_identity
    (hcomp : ∀ {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
      {h : Walls d} {B : Sections d ≃ₗ[ℂ] Sections d},
      ∀ (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p) (hh : NormalWalls g Ω h)
        (ha : HasFormula (readGlobal p.A) h),
        ChangeOfBasis h completion (conj d.τ) B →
        ∀ m a, harmonicProjection hp ha m a = B (standardProjection hΩ hh m a)) :
    ProjectionComparisonTheorem := by
  refine ⟨harmonicCoordinates_full, fun d ↦ ⟨completion, ?_, ?_, ?_⟩⟩
  · intro h
    exact ⟨completion_spec h, fun F hF ↦ hF.unique (completion_spec h)⟩
  · exact existsUnique_changeOfBasis
  · intro g
    obtain ⟨_, Ω, hΩ, _, p, hp, _, h, hh, ha⟩ := harmonicCoordinates_full.2 d g
    have hu : (conj d.τ).im < 0 := by simpa only [Complex.conj_im, neg_neg] using neg_neg_of_pos d.hτ
    obtain ⟨B,hB,-⟩ := existsUnique_changeOfBasis h (conj d.τ) hu
    exact ⟨Ω, p, h, B, hΩ, hp, hh, (hasFormula_iff (readGlobal p.A) h).mp ha, hB,
      projectionResult_of_comparison hp ha hΩ hh B (hcomp hΩ hp hh ha hB)⟩

end EllipticNeighborhoods
