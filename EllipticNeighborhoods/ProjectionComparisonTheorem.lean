module

public import EllipticNeighborhoods.Projection.Assembly
public import EllipticNeighborhoods.Projection.HarmonicMean
public import EllipticNeighborhoods.Projection.PeriodPairing
public import EllipticNeighborhoods.Projection.StrictPole
public import EllipticNeighborhoods.Projection.TransportComparison

/-! The projection comparison theorem. Compute the variations and the scalar term of the standard
projection on the same translated fundamental rectangle. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries
open scoped ComplexConjugate

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
  {h : Walls d} {b : ℝ} {m : ℕ}


private theorem s_rectangle (d : Data) (r s : ℝ) : d.s (r + s*d.τ) = s := by
  simp [Data.s,mul_div_cancel_right₀ _ d.hτ.ne']

theorem periodPoleImage_regular (h : Walls d) (hs : Irrational b)
    {F : entireSeries} (hf : PeriodicSeries F.val) (m : ℕ) (s : ℝ) :
    Entire (periodPoleImage h hs m F s) ∧ PeriodicSeries (periodPoleImage h hs m F s) :=
  ⟨entire_poleImage _ _ _,periodic_poleImage_transport d _ b s _
    (horizontal_periodic h (realDepth d)) (verticalPole_periodic hs _ h hf m) m⟩

variable (hΩ : Normalized g Ω) (hp : IsHarmonic g Ω p)
  (hh : NormalWalls g Ω h) (ha : HasFormula (readGlobal p.A) h)

/-- The derivative of the completion is adjoint to the change of projection
on the positive modes. -/
theorem projection_variation (hs : Irrational b)
    (hμ₀ : -b * d.n < 0) (hμ₁ : -(1 : ℝ)/(m+1) < -b * d.n)
    (a : Am g.S m) (ξ η : Walls d)
    (hη : ∀ j k, HasDerivAt (fun t : ℂ ↦ completion (h+t • ξ) (conj d.τ) j k) (η j k) 0) :
    pair η (harmonicProjection hp ha m a) = pair ξ (standardProjection hΩ hh m a) := by
  let F : entireSeries := ⟨onLog (standardSeries hΩ hh m (-b*d.n) a),
    entire_onLog (standardSeries_spec hΩ hh (-b*d.n) a).1⟩
  let A := harmonicSeries hp ha m a
  let V := variationPath _ (varies_linePath h ξ (realDepth d))
  have hF : PeriodicSeries F.val := PeriodicSeries.onLog _
  have hreg := periodPoleImage_regular h hs hF m
  have he := strictTransport_canonicalExpansion hΩ hp hh ha hs a
  have hA := harmonicSeries_spec hp ha a
  have hpA := hA.thetaPotential_periodic hp η
  rw [← (harmonicProjection_spec hp ha a).pair_thetaPotential hA η]
  refine Eq.trans ?_ (transverseCT_variation_integral hΩ hh hs (realDepth d) ξ a hμ₀ hμ₁)
  symm
  apply transverseCT_torus d m b (F := fun s ↦ V.field s * periodPoleImage h hs m F s)
    (fun s ↦ (V.entire s).mul (hreg s).1)
    (fun s ↦ PeriodicSeries.mul d (lineVariation_periodic h ξ _ s) (hreg s).2) _ hpA.1 hpA.2
  intro s r
  have e := period_variation_pairing_at h ξ η hs m F A he hη (r+s*d.τ)
  rw [s_rectangle] at e
  exact e

/-- The constant mode acquires the logarithmic Jacobian of the strict coordinate. -/
theorem projection_scalar (hs : Irrational b) (a : Am g.S m) :
    (standardProjection hΩ hh m a).1 = (harmonicProjection hp ha m a).1 -
      pair (Walls.weight (completion h (conj d.τ))) (harmonicProjection hp ha m a) /
        (kappa * (d.τ - conj d.τ)) := by
  let F : entireSeries := ⟨onLog (standardSeries hΩ hh m (-b*d.n) a),
    entire_onLog (standardSeries_spec hΩ hh (-b*d.n) a).1⟩
  let A := harmonicSeries hp ha m a
  have hF : PeriodicSeries F.val := PeriodicSeries.onLog _
  have hreg := periodPoleImage_regular h hs hF m
  have he := strictTransport_canonicalExpansion hΩ hp hh ha hs a
  have hA := harmonicSeries_spec hp ha a
  have hpA := hA.normalJacobian_periodic hp (completion h (conj d.τ)) (d.τ-conj d.τ)⁻¹
  rw [← (harmonicProjection_spec hp ha a).normalJacobian_mean hA _ _]
  refine (transverseCT_scalar_integral hΩ hh hs (realDepth d) a).symm.trans ?_
  apply transverseCT_torus d m b (F := periodPoleImage h hs m F)
    (fun s ↦ (hreg s).1) (fun s ↦ (hreg s).2) _ hpA.1 hpA.2
  intro s r
  have e := period_scalar_pairing_at h hs m F A he (r+s*d.τ)
  rw [s_rectangle] at e
  rw [add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,Pi.add_apply,Pi.mul_apply]
  exact e

/-- Comparison in every pole filtration, including degree zero. -/
theorem projection_comparison {B : Sections d ≃ₗ[ℂ] Sections d}
    (hB : ChangeOfBasis h completion (conj d.τ) B) (m : ℕ) (a : Am g.S m) :
    harmonicProjection hp ha m a = B (standardProjection hΩ hh m a) := by
  have hu : (conj d.τ).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ
  obtain ⟨J,hd,-⟩ := completion_variation h (conj d.τ) hu
  have hn : 0 < (d.n : ℝ) := by exact_mod_cast d.hn
  obtain ⟨b,hs,hb,hb'⟩ := exists_irrational_btwn
    (show (0 : ℝ) < (1 / (m+1)) / d.n by positivity)
  have hμ₀ : -b * d.n < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hn
  have hμ₁ : -(1 : ℝ)/(m+1) < -b * d.n := by
    rw [neg_div,neg_mul]
    exact neg_lt_neg ((lt_div_iff₀ hn).mp hb')
  exact hB.compare_of_variation_and_mean hu _ _ J hd
    (fun ξ ↦ projection_variation hΩ hp hh ha hs hμ₀ hμ₁ a ξ (J ξ) (hd ξ))
    (projection_scalar hΩ hp hh ha hs a)

/-- The two projections, their comparison, injectivity, and the conditional
description of the image in each height. -/
theorem harmonicProjection_full : ProjectionComparisonTheorem :=
  projectionComparison_of_identity fun hΩ hp hh ha hB ↦ projection_comparison hΩ hp hh ha hB

end EllipticNeighborhoods
