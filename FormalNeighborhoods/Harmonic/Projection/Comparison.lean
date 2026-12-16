module

public import FormalNeighborhoods.Harmonic.Projection.Mean
public import FormalNeighborhoods.Harmonic.Projection.Strict.Pole
public import FormalNeighborhoods.Completion.Change
public import FormalNeighborhoods.Polar.Graded

/-! The derivative of completion and the scalar correction from the normal Jacobian. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Series
open scoped ComplexConjugate
variable {d : Data} {h : Walls d} {b μ : ℝ} {m : ℕ}


private theorem s_rectangle (d : Data) (r s : ℝ) : d.s (r + s*d.τ) = s := by
  simp [Data.s,mul_div_cancel_right₀ _ d.hτ.ne']

theorem periodPoleImage_regular (h : Walls d) (hs : Irrational b)
    {F : entireSeries} (hf : PeriodicSeries F.val) (m : ℕ) (s : ℝ) :
    Entire (periodPoleImage h hs m F s) ∧ PeriodicSeries (periodPoleImage h hs m F s) :=
  ⟨entire_poleImage _ _ _,periodic_poleImage_transport d _ b s _
    (horizontal_periodic h (realDepth d)) (verticalPole_periodic hs _ h hf m) m⟩

variable {F : Series} {ss : List ℚ} {x : ThetaVector d.n m}

theorem projection_variation (hs : Irrational b) (hss : IsSlopeList d (-b*d.n) m ss)
    (hF : IsPolarClass h (-b*d.n) m F) (hx : IsStandardValue h m ss F x) (ξ η : Walls d)
    (hη : ∀ j k, HasDerivAt (fun t : ℂ ↦ completion (h+t • ξ) (conj d.τ) j k) (η j k) 0) :
    pair η ((transportChart h hs).value m F) = pair ξ x := by
  let f : entireSeries := ⟨F,hF.1⟩
  let A := (transportChart h hs).numerator m F
  let V := variationPath _ (varies_linePath h ξ (realDepth d))
  have hreg := periodPoleImage_regular h hs (F := f) hF.2.1 m
  have hpA := harmonic_residue_periodic hs hF (K := C (fun _ ↦ -kappa) * thetaPotential η)
    (fun l ↦ by rw [deck_mul, deckPull_C_const, deckPull_thetaPotential])
  rw [← HarmonicChart.pair_thetaPotential _ hF.1, hx.2]
  refine Eq.trans ?_ (transverseCT_variation_integral hs (realDepth d) ξ hF hss)
  symm
  apply transverseCT_torus d m b (F := fun s ↦ V.field s * periodPoleImage h hs m f s)
    (fun s ↦ (V.entire s).mul (hreg s).1)
    (fun s ↦ PeriodicSeries.mul (lineVariation_periodic h ξ _ s) (hreg s).2) _ hpA.1 hpA.2
  intro s r
  have e := period_variation_pairing_at h ξ η hs m f A (transport_numerator_eq hs h m f)
    hη (r+s*d.τ)
  rw [s_rectangle] at e
  exact e

theorem projection_scalar (hs : Irrational b)
    (hF : IsPolarClass h (-b*d.n) m F) (hx : IsStandardValue h m ss F x) :
    let y := (transportChart h hs).value m F
    x.1 = y.1 - pair (Walls.weight (completion h (conj d.τ))) y / (kappa * (d.τ - conj d.τ)) := by
  intro y
  let f : entireSeries := ⟨F,hF.1⟩
  let A := (transportChart h hs).numerator m F
  have hreg := periodPoleImage_regular h hs (F := f) hF.2.1 m
  have hpA := harmonic_residue_periodic hs hF
    (K := 1 + C (fun _ ↦ (d.τ - conj d.τ)⁻¹) * euler (thetaPotential (completion h (conj d.τ))))
    (by
      intro l
      have h₁ : deckPull d l 1 = 1 := by
        rw [show (1 : Series) = C (fun _ ↦ 1) from (map_one C).symm, deckPull_C_const]
      rw [deckPull_add, h₁, deck_mul, deckPull_C_const, euler_thetaPotential, deckPull_thetaPotential])
  unfold y
  rw [← HarmonicChart.normalJacobian_mean _ hF.1, hx.1]
  refine (transverseCT_scalar_integral hs (realDepth d) hF).symm.trans ?_
  apply transverseCT_torus d m b (F := periodPoleImage h hs m f)
    (fun s ↦ (hreg s).1) (fun s ↦ (hreg s).2) _ hpA.1 hpA.2
  intro s r
  have e := period_scalar_pairing_at h hs m f A (transport_numerator_eq hs h m f) (r+s*d.τ)
  rw [s_rectangle] at e
  rw [add_mul,one_mul,mul_assoc,map_add,coeff_C_mul,Pi.add_apply,Pi.mul_apply]
  exact e

theorem HarmonicChart.value_change (s : HarmonicChart h μ)
    {B : ThetaVector d.n m ≃ₗ[ℂ] ThetaVector d.n m}
    (hB : ChangeOfBasis h (fun k ↦ completion k (conj d.τ)) (conj d.τ) m B)
    (hss : IsSlopeList d μ m ss) (hF : IsPolarClass h μ m F)
    (hx : IsStandardValue h m ss F x) : s.value m F = B x := by
  obtain ⟨b,hb,ht⟩ := hss.irrational_cut
  rw [s.value_agree (transportChart h hb) hss ht F]
  have hF' : IsPolarClass h (-b*d.n) m F :=
    ⟨hF.1,hF.2.1,hF.2.2.1,fun tt hh ↦ by rw [hh.eq ht]; exact hF.2.2.2 ss hss⟩
  obtain ⟨J,hd,hB⟩ := hB
  let y := (transportChart h hb).value m F
  have he (ξ : Walls d) : pair (J ξ) y = pair ξ x :=
    projection_variation hb ht hF' hx ξ (J ξ) (hd ξ)
  have he' (ξ : Walls d) : pair ξ (B.symm y) = pair ξ x := by
    rw [← (hB (B.symm y)).2, B.apply_symm_apply, he]
  have eq : B.symm y = x := by
    apply Prod.ext
    · have h₀ := projection_scalar hb hF' hx
      change x.1 = y.1 - pair (Walls.weight _) y / _ at h₀
      rw [← completion_variation_weight h _ J hd, he] at h₀
      have hh := (hB (B.symm y)).1
      rw [B.apply_symm_apply, show (fun (m : ℕ) i ↦ (m : ℂ) * h m i) = Walls.weight h from rfl, he'] at hh
      exact (eq_sub_of_add_eq hh.symm).trans h₀.symm
    · funext i
      obtain ⟨⟨k,hk⟩,j⟩ := i
      have e := he' (atom k j)
      rw [pair_atom (Nat.le_of_lt_succ hk),pair_atom (Nat.le_of_lt_succ hk)] at e
      exact e
  exact (B.symm_apply_eq.mp eq)

/-- The change of basis at the conjugate period carries each standard polar projection to the
harmonic projection of the same polar class. -/
theorem harmonic_polarProjection_comparison (μ : ℝ) (S : ∀ h : Walls d, HarmonicChart h μ)
    (h : Walls d) (m : ℕ) :
    ∃ B, ChangeOfBasis h (fun k ↦ (S k).c) (conj d.τ) m B ∧
      ∀ ss, IsSlopeList d μ m ss → ∀ F, IsPolarClass h μ m F →
        ∀ x, IsStandardValue h m ss F x → IsHarmonicValue (S h) m F (B x) := by
  have hu : (conj d.τ).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ
  obtain ⟨B,hB,_⟩ := existsUnique_changeOfBasis h m hu
  refine ⟨B, ?_, ?_⟩
  · simp_rw [harmonicCoordinates_eq_completion]
    exact hB
  intro ss hss F hF x hx
  rw [← (S h).value_change hB hss hF hx]
  exact (S h).value_spec m F

end FormalNeighborhoods
