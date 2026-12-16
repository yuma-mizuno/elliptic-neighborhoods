module

public import FormalNeighborhoods.Harmonic.Projection.Comparison
public import FormalNeighborhoods.Completion.Transport
public import FormalNeighborhoods.Polar.LiftProduct

/-! The projection identities on truncated numerators extend to actual lifts.
Multiplication in these coordinates is conjugate to the standard product. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Series
open scoped ComplexConjugate
variable {d : Data} {h : Walls d} {μ : ℝ} {m : ℕ}


theorem IsStandardLift.harmonic (s : HarmonicChart h μ)
    {B : ThetaVector d.n m ≃ₗ[ℂ] ThetaVector d.n m}
    (hB : ChangeOfBasis h (fun k ↦ completion k (conj d.τ)) (conj d.τ) m B)
    {F : Series} {x : ThetaVector d.n m} (hx : IsStandardLift h μ m F x) :
    IsHarmonicLift s m F (B x) := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
  let G : Series := trunc (m+1) F
  have he : JetEq (m+1) G F := fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have hG : IsPolarClass h μ m G := hx.1.trunc_polar
  have hv : IsStandardValue h m ss G x := by
    rw [(hx.2 ss hs).eq, ← standardValue_agree h ss he]
    exact standardValue_spec h m ss hG.1
  rw [← s.value_change hB hs hG hv]
  refine ⟨hx.1, s.numerator m G, PowerSeries.jet_eq_jet_iff.mpr ?_, rfl, fun _ ↦ rfl⟩
  rw [s.numerator_eq]
  exact he.pull_input _ _

/-- The change of basis at the conjugate period identifies the harmonic and standard notions of
lift. -/
theorem harmonic_lift_iff (s : HarmonicChart h μ)
    {B : ThetaVector d.n m ≃ₗ[ℂ] ThetaVector d.n m}
    (hB : ChangeOfBasis h (fun k ↦ completion k (conj d.τ)) (conj d.τ) m B)
    (F : Series) (x : ThetaVector d.n m) :
    IsHarmonicLift s m F x ↔ IsStandardLift h μ m F (B.symm x) := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := hx.1.standard
    have e := (s.value_eq hx.2).symm.trans (s.value_eq (hy.harmonic s hB).2)
    rw [e, B.symm_apply_apply]
    exact hy
  · intro hx
    simpa only [B.apply_symm_apply] using hx.harmonic s hB

variable {n r a b : ℕ} (F : WallFamily n r)

/-- The completed product evaluated at the conjugate period is exactly the product characterized by
harmonic lifts. -/
theorem harmonic_product_at_conjugate (p : Parameters r) (hp : p ∈ F.domain) (μ : ℝ)
    (α : Parameters r → ThetaProduct n a b)
    (hα : IsProjectedProduct (IsStandardLift (d := F.data p hp) (F.walls p) μ) (α p))
    (_hlift : LiftsThrough (d := F.data p hp) (F.walls p) μ (a+b))
    (s : HarmonicChart (d := F.data p hp) (F.walls p) μ) (β : ThetaProduct n a b) :
    IsProjectedProduct (IsHarmonicLift s) β ↔ β = F.transport α p (conj p.1) := by
  have hu : (conj p.1).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos (F.upper p hp)
  have he (m : ℕ) (U : Series) (x : ThetaVector n m) :
      IsHarmonicLift s m U x ↔ IsStandardLift (d := F.data p hp) (F.walls p) μ m U
        ((F.change m p (conj p.1)).symm x) :=
    harmonic_lift_iff s (F.change_spec m hp hu) U x
  constructor
  · intro hβ
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨U,hU,_⟩ := hβ.1 a (by omega) x
    obtain ⟨V,hV,_⟩ := hβ.1 b (by omega) y
    rw [F.transport_apply α hp hu]
    exact (LinearEquiv.symm_apply_eq _).mp (((he _ _ _).mp (hβ.2 U V x y hU hV)).unique_vector
      (hα.2 U V _ _ ((he _ _ _).mp hU) ((he _ _ _).mp hV)))
  · rintro rfl
    constructor
    · intro m hm x
      obtain ⟨U,hU,huniq⟩ := hα.1 m hm ((F.change m p (conj p.1)).symm x)
      exact ⟨U,(he m U x).mpr hU,fun V hV ↦ huniq V ((he m V x).mp hV)⟩
    · intro U V x y hU hV
      refine (he _ _ _).mpr ?_
      erw [F.transport_apply α hp hu x y, LinearEquiv.symm_apply_apply]
      exact hα.2 U V _ _ ((he _ _ _).mp hU) ((he _ _ _).mp hV)

end FormalNeighborhoods
