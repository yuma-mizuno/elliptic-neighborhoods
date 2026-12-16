module

public import FormalNeighborhoods.Naturality.Projection
public import FormalNeighborhoods.Naturality.Criterion
public import FormalNeighborhoods.Polar.Standard

/-! Geometric naturality of the harmonic projection and of multiplication. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


/-- An extension of the marking transports a polar class and its harmonic projection by the
induced map on theta coordinates. -/
theorem harmonic_naturality {d d' : Data} {Y Y' : ℕ ⥤ TauCeti.ComplexAnalyticSpace.{0}}
    (P : Cylinder d Y) (Q : Cylinder d' Y') {h : Walls d} {h' : Walls d'} {μ ν : ℝ}
    (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (s' : HarmonicChart h' ν) {A : Marking d d'} (R : ThetaPullback A) {F : Y ≅ Y'} {Z V : Series}
    (e : ExtendsIn P.p Q.p A.α A.t A.r F Z V) (m : ℕ) {U' : Series}
    (hp : IsPolarClass h' ν m U') :
    ∃ U, IsPolarClass h μ m U ∧
      EqBelow (m+1) (Series.tail V ^ m * U) (Series.pull Z V U') ∧
      ∀ x, IsHarmonicValue s m U (R.B m x) ↔ IsHarmonicValue s' m U' x := by
  have he := ExtendsIn.linearizes (A := A) hw hw' s s' e
  obtain ⟨U,hU,eq⟩ := he.truncated hp
  have ec := R.value_compare s s' hp.1 (s'.polar_law hp)
    (he.compare hU.1 hp.1 (jet_eq_jet_iff.mp eq))
  refine ⟨U,hU,eq,fun x ↦ ⟨fun hx ↦ ?_,fun hx ↦ ?_⟩⟩
  · have ex := (R.B m).injective (ec.symm.trans (s.value_eq hx))
    rw [← ex]
    exact s'.value_spec _ _
  · rw [← s'.value_eq hx,← ec]
    exact s.value_spec _ _

theorem exists_harmonic_product (s : HarmonicChart h μ) (a b : ℕ)
    (hl : LiftsThrough h μ (a+b)) :
    ∃ β : ThetaProduct d.n a b, IsProjectedProduct (IsHarmonicLift s) β := by
  obtain ⟨α,hα⟩ := (existsUnique_standardProduct h μ a b hl).exists
  have hu : (conj d.τ).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ
  choose B hB using fun j ↦ (existsUnique_changeOfBasis h j hu).exists
  let β := ((B a).arrowCongr ((B b).arrowCongr (B (a+b)))) α
  refine ⟨β,?_,?_⟩
  · intro j hj x
    obtain ⟨U,hU,huniq⟩ := hα.1 j hj ((B j).symm x)
    exact ⟨U,(harmonic_lift_iff s (hB j) _ _).mpr hU,
      fun V hV ↦ huniq V ((harmonic_lift_iff s (hB j) _ _).mp hV)⟩
  · intro U V x y hU hV
    apply (harmonic_lift_iff s (hB _) _ _).mpr
    change IsStandardLift h μ (a+b) (U*V)
      ((B (a+b)).symm (B (a+b) (α ((B a).symm x) ((B b).symm y))))
    rw [LinearEquiv.symm_apply_apply]
    exact hα.2 U V _ _ ((harmonic_lift_iff s (hB a) _ _).mp hU)
      ((harmonic_lift_iff s (hB b) _ _).mp hV)

theorem Linearizes.pull_lift {Z V U U' : Series} {a : ℕ} {x : ThetaVector d'.n a}
    (e : Linearizes s t A Z V) (R : ThetaPullback A)
    (hU : Entire U) (hU' : IsHarmonicLift t a U' x)
    (he : tail V ^ a * U = pull Z V U') : IsHarmonicLift s a U (R.B a x) := by
  have ec := R.value_compare s t hU'.1.1 ((t.full_law hU'.1.1).mp hU'.1 a)
    (e.compare hU hU'.1.1 (by rw [he]; exact JetEq.refl _))
  refine ⟨e.full hU hU'.1 he,?_⟩
  rw [← t.value_eq hU'.2,← ec]
  exact s.value_spec _ _

/-- For liftable walls, a marked isomorphism carries the harmonic product to the harmonic product
through its pullback on theta coordinates. -/
theorem harmonic_product_naturality {d d' : Data} {Y Y' : ℕ ⥤ TauCeti.ComplexAnalyticSpace.{0}}
    (P : Cylinder d Y) (Q : Cylinder d' Y') {h : Walls d} {h' : Walls d'} {μ ν : ℝ}
    (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (s' : HarmonicChart h' ν) {A : Marking d d'} (R : ThetaPullback A) {F : Y ≅ Y'}
    (e : ExtendsMarking P.p Q.p A.α A.t A.r F) (a b : ℕ)
    (hl : LiftsThrough h μ (a+b)) (hl' : LiftsThrough h' ν (a+b)) :
    ∃ (β : ThetaProduct d.n a b) (β' : ThetaProduct d'.n a b),
      IsProjectedProduct (IsHarmonicLift s) β ∧ IsProjectedProduct (IsHarmonicLift s') β' ∧
      ∀ x y, R.B (a+b) (β' x y) = β (R.B a x) (R.B b y) := by
  obtain ⟨Z,V,e⟩ := e
  have he := ExtendsIn.linearizes (A := A) hw hw' s s' e
  obtain ⟨β,hβ⟩ := exists_harmonic_product s a b hl
  obtain ⟨β',hβ'⟩ := exists_harmonic_product s' a b hl'
  refine ⟨β,β',hβ,hβ',fun x y ↦ ?_⟩
  obtain ⟨U',hU',_⟩ := hβ'.1 a (by omega) x
  obtain ⟨W',hW',_⟩ := hβ'.1 b (by omega) y
  obtain ⟨U,hU,eu⟩ := he.divide a hU'.1.1
  obtain ⟨W,hW,ew⟩ := he.divide b hW'.1.1
  have hx := he.pull_lift R hU hU' eu
  have hy := he.pull_lift R hW hW' ew
  have ep : tail V ^ (a+b) * (U*W) = pull Z V (U'*W') := by
    rw [pull_mul_entire he.v₀ hU'.1.1 hW'.1.1,← eu,← ew,pow_add]
    ring
  have hxy := he.pull_lift R (hU.mul hW) (hβ'.2 U' W' x y hU' hW') ep
  exact (s.value_eq hxy.2).symm.trans (s.value_eq (hβ.2 U W _ _ hx hy).2)

end FormalNeighborhoods
