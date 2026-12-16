module

public import FormalNeighborhoods.Naturality.Pole.Criterion

/-! Transport of actual lifts and of their finite polar classes. -/

@[expose] public section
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


variable {F G Z V U : Series} {a M : ℕ}

/-- A pair of entire formal coordinates with the prescribed marked jet that intertwines the
harmonic charts by linear transport. -/
structure Linearizes (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (A : Marking d d') (Z V : Series) : Prop where
  ez : Entire Z
  ev : Entire V
  z₀ : coeff 0 Z = A.point
  v₀ : coeff 0 V = 0
  v₁ : coeff 1 V = A.r
  hz : pull s.Z s.T Z = A.transport t.Z
  hv : pull s.Z s.T V = A.transport t.T

theorem ExtendsIn.linearizes (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    {F : Y ≅ Y'} (e : ExtendsIn P.p Q.p A.α A.t A.r F Z V) :
    Linearizes s t A Z V := by
  obtain ⟨_,hz,hv⟩ := ExtendsIn.harmonic (A := A) hw hw' s t e
  obtain ⟨L,hl,hz',hv',_⟩ := e
  exact ⟨hl.regular.1,hl.regular.2.1,hz',hl.regular.2.2,hv',hz,hv⟩

theorem Linearizes.of_potential (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    (A : Marking d d') (e : thetaPotential s.c = A.potential (thetaPotential t.c)) :
    ∃ Z V, Linearizes s t A Z V := by
  obtain ⟨L,hL⟩ := Realizes.exists_map s t A e
  obtain ⟨Z,V,hl,_⟩ := id hL
  obtain ⟨hz,hv⟩ := hL.read hl
  obtain ⟨hz',hv'⟩ := hL.leading hl
  exact ⟨Z,V,hl.regular.1,hl.regular.2.1,hz',hl.regular.2.2,hv',hz,hv⟩

namespace Linearizes

variable (e : Linearizes s t A Z V)
include e

theorem unit : IsUnit (tail V) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,coeff_tail,
    e.v₁,Pi.isUnit_iff]
  exact fun z ↦ isUnit_iff_ne_zero.mpr (A.unit z)

theorem divide (a : ℕ) (eG : Entire G) :
    ∃ F, Entire F ∧ tail V ^ a * F = pull Z V G := by
  let R := tail V ^ a
  have hr : IsUnit R := e.unit.pow _
  let F : Series := (↑(hr.unit⁻¹) : Series) * pull Z V G
  have he : R * F = pull Z V G := by unfold F; rw [← mul_assoc,hr.mul_val_inv,one_mul]
  exact ⟨F,Entire.of_division (e.ev.normal_tail.power _) hr (he.symm ▸ e.ez.pull e.ev eG),he⟩

theorem compare (eF : Entire F) (eG : Entire G) (he : JetEq M (tail V ^ a * F) (pull Z V G)) :
    JetEq M (C A.r ^ a * s.numerator a F) (A.transport (t.numerator a G)) := by
  have hv : pull s.Z s.T (X * tail V) = A.transport t.T := by rw [x_mul_tail_of_zero e.v₀,e.hv]
  have hx : JetEq M (tail V ^ a * F) (pull Z (X * tail V) G) := by rw [x_mul_tail_of_zero e.v₀]; exact he
  exact (numerator_transform s t (f := A.point) (r := A.r) e.ez e.ev.normal_tail e.hz hv a eF eG).mp hx

theorem full (eF : Entire F) (hG : IsPoleNumerator h' ν a G)
    (he : tail V ^ a * F = pull Z V G) : IsPoleNumerator h μ a F := by
  apply (s.full_law eF).mpr
  intro M
  refine ((t.full_law hG.1).mp hG M).map (e.compare eF hG.1 ?_)
  rw [he]
  exact JetEq.refl _

theorem truncated (hG : IsPolarClass h' ν a G) :
    ∃ F, IsPolarClass h μ a F ∧ EqBelow (a+1) (tail V ^ a * F) (pull Z V G) := by
  obtain ⟨F,eF,he⟩ := e.divide a hG.1
  have hlaw : PoleLaws d a (a+1) (s.numerator a F) :=
    (t.polar_law hG).map (e.compare eF hG.1 (by rw [he]; exact JetEq.refl _))
  refine ⟨_,s.polar_of_law eF hlaw,jet_eq_jet_iff.mpr ?_⟩
  rw [← he]
  exact (JetEq.refl _).mul fun _ hj ↦ coeff_coe_trunc_of_lt hj

theorem lifts (R : ThetaPullback A) (hl : LiftsAll h' ν) : LiftsAll h μ := by
  intro a f
  obtain ⟨G,hG,hg⟩ := hl a ((R.T a).symm f)
  obtain ⟨F,eF,he⟩ := e.divide a hG.1
  refine ⟨F,e.full eF hG he,?_⟩
  funext z
  have h₀ : coeff 0 (tail V ^ a * F) z = A.r z ^ a * coeff 0 F z := by
    rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_tail,e.v₁,Pi.mul_apply,Pi.pow_apply]
  rw [he,coeff_zero_pull,e.z₀,hg] at h₀
  have hv := R.eval a ((R.T a).symm f) z
  rw [LinearEquiv.apply_symm_apply] at hv
  rw [hv,← show A.point z = A.α * z + A.t from rfl,h₀,← mul_assoc,← mul_pow,inv_mul_cancel₀ (A.unit z),one_pow,one_mul]

end Linearizes
end FormalNeighborhoods
