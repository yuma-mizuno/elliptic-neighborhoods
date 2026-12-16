module

public import FormalNeighborhoods.Naturality.Pole.Law

/-! Identify finite and infinite holomorphic pole equations with linear
deck equations on the smooth numerator. -/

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


variable {a M : ℕ} {F G : Series}

namespace HarmonicChart
variable (s : HarmonicChart h μ)

/-- The coefficientwise automorphy conditions in a harmonic chart are equivalent to periodicity
and finite-jet invariance under the standard wall action. -/
theorem poleLaws_iff_step (eF : Entire F) {ss : List ℚ} (hs : IsSlopeList d μ M ss) :
    PoleLaws d a (M+1) (s.numerator a F) ↔
      (∀ i < M+1, Function.Periodic (coeff i F) 1) ∧
        JetEq (M+1) (poleStandardStep h ss a F) F := by
  have e1 : Entire 1 := by
    intro i z
    rw [coeff_one]
    split <;> exact analyticAt_const
  have er := standardChart_regular h μ
  have hu : IsUnit (standardChart h μ).R := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply,
      (standardChart_leading h μ).2,Pi.isUnit_iff]
    exact fun z ↦ isUnit_iff_ne_zero.mpr (thetaFactor_ne_zero _ _ _)
  rw [poleLaws_iff]
  have ee (l : ℤ × ℤ) (U : Series) : deckPull d l U = linearPull (d.shift l) (d.factor l) U := rfl
  simp only [ee]
  rw [← numerator_transform (f := d.shift (1,0)) (r := d.factor (1,0)) s s (Entire.base.add e1) e1 s.first_coords.1 s.first_coords.2 a eF eF,
    ← numerator_transform (f := d.shift (0,1)) (r := d.factor (0,1)) s s er.1 er.2.1 s.second_coords.1 s.second_coords.2 a eF eF,
    one_pow,one_mul,mul_one]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i hi z ↦ ?_,eqBelow_mul_unit_cancel (hu.pow a)
      ((standardChart_pole hs h a eF).trans h₂.symm)⟩
    exact (first_pull F i z).symm.trans (congrFun (h₁ i hi).symm z)
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i hi ↦ funext fun z ↦ ?_,?_⟩
    · exact (h₁ i hi z).symm.trans (first_pull F i z).symm
    · exact ((JetEq.refl _).mul h₂.symm).trans (standardChart_pole hs h a eF)

theorem full_law (eF : Entire F) :
    IsPoleNumerator h μ a F ↔ ∀ M, PoleLaws d a (M+1) (s.numerator a F) := by
  constructor
  · intro hp M
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ M
    exact (s.poleLaws_iff_step eF hs).mpr ⟨fun i _ ↦ hp.2.1 i,
      jet_eq_jet_iff.mp (hp.2.2 _ ss hs)⟩
  · intro hp
    refine ⟨eF,fun i ↦ ?_,fun M ss hs ↦ jet_eq_jet_iff.mpr ((s.poleLaws_iff_step eF hs).mp (hp M)).2⟩
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ i
    exact ((s.poleLaws_iff_step eF hs).mp (hp i)).1 i (Nat.lt_succ_self _)

theorem polar_law (hp : IsPolarClass h μ a F) : PoleLaws d a (a+1) (s.numerator a F) := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ a
  exact (s.poleLaws_iff_step hp.1 hs).mpr ⟨fun i _ ↦ hp.2.1 i,jet_eq_jet_iff.mp (hp.2.2.2 ss hs)⟩

theorem polar_of_law (eF : Entire F) (hp : PoleLaws d a (a+1) (s.numerator a F)) :
    IsPolarClass h μ a (trunc (a+1) F : Series) := by
  let U : Series := trunc (a + 1) F
  have hLow : JetEq (a+1) U F := fun _ hj ↦ coeff_coe_trunc_of_lt hj
  have hHigh (j : ℕ) (hj : a < j) : coeff j U = 0 := by
    simp [U, Polynomial.coeff_coe, coeff_trunc, show ¬ j < a + 1 by omega]
  refine ⟨?_, ?_, fun j hj ↦ hHigh j hj, fun ss hs ↦ ?_⟩
  · intro j z
    by_cases hj : j < a+1
    · rw [hLow j hj]; exact eF j z
    · rw [hHigh j (by omega)]; exact analyticAt_const
  · intro j
    by_cases hj : j < a+1
    · obtain ⟨ss,hs⟩ := exists_isSlopeList d μ a
      rw [hLow j hj]
      exact ((s.poleLaws_iff_step eF hs).mp hp).1 _ hj
    · rw [hHigh j (by omega)]; exact fun _ ↦ rfl
  · apply jet_eq_jet_iff.mpr
    intro j hj
    rw [poleStandardStep_input_agree h ss a (a+1) hLow j hj,hLow j hj]
    exact ((s.poleLaws_iff_step eF hs).mp hp).2 j hj

end HarmonicChart
end FormalNeighborhoods
