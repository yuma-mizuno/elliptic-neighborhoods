module

public import FormalNeighborhoods.Naturality.Pole.Jet

/-! Clear denominators before comparing a pullback on holomorphic
coordinates with the corresponding linear pullback in harmonic coordinates. -/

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


variable {F G Z V U : Series}

theorem numerator_transform (s : HarmonicChart h μ) (t : HarmonicChart h' ν)
    {f r : ℂ → ℂ} (eZ : Entire Z) (eV : Entire V)
    (hz : pull s.Z s.T Z = linearPull f r t.Z)
    (hv : pull s.Z s.T (X * V) = linearPull f r t.T)
    (a : ℕ) (eF : Entire F) (eG : Entire G) :
    JetEq m (V^a * F) (pull Z (X * V) G) ↔
      JetEq m (C r ^ a * s.numerator a F) (linearPull f r (t.numerator a G)) := by
  let W := linearPull f r (tail t.T)
  have he : tail s.T * pull s.Z s.T V = C r * W := by
    apply cancel_X_left
    change X * _ = X * (C r * linearPull f r (tail t.T))
    rw [← mul_assoc,x_mul_tail_of_zero s.normal_zero,← mul_assoc,← linearPull_X,
      ← map_mul,x_mul_tail_of_zero t.normal_zero,← hv,pull_mul_entire s.normal_zero Entire.X eV,
      pull_normal _ _ s.normal_zero]
  have h₁ : pull s.Z s.T (pull Z (X * V) G) = W ^ a * linearPull f r (t.numerator a G) := by
    rw [pull_comp_entire eZ (Entire.X.mul eV) eG (coeff_zero_X_mul _) s.normal_zero,hz,hv,
      ← linearPull_pull,← t.numerator_eq a G,map_mul,map_pow]
  have h₂ : pull s.Z s.T (V^a * F) = W ^ a * (C r ^ a * s.numerator a F) := by
    rw [pull_mul_entire s.normal_zero (eV.power a) eF,pull_power _ s.normal_zero eV,
      ← s.numerator_eq a F,← mul_assoc,← mul_pow,mul_comm _ (tail s.T),he,mul_pow]
    ring
  constructor
  · intro h
    have e := h.pull_input s.Z s.T
    rw [h₁,h₂] at e
    exact eqBelow_mul_unit_cancel ((t.tail_unit.map (linearPull f r)).pow _) e
  · intro h
    apply s.reflect_jet ((eV.power _).mul eF) (eZ.pull (Entire.X.mul eV) eG)
    rw [h₁,h₂]
    exact (JetEq.refl _).mul h

namespace HarmonicChart

variable (s : HarmonicChart h μ)

theorem first_coords :
    pull s.Z s.T (Series.base+1) = deckPull d (1,0) s.Z ∧
    pull s.Z s.T (X * (1 : Series)) = deckPull d (1,0) s.T := by
  constructor <;> apply PowerSeries.ext <;> intro i <;>
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ i
  · simpa [show (fun _ : ℂ ↦ (1 : ℂ)) = 1 from rfl] using
      (jet_eq_jet_iff.mp (s.deckZ i ss hs 1 0) i (Nat.lt_succ_self _)).symm
  · simpa using (jet_eq_jet_iff.mp (s.deckT i ss hs 1 0) i (Nat.lt_succ_self _)).symm

theorem second_coords :
    pull s.Z s.T (standardChart h μ).Z = deckPull d (0,1) s.Z ∧
    pull s.Z s.T (X * (standardChart h μ).R) = deckPull d (0,1) s.T := by
  have hw := standardChart_isWallAction h μ
  constructor <;> apply PowerSeries.ext <;> intro i <;>
    obtain ⟨ss,hs⟩ := (hw i).1
  · have e : JetEq (i+1) (standardChart h μ).Z (standardStep h ss Series.base) :=
      jet_eq_jet_iff.mp ((hw i).2 ss hs).1
    refine ((e.pull_input s.Z s.T) i (by omega)).trans ?_
    simpa [show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl] using
      (jet_eq_jet_iff.mp (s.deckZ i ss hs 0 1) i (Nat.lt_succ_self _)).symm
  · have e : JetEq (i+2) (X * (standardChart h μ).R) (standardStep h ss X) :=
      jet_eq_jet_iff.mp ((hw i).2 ss hs).2
    refine ((e.pull_input s.Z s.T) i (by omega)).trans ?_
    simpa using (jet_eq_jet_iff.mp (s.deckT i ss hs 0 1) i (Nat.lt_succ_self _)).symm

end HarmonicChart
end FormalNeighborhoods
