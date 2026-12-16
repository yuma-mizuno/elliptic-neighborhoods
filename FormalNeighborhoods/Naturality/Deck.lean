module

public import FormalNeighborhoods.Naturality.Realizes

/-! Every lattice element acts by a holomorphic map of the model on the
cover. Recover the two prescribed deck generators and the full action. -/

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


namespace HarmonicChart
variable (s : HarmonicChart h μ)

theorem exists_deck_lift (l : ℤ × ℤ) :
    ∃ L, Realizes s s L (deckPull d l) := by
  obtain ⟨L,hL⟩ := Realizes.exists_map s s (Marking.translation d l)
    (Marking.translation_potential l s.c).symm
  rw [← show ⇑(Marking.translation d l).transport = deckPull d l from
    funext (Marking.translation_transport d l)]
  exact ⟨L,hL⟩

/-- The holomorphic lift to the harmonic model of a lattice element acting by deck pullback. -/
def deckLift (l : ℤ × ℤ) : formalPlane ⟶ formalPlane := (s.exists_deck_lift l).choose

/-- The lifted lattice element realizes the deck pullback in the harmonic coordinates. -/
theorem deckLift_spec (l : ℤ × ℤ) : Realizes s s (s.deckLift l) (deckPull d l) :=
  (s.exists_deck_lift l).choose_spec

theorem deckLift_leading (l : ℤ × ℤ) {Z V : Series}
    (hl : HasCoordinates (s.deckLift l) Z V) :
    coeff 0 Z = d.shift l ∧ coeff 1 V = d.factor l := by
  have he := s.deckLift_spec l
  rw [← show ⇑(Marking.translation d l).transport = deckPull d l from
    funext (Marking.translation_transport d l)] at he
  rw [← Marking.translation_point]
  exact he.leading hl

theorem deckLift_add (l k : ℤ × ℤ) : s.deckLift (l + k) = s.deckLift l ≫ s.deckLift k := by
  have h := (s.deckLift_spec l).comp (s.deckLift_spec k)
  rw [show (deckPull d l ∘ deckPull d k) = deckPull d (l+k) from funext (deckPull_comp d l k)] at h
  exact (s.deckLift_spec _).unique h

@[simp] theorem deckLift_zero : s.deckLift 0 = 𝟙 _ := by
  have h := s.deckLift_spec 0
  have e : deckPull d 0 = id := by
    funext F
    ext i z
    simp [deckPull,Data.shift,Data.factor,thetaFactor_def]
  rw [e] at h
  exact h.unique (Realizes.identity s)

theorem deckLift_first (P : Cylinder d Y) : s.deckLift (1,0) = P.a.hom := by
  apply (s.deckLift_spec _).unique
  refine Realizes.linear (f := d.shift (1,0)) (r := d.factor (1,0)) P.first ?_ ?_
  · change _ = deckPull d (1,0) s.Z
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ i
    simpa [show (fun _ : ℂ ↦ (1 : ℂ)) = 1 from rfl] using (jet_eq_jet_iff.mp (s.deckZ i ss hs 1 0) i (Nat.lt_succ_self _)).symm
  · change _ = deckPull d (1,0) s.T
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := exists_isSlopeList d μ i
    simpa using (jet_eq_jet_iff.mp (s.deckT i ss hs 1 0) i (Nat.lt_succ_self _)).symm

theorem deckLift_second (hw : IsWallAction h μ P.G) : s.deckLift (0,1) = P.b.hom := by
  apply (s.deckLift_spec _).unique
  refine Realizes.linear (f := d.shift (0,1)) (r := d.factor (0,1)) P.second ?_ ?_
  · change _ = deckPull d (0,1) s.Z
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := (hw i).1
    have e : JetEq (i+1) P.G.Z (standardStep h ss Series.base) :=
      jet_eq_jet_iff.mp ((hw i).2 ss hs).1
    refine ((e.pull_input s.Z s.T) i (by omega)).trans ?_
    simpa [show (fun _ : ℂ ↦ (0 : ℂ)) = 0 from rfl] using (jet_eq_jet_iff.mp (s.deckZ i ss hs 0 1) i (Nat.lt_succ_self _)).symm
  · change _ = deckPull d (0,1) s.T
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := (hw i).1
    have e : JetEq (i+2) (X * P.G.R) (standardStep h ss X) :=
      jet_eq_jet_iff.mp ((hw i).2 ss hs).2
    refine ((e.pull_input s.Z s.T) i (by omega)).trans ?_
    simpa using (jet_eq_jet_iff.mp (s.deckT i ss hs 0 1) i (Nat.lt_succ_self _)).symm

theorem deckLift_invariant (hw : IsWallAction h μ P.G) (l : ℤ × ℤ) : s.deckLift l ≫ P.p = P.p := by
  have aux (a : ℤ × ℤ) (ha : s.deckLift a ≫ P.p = P.p) (n : ℤ) :
      s.deckLift (n • a) ≫ P.p = P.p := by
    induction n using Int.induction_on with
    | zero => rw [zero_smul,s.deckLift_zero,Category.id_comp]
    | succ i ih => rw [add_smul,one_smul,s.deckLift_add,Category.assoc,ha,ih]
    | pred i ih =>
      have hn : s.deckLift (-a) ≫ P.p = P.p := by
        calc
          _ = s.deckLift (-a) ≫ s.deckLift a ≫ P.p := by rw [ha]
          _ = _ := by rw [← Category.assoc,← s.deckLift_add,neg_add_cancel,s.deckLift_zero,Category.id_comp]
      rw [sub_eq_add_neg,add_smul,neg_one_smul,s.deckLift_add,Category.assoc,hn,ih]
  have h₁ := aux (1,0) (by rw [s.deckLift_first P,P.invariant.1]) l.1
  have h₂ := aux (0,1) (by rw [s.deckLift_second hw,P.invariant.2]) l.2
  have e : l.1 • ((1,0) : ℤ × ℤ) + l.2 • ((0,1) : ℤ × ℤ) = l := by ext <;> simp
  exact (congrArg (fun k ↦ s.deckLift k ≫ P.p) e.symm).trans
    (by rw [s.deckLift_add,Category.assoc,h₂,h₁])

end HarmonicChart
end FormalNeighborhoods
