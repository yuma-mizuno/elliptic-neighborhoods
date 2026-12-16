module

public import FormalNeighborhoods.Naturality.Deck

/-! Equivariant descent for an arbitrary change of lattice basis. -/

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


theorem Realizes.equivariant (hl : Realizes s t L A.transport) (l : ℤ × ℤ) :
    s.deckLift l ≫ L = L ≫ t.deckLift (A.L l) := by
  have he := (s.deckLift_spec l).comp hl
  rw [show (deckPull d l ∘ A.transport : Series → Series) =
    A.transport ∘ deckPull d' (A.L l) from funext (A.deck_transport l)] at he
  exact he.unique (hl.comp (t.deckLift_spec _))

/-- A map realizing a marked transport in harmonic charts descends to a morphism of their
neighbourhoods. -/
theorem Realizes.descends (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (hl : Realizes s t L A.transport) : ∃ f : Y ⟶ Y', P.p ≫ f = L ≫ Q.p := by
  have he (l : ℤ × ℤ) : s.deckLift l ≫ L ≫ Q.p = L ≫ Q.p := by
    rw [← Category.assoc,hl.equivariant,Category.assoc,t.deckLift_invariant hw']
  exact (P.descent Y' (L ≫ Q.p) (by rw [← s.deckLift_first P,he])
    (by rw [← s.deckLift_second hw,he])).exists

theorem exists_extension (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (e : thetaPotential s.c = A.potential (thetaPotential t.c)) :
    ∃ f : Y ≅ Y', ExtendsMarking P.p Q.p A.α A.t A.r f := by
  obtain ⟨L,hL⟩ := Realizes.exists_map s t A e
  obtain ⟨K,hK⟩ := Realizes.exists_map t s A.reverse (by rw [e,A.reverse_potential])
  obtain ⟨f,hf⟩ := hL.descends hw hw'
  obtain ⟨g,hg⟩ := hK.descends hw' hw
  have el := hL.comp hK
  have ek := hK.comp hL
  rw [show (A.transport ∘ A.reverse.transport : Series → Series) = id from funext A.transport_reverse] at el
  rw [show (A.reverse.transport ∘ A.transport : Series → Series) = id from funext A.reverse_transport] at ek
  let B : formalPlane ≅ formalPlane :=
    ⟨L,K,el.unique (Realizes.identity s),ek.unique (Realizes.identity t)⟩
  have hfg : f ≫ g = 𝟙 _ := P.cancel (by
    rw [← Category.assoc,hf,Category.assoc,hg,← Category.assoc,el.unique (Realizes.identity s)]
    simp)
  have hgf : g ≫ f = 𝟙 _ := Q.cancel (by
    rw [← Category.assoc,hg,Category.assoc,hf,← Category.assoc,ek.unique (Realizes.identity t)]
    simp)
  obtain ⟨Z,V,eL,_⟩ := id hL
  exact ⟨⟨f,g,hfg,hgf⟩,Z,V,B,eL,(hL.leading eL).1,(hL.leading eL).2,hf⟩

theorem lifted_equations (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    {Z V : Series} (eL : HasCoordinates L Z V) (hz : coeff 0 Z = A.point)
    {F : Y ⟶ Y'} (ep : P.p ≫ F = L ≫ Q.p)
    (l : ℤ × ℤ) {W T : Series} (eK : HasCoordinates (t.deckLift (A.L l)) W T) :
    deckPull d l (pull s.Z s.T Z) = pull (pull s.Z s.T Z) (pull s.Z s.T V) W ∧
    deckPull d l (pull s.Z s.T V) = pull (pull s.Z s.T Z) (pull s.Z s.T V) T := by
  obtain ⟨U,B,eU,eq⟩ := s.deckLift_spec l
  obtain ⟨ez,ev,hv⟩ := eL.regular
  have he := P.intertwine Q ep eL eU eK (s.deckLift_invariant hw l)
    (t.deckLift_invariant hw' _) (by
      intro z
      rw [hz,(s.deckLift_leading l eU).1,(t.deckLift_leading _ eK).1]
      exact A.base l z)
  rw [← eq _ ez,← eq _ ev,he.1,he.2,pull_comp_entire ez ev eK.regular.1 hv s.normal_zero,
    pull_comp_entire ez ev eK.regular.2.1 hv s.normal_zero]
  exact ⟨rfl,rfl⟩

theorem transported_equations (A : Marking d d') (l : ℤ × ℤ) {W T : Series}
    (eK : HasCoordinates (t.deckLift (A.L l)) W T) :
    deckPull d l (A.transport t.Z) = pull (A.transport t.Z) (A.transport t.T) W ∧
    deckPull d l (A.transport t.T) = pull (A.transport t.Z) (A.transport t.T) T := by
  have he := (t.deckLift_spec _).read eK
  rw [A.deck_transport,A.deck_transport,← he.1,← he.2,Marking.transport,linearPull_pull,
    linearPull_pull]
  exact ⟨rfl,rfl⟩

end FormalNeighborhoods
