module

public import EllipticNeighborhoods.Geometry.Comparison
public import EllipticNeighborhoods.Completion.Equation

/-!
The harmonic coordinate theorem combines geometric comparison with existence and rigidity.
Its formula recovers the potential from the wall coefficients at any cut.
-/

@[expose] public section

namespace EllipticNeighborhoods

/-- Chart coverage, unique normalized form and harmonic pair, and the formula for the potential. -/
def CoordinateExistenceUniqueness : Prop :=
  ∀ (d : Data) (g : BoundaryGerm d),
    (∀ z : ℂ, ∃ i : g.Chart, z ∈ i.U) ∧
    ∃ Ω : Volume g.S, Normalized g Ω ∧ (∀ Ω', Normalized g Ω' → Ω' = Ω) ∧
    ∃ p : Candidate g, IsHarmonic g Ω p ∧ (∀ r, IsHarmonic g Ω r → r = p) ∧
    ∃ h : Walls d, NormalWalls g Ω h ∧ HasFormula (readGlobal p.A) h

/-- Agreement of the germ, finite jet and cylinder descriptions and invariance under shrinking. -/
def NeighborhoodComparison : Prop :=
  (∀ (d : Data) (S : Surface d), GermComparison S ∧ CompletionLimit S) ∧
  (∀ (d : Data) (g : BoundaryGerm d) Ω, Normalized g Ω → CoverComparison g Ω) ∧
  ∀ (d : Data) (r g : BoundaryGerm d) (j : Shrinking r g), ShrinkInvariant r g j

/-- The geometric comparisons together with existence, uniqueness and the theta formula. -/
def HarmonicCoordinatesTheorem : Prop := NeighborhoodComparison ∧ CoordinateExistenceUniqueness

/-- Geometric existence, including the normalization of the log volume. -/
def HarmonicRealization : Prop :=
  ∀ (d : Data) (g : BoundaryGerm d),
    (∀ z : ℂ, ∃ i : g.Chart, z ∈ i.U) ∧
    ∃ Ω : Volume g.S, Normalized g Ω ∧ (∀ Ω', Normalized g Ω' → Ω' = Ω) ∧
    ∃ (h : Walls d) (p : Candidate g),
      NormalWalls g Ω h ∧ IsHarmonic g Ω p ∧ HasFormula (readGlobal p.A) h

/-- For a fixed normalized form, any two harmonic pairs coincide. -/
def HarmonicRigidity : Prop :=
  ∀ (d : Data) (g : BoundaryGerm d) (Ω : Volume g.S), Normalized g Ω →
    ∀ p r : Candidate g, IsHarmonic g Ω p → IsHarmonic g Ω r → p = r

theorem coordinateExistenceUniqueness_iff : CoordinateExistenceUniqueness ↔ HarmonicRealization ∧ HarmonicRigidity := by
  constructor
  · intro result
    constructor
    · intro d g
      obtain ⟨cover, Ω, norm, u, p, hp, _, h, hn, hf⟩ := result d g
      exact ⟨cover, Ω, norm, u, h, p, hn, hp, hf⟩
    · intro d g Ω hn p r hp hr
      obtain ⟨_, Ω', _, u, q, _, unique, _⟩ := result d g
      obtain rfl := u Ω hn
      exact (unique p hp).trans (unique r hr).symm
  · rintro ⟨realize, rigid⟩ d g
    obtain ⟨cover, Ω, norm, u, h, p, hn, hp, hf⟩ := realize d g
    exact ⟨cover, Ω, norm, u, p, hp, fun r hr ↦ rigid d g Ω norm r p hr hp, h, hn, hf⟩

theorem harmonicCoordinatesTheorem_iff : HarmonicCoordinatesTheorem ↔ NeighborhoodComparison ∧ HarmonicRealization ∧ HarmonicRigidity :=
  and_congr_right fun _ ↦ coordinateExistenceUniqueness_iff

theorem HarmonicCoordinatesTheorem.coordinates (result : HarmonicCoordinatesTheorem) {d : Data} (g : BoundaryGerm d)
    {Ω : Volume g.S} (hn : Normalized g Ω) : HarmonicCoordinates g Ω := by
  obtain ⟨_, Ω', _, u, p, hp, unique, _⟩ := result.2 d g
  obtain rfl := u Ω hn
  exact ⟨p, hp, unique⟩

/-- Recover the formula for any independently chosen harmonic pair, standard
presentation at any cut, and solution of the lower half-plane problem. -/
theorem HarmonicCoordinatesTheorem.formula (result : HarmonicCoordinatesTheorem) {d : Data} {g : BoundaryGerm d}
    {Ω : Volume g.S} (hn : Normalized g Ω) {p : Candidate g} (hp : IsHarmonic g Ω p)
    {h : Walls d} {μ : ℝ} (hw : Presents g Ω h μ) {H : ℂ → Walls d} (hH : IsCompletion h H) :
    readGlobal p.A = thetaPotential (H (starRingEnd ℂ d.τ)) := by
  obtain ⟨_, Ω', _, u, q, _, unique, h₀, normal, H₀, _, onlyH, formula⟩ := result.2 d g
  obtain rfl := u Ω hn
  have hh : h = h₀ := (normal μ).2 h hw
  subst h
  rw [unique p hp, onlyH H hH, formula]

end EllipticNeighborhoods
