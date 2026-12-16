module

public import FormalNeighborhoods.Formal.Wall.Defs
public import FormalNeighborhoods.Theta.Coordinates

/-!
# Pole jets, lifts and the standard projection
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Series

variable {d : Data}

/-- A section of I⁻ᵃ/Iᵇ⁺¹ has a unique polynomial numerator through degree a+b. -/
def IsPoleJet (h : Walls d) (μ : ℝ) (a b : ℕ) (F : Series) : Prop :=
  Entire F ∧ PeriodicSeries F ∧ (∀ k > a+b, coeff k F = 0) ∧
    ∀ ss, IsSlopeList d μ (a+b) ss →
      EqBelow (a+b+1) (poleStandardStep h ss a F) F

/-- A pole jet through the constant term after restoring the pole. -/
abbrev IsPolarClass (h : Walls d) (μ : ℝ) (a : ℕ) := IsPoleJet h μ a 0

/-- Apply the difference operator before multiplying, then extract the constant term. -/
def polarPair (h : Walls d) (a b : ℕ) (ss : List ℚ) (F H : Series) : ℂ :=
  transverseCT (a + b) ((poleStandardStep h ss a F - F) * H)

/-- The numerator describes a formal section at every order, with pole bound m. -/
def IsPoleNumerator {d : Data} (h : Walls d) (μ : ℝ) (m : ℕ) (F : Series) : Prop :=
  Entire F ∧ PeriodicSeries F ∧
    ∀ M ss, IsSlopeList d μ M ss → EqBelow (M + 1) (poleStandardStep h ss m F) F

/-- Every leading theta section of height m admits a full pole numerator. -/
def LiftsAt (h : Walls d) (μ : ℝ) (m : ℕ) : Prop :=
  ∀ f : ThetaPiece d m, ∃ U, IsPoleNumerator h μ m U ∧ coeff 0 U = f.val

/-- The lifting property holds at all positive heights through M. -/
def LiftsThrough (h : Walls d) (μ : ℝ) (M : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ M → LiftsAt h μ j

/-- The lifting property holds at every height. -/
def LiftsAll (h : Walls d) (μ : ℝ) : Prop := ∀ m, LiftsAt h μ m

/-- The constant term gives the scalar. Pairing against every wall variation
recovers the remaining coordinates. -/
def IsStandardValue (h : Walls d) (m : ℕ) (ss : List ℚ) (U : Series)
    (x : ThetaVector d.n m) : Prop :=
  x.1 = transverseCT m U ∧
    ∀ ξ : Walls d, pair ξ x = transverseCT m (wallVariation h ξ ss * U)

/-- A full pole numerator whose standard projection is the prescribed theta vector for every
admissible list. -/
def IsStandardLift (h : Walls d) (μ : ℝ) (m : ℕ) (U : Series) (x : ThetaVector d.n m) : Prop :=
  IsPoleNumerator h μ m U ∧ ∀ ss, IsSlopeList d μ m ss → IsStandardValue h m ss U x

/-- Both products use multiplication of full lifts. Only the coordinate map varies. -/
def IsProjectedProduct {n a b : ℕ} (lift : ∀ m, Series → ThetaVector n m → Prop)
    (α : ThetaProduct n a b) : Prop :=
  (∀ m ≤ a+b, ∀ x, ∃! U, lift m U x) ∧
    ∀ U V x y, lift a U x → lift b V y → lift (a+b) (U*V) (α x y)

end FormalNeighborhoods
