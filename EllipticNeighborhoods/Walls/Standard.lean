module

public import EllipticNeighborhoods.Geometry.Harmonic

/-!
Standard coordinates express the deck action as a product of wall flows in slope order.
The wall coefficients provide initial data for the completion equation.
-/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series

/-! ## Standard coordinates and ordered products of wall transformations -/

/-- A pair of formal series representing the coordinate change (z, t) ↦ (Z, tR). -/
structure ChartMap where
  Z : Series
  R : Series

/-- Pullback by the formal substitution `(z, t) ↦ (Z, tR)`. -/
def ChartMap.act (p : ChartMap) : Series → Series := Series.pull p.Z (X * p.R)

/-- Pull back a local holomorphic section G along the analytic transition F. -/
def alongTransition (F : Plane → Plane) (G : Series) : Series :=
  pull (jet (fun w ↦ (F w).1)) (jet (fun w ↦ (F w).2)) G

/-- Wall coefficients indexed in degree m by residues modulo nm. Degree zero has no indices. -/
abbrev Walls (d : Data) := (m : ℕ) → Fin (d.n * m) → ℂ

/-- The coefficient at `p` modulo `nm` in degree `m`, taken to be zero in degree zero. -/
def Walls.entry (h : Walls d) (m : ℕ) (p : ℤ) : ℂ :=
  if e : (p % (↑(d.n * m) : ℤ)).toNat < d.n * m then
    h m ⟨_, e⟩
  else 0

/-- The complex derivative in the base variable, taken coefficientwise. -/
def dz (F : Series) : Series := PowerSeries.mk fun m ↦ deriv (coeff m F)

/-- The Poisson bracket in log coordinates, with x ∂ₓ = (2πi)⁻¹ ∂ζ for x = exp(2πiζ). -/
def bracket (H F : Series) : Series :=
  C (fun _ ↦ kappa⁻¹) * (euler H * dz F - dz H * euler F)

/-- The Hamiltonian collecting the modes of positive degree `m` with slope `p/m = s`. -/
def wall (h : Walls d) (s : ℚ) : Series :=
  PowerSeries.mk fun m z ↦
    let p : ℤ := ⌊s * m⌋
    if 0 < m ∧ (p : ℚ) = s * m then
      h.entry m p * Complex.exp (-kappa *
        (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
    else 0

/-- The exponential of the wall derivation, a finite sum in each degree. -/
def wallFlow (h : Walls d) (s : ℚ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ ∑ k ∈ Finset.range (m+1),
    coeff m ((bracket (wall h s))^[k] F) z / k.factorial

/-- The increasing list of slopes in `(μ, μ + n]` with denominator at most `M`. -/
def IsSlopeList (d : Data) (μ : ℝ) (M : ℕ) (ss : List ℚ) : Prop :=
  ss.Pairwise (· < ·) ∧ ∀ s : ℚ, s ∈ ss ↔
    μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

/-- The linear deck pullback followed by the wall flows, with the least slope outermost. -/
def standardStep (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) (PowerSeries.mk fun m z ↦
    d.factor (0, 1) z ^ m * coeff m F (z + d.τ))

/-- The charts preserve Ω and the marking. The latter requires R₀ cᵢ = 1 along E. -/
def Adapted (g : BoundaryGerm d) (Ω : Volume g.S) (B : g.Chart → ChartMap) : Prop :=
  ∀ i, let p := B i
       let U := i.U
       hol U p.Z ∧ hol U p.R ∧
         (∀ z (hz : z ∈ i.U), coeff 0 p.Z z = z ∧
           coeff 0 p.R z * TauCeti.holomorphicGerms.eval z hz (g.c i) = 1) ∧
         sameOn U ((p.R + euler p.R) * dz p.Z - dz p.R * euler p.Z)
           (p.R * jet (rep (Ω i).val))

/-- The coefficients agree at the given point through degree `M`, inclusive. -/
def agreesThrough (M : ℕ) (z : ℂ) (F G : Series) : Prop :=
  ∀ m ≤ M, coeff m F z = coeff m G z

/-- At every order the same charts must realize translation by τ as the ordered wall product
with the linear deck pullback. Interchanging charts accounts for the reverse translations. -/
def LocalStandard (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ)
    (B : g.Chart → ChartMap) : Prop :=
  Adapted g Ω B ∧
    ∀ M : ℕ, ∃ ss : List ℚ, IsSlopeList d μ M ss ∧
      ∀ (i j : g.Chart) (a : ℤ) (b : ℕ) (z : ℂ),
        z ∈ i.U → d.shift (a, b) z ∈ j.U →
        let F := change i j
        let step := (standardStep h ss)^[b]
        agreesThrough M z (alongTransition F (B j).Z)
          ((B i).act (step (base + C (fun _ ↦ (a : ℂ))))) ∧
        agreesThrough M z (alongTransition F (X * (B j).R))
          ((B i).act (step X))

/-- Standard charts with wall data `h` exist at the cut `μ`. -/
def Presents (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ) : Prop :=
  ∃ B, LocalStandard g Ω h μ B

/-- The same wall data `h` give the unique wall coefficients at every cut. -/
def NormalWalls (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) : Prop :=
  ∀ μ : ℝ, Presents g Ω h μ ∧ ∀ h', Presents g Ω h' μ → h' = h

end EllipticNeighborhoods
