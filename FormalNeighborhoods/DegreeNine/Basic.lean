module

public import FormalNeighborhoods.DegreeNine.Theta.Basis
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.Complex.QuasiPeriodic.Fourier
public import TauCeti.RingTheory.PowerSeries.Jet

/-!
# The polar recurrence in degree nine

The normalized first wall has nine entries. At height m the polar
obstruction determines 9m coordinates from strictly lower heights.
The reduced component g at index k reads the wall at index 3k.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries

/-- The degree-nine wall rows, with $9m$ coordinates at transverse height $m$. -/
abbrev Walls := (m : ℕ) → Vec (9 * m)
/-- Formal series in the normal coordinate with complex-valued functions of the base as
coefficients. -/
abbrev Series := PowerSeries (ℂ → ℂ)
/-- Theta sections of degree `9 * m` at period `τ`, with zero characteristic. -/
abbrev Sections (τ : ℂ) (m : ℕ) := TauCeti.thetaSections (9 * m) τ 0 0

/-- The exponential normalization constant `2πi` used for Fourier modes and base derivatives. -/
def κ : ℂ := 2 * Real.pi * Complex.I
local notation "e" => Function.Periodic.qParam 1

/-- Periodic indexing, also for negative Fourier modes. -/
def atIndex {n : ℕ} (x : Vec n) (p : ℤ) : ℂ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    x ((ZMod.finEquiv n).symm p)

/-- The normalized first wall row, supported with value one at the indices divisible by three. -/
def seed : Vec (9 * 1) := fun j ↦ if 3 ∣ j.val then 1 else 0

/-! ## The ordered wall product on a pole of order a

The formal variable X is the normal coordinate v. A series U represents
v⁻ᵃU. In the additive coordinate z, D = (2πi)⁻¹∂z and E = v∂ᵥ.
Use one fixed period of slopes (−9/2, 9/2]. -/

/-- The Hamiltonian of slope `s`, taking the Fourier mode of index `s * m` when that index is
integral in positive height `m`. -/
def wall (τ : ℂ) (w : Walls) (s : ℚ) : Series :=
  PowerSeries.mk fun m z ↦
    let p : ℤ := ⌊s * m⌋
    if 0 < m ∧ (p : ℚ) = s * m then
      atIndex (w m) p * e (-(τ * (p : ℂ)^2 / (18 * m) + p * z))
    else 0

/-- Taking the union before sorting ensures coincident rays act only once. -/
def slopes (M : ℕ) : List ℚ :=
  let rays := (Finset.Icc 1 M).biUnion fun m : ℕ ↦
    let b := 9 * (m : ℤ)
    (Finset.Icc (-b) b).image fun p : ℤ ↦ (p : ℚ) / m
  (rays.filter fun s ↦ -9/2 < s ∧ s ≤ 9/2).sort (· ≤ ·)

/-- The base derivative on transverse coefficients, normalized by $2\pi i$. -/
def D (U : Series) : Series :=
  PowerSeries.mk fun j z ↦ deriv (coeff j U) z / κ

/-- The Euler derivative in the transverse coordinate. -/
def E (U : Series) : Series := X * d⁄dX U

/-- On pole numerators the Hamiltonian acts by a first-order operator with a
zeroth-order term. Its exponential is finite in each normal jet. -/
def flow (a : ℕ) (H U : Series) : Series :=
  let ad (P : Series) := E H * D P - D H * (E P - a • P)
  PowerSeries.mk fun j ↦ ∑ i ∈ Finset.range (j+1),
    coeff i (PowerSeries.exp ℚ) • coeff j (ad^[i] U)

/-- Pull back first by the theta deck map, then from largest to smallest slope. -/
def step (τ : ℂ) (w : Walls) (a M : ℕ) (U : Series) : Series :=
  (slopes M).foldr (fun s ↦ flow a (wall τ w s)) (PowerSeries.mk fun j z ↦
    let t := TauCeti.thetaFactor 9 τ 0 0 0 1 z
    t ^ j * t⁻¹ ^ a * coeff j U (z + τ))

/-- A series with entire and period-one coefficients on the additive elliptic cover. -/
def Regular (U : Series) : Prop :=
  ∀ j, Differentiable ℂ (coeff j U) ∧ Function.Periodic (coeff j U) (1 : ℂ)

/-- Invariance of the numerator of a pole of order `a` under the wall step through transverse
order `M`. -/
def InvariantThrough (τ : ℂ) (w : Walls) (a M : ℕ) (U : Series) : Prop :=
  PowerSeries.jet (ℂ → ℂ) (M+1) (step τ w a M U) = PowerSeries.jet (ℂ → ℂ) (M+1) U

/-- A regular series whose associated pole of order `a` is invariant under the deck action to
all transverse orders. -/
def Numerator (τ : ℂ) (w : Walls) (a : ℕ) (U : Series) : Prop :=
  Regular U ∧ ∀ M, InvariantThrough τ w a M U

/-- Every prescribed leading section lifts to all orders. -/
def Lifts (τ : ℂ) (w : Walls) : Prop :=
  ∀ a : ℕ, 0 < a → ∀ f : Sections τ a,
    ∃ U, Numerator τ w a U ∧ coeff 0 U = f.val

/-! ## A triangular linear system

At m = a+b keep just the terms of pole orders a,…,0 and b,…,0.
The new wall enters by the dual of the Poisson bracket. -/

/-- A regular numerator with prescribed leading theta section, degree at most `a`, and wall
invariance through height `a`. -/
structure IsPolarRepresentative (τ : ℂ) (w : Walls) (a : ℕ) (f : Sections τ a)
    (U : Series) : Prop where
  regular : Regular U
  leading : coeff 0 U = f.val
  truncated : ∀ j > a, coeff j U = 0
  invariant : InvariantThrough τ w a a U

/-- The weighted first-order bracket of sections of heights `a` and `b`, taking values at height
`a + b`. -/
def bracket (a b : ℕ) (f g : ℂ → ℂ) : ℂ → ℂ :=
  fun z ↦ ((b : ℂ) * g z * deriv f z - (a : ℂ) * f z * deriv g z) / κ

/-- A row of wall coefficients is dual to Gaussian-normalized theta sections. -/
def value (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (x : Vec (9*m)) :
    Module.Dual ℂ (Sections τ m) :=
  ∑ j : Fin (9*m), (x j / gaussian τ (9*m) j.val) •
    (TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) hτ 0 0).coord j

/-- The wall sequence obtained by retaining only the rows of height strictly less than `m`. -/
def below (w : Walls) (m : ℕ) : Walls := fun j ↦ if j < m then w j else 0

/-- The zeroth Fourier coefficient of the degree-`m` term of the deck discrepancy
paired with the second pole numerator. -/
def obstruction (τ : ℂ) (w : Walls) (a m : ℕ) (U V : Series) : ℂ :=
  TauCeti.twistedFourierCoeff 0 (coeff m ((step τ w a m U - U) * V)) 0

/-- The right hand side uses the product with the height-m wall omitted.
Require polar representatives to exist and the equation to hold for every choice. -/
def IsNextRow (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) (x : Vec (9*m)) : Prop :=
  let v := below w m
  ∀ a b : ℕ, 0 < a → 0 < b → a+b = m →
    ∀ (f : Sections τ a) (g : Sections τ b),
      (∃ U, IsPolarRepresentative τ v a f U) ∧ (∃ V, IsPolarRepresentative τ v b g V) ∧
      ∃ B : Sections τ m, B.val = bracket a b f.val g.val ∧
        ∀ U V, IsPolarRepresentative τ v a f U → IsPolarRepresentative τ v b g V →
          value τ hτ m x B = -obstruction τ v a m U V

/-- The normalized degree-nine reconstruction equations at every height, with first row `seed`. -/
def Solves (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) : Prop :=
  w 1 = seed ∧ ∀ m, 2 ≤ m → IsNextRow τ hτ w m (w m)

/-- Solve just one linear system at a time. The uniqueness theorem guarantees
that the choice at each stage is forced by the rows already computed. -/
def build (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) : Vec (9*m) :=
  match m with
  | 0 => 0
  | 1 => seed
  | n+2 =>
    let prev : Walls := fun j ↦ if _hj : j < n+2 then build τ hτ j else 0
    Classical.epsilon (IsNextRow τ hτ prev (n+2))
termination_by m

/-- The recursively reconstructed degree-nine wall sequence, extended by zero outside the upper
half-plane. -/
def walls (τ : ℂ) : Walls := if hτ : 0 < τ.im then build τ hτ else 0

/-- The sequence of reduced Fourier rows, with `m` entries in height `m`. -/
abbrev Levels := (m : ℕ) → Vec m
/-- The reduced holomorphic wall vector at height `m`, obtained by reading the full row at
indices divisible by three. -/
def g (τ : ℂ) : Levels := fun m k ↦ atIndex (walls τ m) (3 * (k.val : ℤ))

end DegreeNine
