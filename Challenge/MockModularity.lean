module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.PowerSeries.Jet

/-!
# Mock modularity for the formal neighborhood of a plane cubic

For m ≥ 1 and 0 ≤ k < m, the function in question is

    gₘ,ₖ : ℍ → ℂ,    τ ↦ g τ m k = Wₘ,₃ₖ(τ).

We construct it from the degree-nine normal line of a smooth plane cubic.
In Lean, `g` takes a complex argument and is zero outside ℍ. The Fourier
theorems restrict it to `UpperHalfPlane`.

## How to recover W from the geometry

Fix τ ∈ ℍ. Write qʳ = exp(2πi rτ), x = exp(2πiz), where z is the coordinate
on the cover of ℂ/(ℤ + τℤ). The formal variable v points across the curve.
For every rational slope s, the Hamiltonian `wall τ w s` has the expansion

    ∑ Wₘ,ₚ(τ) q^(−p²/(18m)) x^(−p) vᵐ,    m ≥ 1, p = ms ∈ ℤ.

Here Wₘ,ₚ(τ) is the entry of row `w m` at p modulo 9m. The exponential
of the Hamiltonian derivation acts on a pole v⁻ᵃU. The operator `step`
combines the period shift z ↦ z + τ with these actions in slope order.

Start with W₁ = (1,0,0,1,0,0,1,0,0). At each m ≥ 2, `IsNextRow` gives
linear equations for the 9m entries of Wₘ. For a + b = m, pair the defect
of invariance of a pole of order a with a pole of order b, using only
earlier rows. The new row must take the negative of that value on the
bracket of their leading sections. The smooth cubic gives existence and
the spanning property of the brackets gives uniqueness. Thus `build`
determines the functions Wₘ,ₚ. The theorem `reduction` shows that only
multiples of three survive and that gₘ,ₖ = gₘ,−ₖ with indices modulo m.

## Which functions transform and which functions are expanded?

* `holomorphic` proves that gₘ,ₖ is holomorphic on ℍ. Its completion
  `H m k τ u` uses a second variable Im u < 0. Its u-derivative `source`
  is a sum of products of lower completions and unary theta series.
  The limit as Im u → −∞ is gₘ,ₖ(τ). In particular g₁,₀ = H₁,₀ = 1.
* The real analytic function τ ↦ Hₘ,ₖ(τ,τ̄) has differential depth at most
  m − 1. Translation acts by exp(2πiφ), where φ = k²/(2m) − k/2.
  Inversion mixes the m components by a finite Fourier matrix and the
  factor √(−iτ)^(3(m−1)). See `mock_component` and `vector_transformations`.
* The periodic holomorphic function F(τ) = q^(−φ) gₘ,ₖ(τ) has Laurent
  expansion `A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F`.
  Then gₘ,ₖ(τ) = ∑ₙ (A.coeff n) q^(n+φ). These are Fourier coefficients
  in τ, whereas Wₘ,ₚ(τ) multiplies a monomial in x and v.

For example, `fourier_2_1` concerns g₂,₁(τ) = W₂,₃(τ). Here φ = −1/4,
so F = q^(1/4) g₂,₁ starts with q + 3q² + 3q³. Thus g₂,₁ starts with
q^(3/4) + 3q^(7/4) + 3q^(11/4). Each of the ten independent components
at heights two through five has its own theorem giving seven coefficients.
-/

@[expose] public section
noncomputable section

/-! ## General analytic conditions

The following definitions are independent of walls, theta coordinates
and the height. The differential depth and the transformation laws are
separate assertions.
-/

namespace FormalNeighborhoods

open Filter
open scoped ComplexConjugate Topology Manifold

/-- A primitive on the lower half-plane, normalized by its limit at −i∞.
The parameter τ is in the upper half-plane. Extension by zero fixes all
values outside this domain so that uniqueness holds for total functions. -/
structure IsNormalizedPrimitive (τ : ℂ) (D : ℂ → ℂ) (c : ℂ) (f : ℂ → ℂ) : Prop where
  outside : ∀ u : ℂ, ¬ (0 < τ.im ∧ u.im < 0) → f u = 0
  deriv : 0 < τ.im → ∀ u : ℂ, u.im < 0 → HasDerivAt f (D u) u
  limit : 0 < τ.im → Tendsto f (comap Complex.im atBot) (𝓝 c)

/-- The holomorphic part of a two-variable completion, recovered locally
uniformly as the lower variable tends to −i∞. -/
structure HasHolomorphicPart (F : ℂ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im}
  analytic : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2)
    {p : ℂ × ℂ | 0 < p.1.im ∧ p.2.im < 0}
  limit : ∀ K ⊆ {τ : ℂ | 0 < τ.im}, IsCompact K →
    TendstoUniformlyOn (fun (u : ℂ) τ ↦ F τ u) f (comap Complex.im atBot) K
  diagonal : AnalyticOnNhd ℝ (fun τ ↦ F τ (conj τ)) {τ : ℂ | 0 < τ.im}

/-- A product of two lower-depth factors and the conjugate of a weight
one-half modular form, with room in the depth budget for one derivative. -/
structure ShadowProduct (d : ℕ) where
  i : Fin d
  j : Fin d
  depth_le : i.val + j.val + 1 ≤ d
  u : ℂ → ℂ
  v : ℂ → ℂ
  N : ℕ
  level_pos : 0 < N
  θ : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N))

/-- The function represented by a single term of the shadow. -/
def ShadowProduct.eval {d : ℕ} (t : ShadowProduct d) (τ : UpperHalfPlane) : ℂ :=
  conj (t.θ τ) * t.u τ * t.v τ

/-- Generator functions for a given predicate on the two factors. -/
def ShadowProduct.generators (d : ℕ) (bounded : Fin d → (ℂ → ℂ) → Prop) :
    Set (UpperHalfPlane → ℂ) :=
  {p | ∃ t : ShadowProduct d, bounded t.i t.u ∧ bounded t.j t.v ∧ p = t.eval}

/-- A bound on the depth of a real analytic function on ℍ, relative to
weight 1/2 shadows. A derivative costs one step. The two factors of each
product divide the remaining budget. The span consists of finite linear
combinations with constant complex coefficients. This definition concerns
the differential equation only. The modular transformations are separate. -/
def ShadowDepthLE (d : ℕ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℝ f {τ : ℂ | 0 < τ.im} ∧
  (AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im} ∨
    (0 < d ∧ (fun τ : UpperHalfPlane ↦
      (τ.im : ℂ) * Complex.sqrt τ.im * TauCeti.conjWirtingerDeriv f τ 1) ∈
      Submodule.span ℂ (ShadowProduct.generators d (fun i F ↦ ShadowDepthLE i.val F))))
termination_by d
decreasing_by exact Fin.isLt _

/-- Depth zero is equivalent to holomorphy on the upper half-plane. -/
@[simp]
theorem shadowDepthLE_zero_iff (f : ℂ → ℂ) :
    ShadowDepthLE 0 f ↔ AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im} := by sorry

/-- The analytic conditions for Laurent expansion at a cusp of width h.
Meromorphy allows a finite principal part. Convergence, order and individual
coefficients are conclusions to be established for the functions below. -/
structure HasLaurentExpansion (h : ℝ) (F : UpperHalfPlane → ℂ) : Prop where
  width_pos : 0 < h
  holomorphic : MDiff F
  periodic : Function.Periodic (F ∘ UpperHalfPlane.ofComplex) h
  meromorphic : MeromorphicAt (UpperHalfPlane.cuspFunction h F) 0

end FormalNeighborhoods

namespace DegreeNine

open FormalNeighborhoods (IsNormalizedPrimitive HasHolomorphicPart ShadowDepthLE HasLaurentExpansion)

open Filter PowerSeries
open scoped Topology ComplexConjugate

/-- The coordinates of a complex row of length n. -/
abbrev Vec (n : ℕ) := Fin n → ℂ

/-- Height m has one wall coefficient for each residue modulo 9m. -/
abbrev Walls := (m : ℕ) → Vec (9 * m)

/-- Formal series in the transverse coordinate with function coefficients on the base. -/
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

/-- Differentiate each coefficient in the additive coordinate and divide by 2πi. -/
def D (U : Series) : Series :=
  PowerSeries.mk fun j z ↦ deriv (coeff j U) z / κ

/-- The Euler operator multiplies the coefficient of transverse degree j by j. -/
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
Write D = (2πi)⁻¹∂z. For leading theta sections f and g the bracket
B = b g Df − a f Dg has degree 9m. In the Gaussian-normalized basis
write B = ∑ⱼ Bⱼ θⱼ. Then the equation solved for x by `IsNextRow` is

    ∑ⱼ xⱼ Bⱼ = −[vᵐ x_base⁰] ((step τ (below w m) a m U − U) V),

where x_base = exp(2πiz) and U,V are the two truncated numerators.
The right side extracts the constant Fourier mode in z. -/

/-- The numerator of a pole with prescribed leading section f, truncated through its constant
term after multiplication by v⁻ᵃ. Invariance is tested through degree a. -/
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

/-- The Fourier normalization of the theta basis element of residue `j` and degree `n`. -/
def gaussian (τ : ℂ) (n j : ℕ) : ℂ := e (τ * (j : ℂ)^2 / (2 * n))

/-- The Gaussian factor changes the coefficient of mode i from 1 to q^(i²/2a). -/
def theta (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) :
    TauCeti.thetaSections a τ 0 0 :=
  gaussian τ a i.val • TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt i.isLt) hτ 0 0 i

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

/-- The height-m equation for a candidate row x. Only walls below m enter
the obstruction. For each positive split, representatives must exist for
both sections and the equation must hold for every such choice. -/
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

/-- Brackets of complementary positive heights span every theta piece from height two on. -/
theorem brackets_span (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 2 ≤ m) :
    Submodule.span ℂ {u : Sections τ m |
      ∃ (a b : ℕ) (f : Sections τ a) (g : Sections τ b),
        0 < a ∧ 0 < b ∧ a+b = m ∧ u.val = bracket a b f.val g.val} = ⊤ := by sorry

/-- All leading theta sections lift exactly when every positive split gives the required
obstruction equation at each height m ≥ 2. -/
theorem lifts_iff (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) :
    Lifts τ w ↔ ∀ m, 2 ≤ m → IsNextRow τ hτ w m (w m) := by sorry

/-! ## Geometric existence in the projective plane

Use the cubic embedding by degree-three theta functions. For its equation F,
P/Fᵐ has numerator P(y) in the wall chart. Requiring F(y) = v identifies
multiplication by F with the inclusions of successive pole spaces. -/

/-- Complex polynomials in the three coordinates of the cubic embedding. -/
abbrev PlanePolynomial := MvPolynomial (Fin 3) ℂ

/-- The three Fourier-normalized theta sections defining the cubic embedding of the elliptic
boundary. -/
def coordinates (τ : ℂ) (hτ : 0 < τ.im) (z : ℂ) : Vec 3 :=
  fun j ↦ (theta τ hτ j).val z

/-- A smooth plane cubic with the prescribed theta parametrization. The lifts y
identify homogeneous polynomials of degree 3m with all pole numerators of order at most m. -/
structure PlaneModel (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) where
  F : PlanePolynomial
  cubic : F.IsHomogeneous 3
  /-- The gradient criterion used by
  `TauCeti.AlgebraicGeometry.projectivePlaneCurve.smoothOfRelativeDimension`. -/
  smooth : ∀ p : Vec 3, p ≠ 0 → MvPolynomial.aeval p F = 0 →
    ∃ i, MvPolynomial.aeval p (MvPolynomial.pderiv i F) ≠ 0
  baseFree : ∀ z, coordinates τ hτ z ≠ 0
  image : Set.range (fun z ↦ Projectivization.mk ℂ (coordinates τ hτ z) (baseFree z)) =
    TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ F)
  fibers : ∀ z t, Projectivization.mk ℂ (coordinates τ hτ z) (baseFree z) =
    Projectivization.mk ℂ (coordinates τ hτ t) (baseFree t) ↔
    z - t ∈ (UpperHalfPlane.periodPair ⟨τ, hτ⟩).lattice
  y : Fin 3 → Series
  regular : ∀ i, Regular (y i)
  boundary : ∀ i z, coeff 0 (y i) z = coordinates τ hτ z i
  normal : MvPolynomial.aeval y F = X
  poles : ∀ m : ℕ, Set.BijOn (MvPolynomial.aeval y)
    (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (3*m) : Set PlanePolynomial)
    {U | Numerator τ w m U}

/-- Both the normalization and the existence of all lifts are conclusions. -/
theorem plane_cubic (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ w : Walls, w 1 = seed ∧ Nonempty (PlaneModel τ hτ w) ∧ Lifts τ w := by sorry

/-- The first row and all equations below m force a unique row at height m. -/
theorem unique_next (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) (hm : 2 ≤ m)
    (h₁ : w 1 = seed) (prev : ∀ j, 2 ≤ j → j < m → IsNextRow τ hτ w j (w j)) :
    ∃! x, IsNextRow τ hτ w m x := by sorry

/-- The normalized triangular system has exactly one solution at the given period. -/
theorem unique_solution (τ : ℂ) (hτ : 0 < τ.im) : ∃! w, Solves τ hτ w := by sorry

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

/-- The recursively chosen rows solve the polar system, lift all leading sections and admit a
plane cubic model. -/
theorem reconstruction (τ : ℂ) (hτ : 0 < τ.im) :
    Solves τ hτ (walls τ) ∧ Lifts τ (walls τ) ∧ Nonempty (PlaneModel τ hτ (walls τ)) := by sorry

/-- If a second sequence h lifts every leading section and η(τ)³h₁ is the seed,
then Wₘ = η(τ)^(3m) hₘ. Applying this to a log Gromov–Witten series requires
independent proofs of these two hypotheses. -/
theorem compare_original (τ : ℂ) (hτ : 0 < τ.im) (h : Walls)
    (initial : ∀ j, ModularForm.eta τ ^ 3 * h 1 j = seed j) (lift : Lifts τ h) :
    ∀ m j, ModularForm.eta τ ^ (3*m) * h m j = walls τ m j := by sorry

/-! ## Reduction and the unary theta shadows -/

local notation "ℍₒ" => UpperHalfPlane.upperHalfPlaneSet

/-- The product of the upper period half-plane and the lower completion half-plane. -/
def domain : Set (ℂ × ℂ) := {p | 0 < p.1.im ∧ p.2.im < 0}

/-- For fixed m and k, τ ↦ g τ m k is the holomorphic part of Hₘ,ₖ.
It is the coefficient of q^(−k²/(2m)) x^(−3k) vᵐ in the Hamiltonian of slope 3k/m. -/
def g (τ : ℂ) (m : ℕ) (k : Fin m) : ℂ := atIndex (walls τ m) (3 * (k.val : ℤ))

/-- The full row vanishes off 3ℤ and has period 3m. The reduced row is even. -/
theorem reduction (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
    atIndex (g τ m) (-p) = atIndex (g τ m) p := by sorry

/-- Each reduced component is holomorphic throughout the upper half-plane. -/
theorem holomorphic (m : ℕ) (k : Fin m) :
    AnalyticOnNhd ℂ (fun τ ↦ g τ m k) ℍₒ := by sorry

/-- The exponent φ for translation by one. Multiplying by q^(−φ) removes the multiplier. -/
def phase (m k : ℕ) : ℚ := (k : ℚ)^2 / (2 * m) - (k : ℚ)/2

/-- The diagonal translation operator on height-`m` reduced components. -/
def T {m : ℕ} (x : Vec m) : Vec m :=
  fun k ↦ e (phase m k.val) * x k

/-- Transport the discrete Fourier transform to the indices of the theta basis. -/
def S {m : ℕ} (x : Vec m) : Vec m := fun k ↦
  letI : NeZero m := ⟨(Nat.zero_lt_of_lt k.isLt).ne'⟩
  let ι := ZMod.finEquiv m
  (-1 : ℂ)^(m+1) / Real.sqrt m * ZMod.dft (x ∘ ι.symm) (ι k)

/-- The principal square root of −iτ. -/
def J (τ : ℂ) : ℂ := Complex.sqrt (-Complex.I * τ)

/-- Structure constants for multiplying degree-a and degree-b theta sections.
After reduction the two degrees are a and b. -/
def kernel (τ : ℂ) {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) : ℂ :=
  if hτ : 0 < τ.im then
    let f := theta τ hτ i
    let l := theta τ hτ j
    let p : TauCeti.thetaSections (a+b) τ 0 0 :=
      ⟨fun z ↦ f.val z * l.val z, by
        simpa only [add_zero] using TauCeti.mul_mem_thetaSections f.property l.property⟩
    let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) hτ 0 0
    B.repr p k / gaussian τ (a+b) k.val
  else 0

/-- Sum over the actual integer modes in the prescribed residue classes. -/
theorem unary_theta (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    HasSum (fun l : ℤ ↦
      if l ≡ i.val [ZMOD a] ∧ (k.val : ℤ) - l ≡ j.val [ZMOD b] then
        e (τ * (((a : ℂ) + b) * l - a * (k.val : ℂ))^2 / (2 * a * b * ((a : ℂ) + b)))
      else 0) (kernel τ i j k) := by sorry

/-- Contraction of the conjugate theta product kernel with two reduced wall vectors. -/
def pair {a b : ℕ} (τ : ℂ) (x : Vec a) (y : Vec b) : Vec (a+b) :=
  fun k ↦ ∑ i : Fin a, ∑ j : Fin b, conj (kernel τ i j k) * x i * y j

/-- All entries of the shadow at a fixed pair of degrees share a principal level. -/
theorem shadow_common_level (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧ ∀ (i : Fin a) (j : Fin b) (k : Fin (a+b)),
      ∃ f : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N)),
        ∀ τ : UpperHalfPlane, f τ = kernel τ i j k := by sorry

/-- Each unary theta shadow entry is a half-integral modular form on some principal
congruence subgroup of level divisible by four. -/
theorem shadow_entry {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N)),
      ∀ τ : UpperHalfPlane, f τ = kernel τ i j k := by sorry

/-- The shadow pairing intertwines translation, with the phase of the output component. -/
theorem shadow_translate {a b : ℕ} (τ : ℂ) (hτ : 0 < τ.im)
    (x : Vec a) (y : Vec b) (k : Fin (a+b)) :
    pair (τ+1) (T x) (T y) k =
      Function.Periodic.qParam 1 (phase (a+b) k.val) * pair τ x y k := by sorry

/-- The shadow pairing intertwines inversion, with the finite Fourier transform and the
conjugate inversion factor at the output. -/
theorem shadow_invert {a b : ℕ} (τ : ℂ) (hτ : 0 < τ.im)
    (x : Vec a) (y : Vec b) (k : Fin (a+b)) :
    pair (-1/τ) (S x) (S y) k = (-conj (J τ)) * S (pair τ x y) k := by sorry

/-! ## The primitive for a single component

Fix m, k and τ. The equation for u involves only strictly smaller heights.
The limit at −i∞ is gₘ,ₖ(τ). For example at height two, the only split
is 1 + 1 and H₁,₀ = 1. Writing Y = (τ − u)/(2i) and ū = conj u, we have

    ∂ᵤ H₂,ₖ(τ,u) = 3 conjugate(kernel ū 0 0 k) / (16πi Y √Y).

Here `kernel` gives the coefficient of the kth degree-two theta section
in the square of the degree-one theta section at period ū. -/

/-- In height `m`, the scalar source only uses the two strictly lower
heights from each ordered positive splitting. -/
def source (m : ℕ) (k : Fin m) (τ u : ℂ) (x : (a : ℕ) → a < m → Fin a → ℂ) : ℂ :=
  let Y := (τ - u) / (2 * Complex.I)
  let root := Complex.sqrt Y
  3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I * Y * root) *
    ∑ a : Fin m,
      if ha : 0 < a.val then
        let b := m-a.val
        let r : Fin (a.val+b) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin a.val, ∑ j : Fin b,
            conj (kernel (conj u) i j r) * x a.val a.isLt i * x b (by dsimp only [b]; omega) j
      else 0

/-- Select the scalar primitive for one component from the primitives at
strictly lower heights. The holomorphic part fixes its integration constant. -/
def H (m : ℕ) (k : Fin m) (τ : ℂ) : ℂ → ℂ :=
  Classical.epsilon (IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ha i ↦ H a i τ u)) (g τ m k))
termination_by m
decreasing_by exact _ha

/-- At fixed height, index and period, the lower-variable equation and its boundary value
determine one primitive with the specified zero extension. -/
theorem scalar_unique (m : ℕ) (k : Fin m) (τ : ℂ) :
    ∃! f : ℂ → ℂ,
      IsNormalizedPrimitive τ (fun u ↦ source m k τ u (fun a _ i ↦ H a i τ u)) (g τ m k) f := by sorry

/-- The normalized first row gives the constant function one before and after completion. -/
theorem first_component (τ u : ℂ) (hτ : 0 < τ.im) (hu : u.im < 0) :
    g τ 1 0 = 1 ∧ H 1 0 τ u = 1 := by sorry

/-! ## Transformation laws and the shadow

The first statement treats a single function. Inversion mixes components
at the same height. The second statement displays the two matrices acting
on the diagonal, with the principal square root of −iτ. -/

/-- Analytic, modular, and differential laws for each completed component. -/
theorem mock_component (m : ℕ) (k : Fin m) :
    HasHolomorphicPart (H m k) (fun τ ↦ g τ m k) ∧
    (∀ τ u : ℂ, 0 < τ.im → u.im < 0 →
      H m k (τ+1) (u+1) =
        Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ)^2 / (2*m) - (k.val : ℂ)/2)) *
          H m k τ u) ∧
    (∀ τ u : ℂ, 0 < τ.im → u.im < 0 →
      H m k (-1/τ) (-1/u) =
        Complex.sqrt (-Complex.I*τ)^(3*(m-1)) *
          ((-1 : ℂ)^(m+1)/(Real.sqrt m : ℂ) *
            ∑ j : Fin m, Complex.exp (2 * Real.pi * Complex.I * (-(k.val : ℂ)*j.val/m)) *
              H m j τ u)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ τ : ℂ, 1 ≤ τ.im → ‖H m k τ (conj τ)‖ ≤ Real.exp (C*τ.im)) ∧
    (∀ τ : ℂ, 0 < τ.im →
      TauCeti.conjWirtingerDeriv (fun z ↦ H m k z (conj z)) τ 1 =
        source m k τ (conj τ) (fun a _ i ↦ H a i τ (conj τ))) := by sorry

/-- At fixed height, translation acts diagonally and inversion by a finite Fourier matrix with
the principal square-root factor. The growth estimate is uniform on each vertical strip. -/
theorem vector_transformations (m : ℕ) (_hm : 0 < m) :
    let F (τ : UpperHalfPlane) (k : Fin m) := H m k τ (conj (τ : ℂ))
    let A := Matrix.diagonal (fun k : Fin m ↦
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ)^2 / (2*m) - (k.val : ℂ)/2)))
    let B := Matrix.of (fun k j : Fin m ↦
      (-1 : ℂ)^(m+1)/(Real.sqrt m : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (-(k.val : ℂ)*j.val/m)))
    (∀ i, AnalyticOnNhd ℝ (fun z : ℂ ↦ F (UpperHalfPlane.ofComplex z) i) {z : ℂ | 0 < z.im}) ∧
    (∀ τ : UpperHalfPlane, F (UpperHalfPlane.ofComplex ((τ : ℂ)+1)) = A.mulVec (F τ)) ∧
    (∀ τ : UpperHalfPlane, F (UpperHalfPlane.ofComplex (-1/(τ : ℂ))) =
      Complex.sqrt (-Complex.I*(τ : ℂ)) ^ (3*(m-1)) • B.mulVec (F τ)) ∧
    (∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ τ : UpperHalfPlane, |τ.re| ≤ R → 1 ≤ τ.im →
      ∀ i, ‖F τ i‖ ≤ Real.exp (C*τ.im)) := by sorry

/-- The diagonal has differential depth at most m − 1. Minimality is left open. -/
theorem shadow_depth (m : ℕ) (k : Fin m) :
    ShadowDepthLE (m-1) (fun τ ↦ H m k τ (conj τ)) := by sorry

/-- At height two, the zeroth completed component fails to be holomorphic on the diagonal. -/
theorem second_component_nonholomorphic :
    ¬ AnalyticOnNhd ℂ (fun τ ↦ H 2 0 τ (conj τ)) {τ : ℂ | 0 < τ.im} := by sorry

/-! ## Fourier expansion of the holomorphic part

Use q = exp(2πiτ) and remove the T phase before expanding at width one.
If F = q^(−φ) g and φ = phase m k.val, the coefficient of qⁿ in F
is the coefficient of q^(n+φ) in g. The branch is fixed by qʳ = exp(2πi rτ). -/

/-- After removal of the T phase, the Laurent coefficients are rational and their series
recovers the function at every point of the upper half-plane. -/
theorem fourier_expansion (m : ℕ) (k : Fin m) :
    let F (τ : UpperHalfPlane) := Function.Periodic.qParam 1
      (-(phase m k.val : ℂ) * (τ : ℂ)) * g τ m k
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    Function.Periodic (F ∘ UpperHalfPlane.ofComplex) 1 ∧
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 F) 0 ∧
    (∀ n : ℤ, ∃ c : ℚ, A.coeff n = (c : ℂ)) ∧
    ∀ τ : UpperHalfPlane,
      HasSum (fun n : ℤ ↦ A.coeff n * e (τ : ℂ) ^ n) (F τ) := by sorry

/-! ## Leading exponent and seven consecutive coefficients per component

At height m, reflection leaves the indices 0 through ⌊m/2⌋ to check.
Each theorem names the wall index 3k, the periodic function F, and its
Laurent expansion A. The order of A gives the first index. Adding the
translation exponent φ recovers the leading exponent of g. -/

/-- At height 2 the component k = 0 reads wall index 0. Its first seven coefficients
start at exponent 0 in the original q-series. -/
theorem fourier_2_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 2 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 2 0 = walls τ 2 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 2 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![-1/4, 3/2, 3, 4, 9/2, 6, 6] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 2 the component k = 1 reads wall index 3. Its first seven coefficients
start at exponent 3/4 in the original q-series. -/
theorem fourier_2_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/4 : ℂ) * (τ : ℂ))) * g τ 2 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 2 1 = walls τ 2 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 2 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 1 ∧ (A.order : ℚ) - 1/4 = (3/4) ∧
    ∀ i : Fin 7, A.coeff (1 + (i.val : ℤ)) =
      ((![1, 3, 3, 6, 3, 9, 4] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 3 the component k = 0 reads wall index 0. Its first seven coefficients
start at exponent 0 in the original q-series. -/
theorem fourier_3_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 3 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 3 0 = walls τ 3 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 3 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![1/9, -1, 3, 17, 41, 78, 120] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 3 the component k = 1 reads wall index 3. Its first seven coefficients
start at exponent 5/3 in the original q-series. -/
theorem fourier_3_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/3 : ℂ) * (τ : ℂ))) * g τ 3 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 3 1 = walls τ 3 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 3 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 2 ∧ (A.order : ℚ) - 1/3 = (5/3) ∧
    ∀ i : Fin 7, A.coeff (2 + (i.val : ℤ)) =
      ((![3, 15, 36, 69, 114, 165, 246] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 4 the component k = 0 reads wall index 0. Its first seven coefficients
start at exponent 0 in the original q-series. -/
theorem fourier_4_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 4 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 0 = walls τ 4 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![-1/16, 3/4, -27/8, 11/2, 183/2, 693/2, 1829/2] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 4 the component k = 1 reads wall index 3. Its first seven coefficients
start at exponent 21/8 in the original q-series. -/
theorem fourier_4_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((3/8 : ℂ) * (τ : ℂ))) * g τ 4 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 1 = walls τ 4 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 3 ∧ (A.order : ℚ) - 3/8 = (21/8) ∧
    ∀ i : Fin 7, A.coeff (3 + (i.val : ℤ)) =
      ((![13, 90, 315, 806, 1716, 3195, 5502] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 4 the component k = 2 reads wall index 6. Its first seven coefficients
start at exponent 3/2 in the original q-series. -/
theorem fourier_4_2 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((1/2 : ℂ) * (τ : ℂ))) * g τ 4 2
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 4 2 = walls τ 4 6) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 4 2) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 2 ∧ (A.order : ℚ) - 1/2 = (3/2) ∧
    ∀ i : Fin 7, A.coeff (2 + (i.val : ℤ)) =
      ((![-1/4, 9, 297/4, 275, 2901/4, 1575, 5953/2] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 5 the component k = 0 reads wall index 0. Its first seven coefficients
start at exponent 0 in the original q-series. -/
theorem fourier_5_0 :
    let F (τ : UpperHalfPlane) : ℂ := g τ 5 0
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 0 = walls τ 5 0) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 0) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 0 ∧ (A.order : ℚ) - 0 = 0 ∧
    ∀ i : Fin 7, A.coeff (0 + (i.val : ℤ)) =
      ((![1/25, -3/5, 18/5, -49/5, 21/5, 2547/5, 13919/5] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 5 the component k = 1 reads wall index 3. Its first seven coefficients
start at exponent 18/5 in the original q-series. -/
theorem fourier_5_1 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((2/5 : ℂ) * (τ : ℂ))) * g τ 5 1
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 1 = walls τ 5 3) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 1) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 4 ∧ (A.order : ℚ) - 2/5 = (18/5) ∧
    ∀ i : Fin 7, A.coeff (4 + (i.val : ℤ)) =
      ((![68, 600, 2712, 8726, 22746, 51147, 103429] : Fin 7 → ℚ) i : ℂ) := by sorry

/-- At height 5 the component k = 2 reads wall index 6. Its first seven coefficients
start at exponent 12/5 in the original q-series. -/
theorem fourier_5_2 :
    let F (τ : UpperHalfPlane) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((3/5 : ℂ) * (τ : ℂ))) * g τ 5 2
    let A := TauCeti.UpperHalfPlane.laurentQExpansion 1 F
    (∀ τ : UpperHalfPlane, g τ 5 2 = walls τ 5 6) ∧
    AnalyticOnNhd ℂ (fun τ ↦ g τ 5 2) {τ : ℂ | 0 < τ.im} ∧
    HasLaurentExpansion 1 F ∧
    A.order = 3 ∧ (A.order : ℚ) - 3/5 = (12/5) ∧
    ∀ i : Fin 7, A.coeff (3 + (i.val : ℤ)) =
      ((![1, 57, 498, 2302, 7557, 20031, 45678] : Fin 7 → ℚ) i : ℂ) := by sorry

end DegreeNine
