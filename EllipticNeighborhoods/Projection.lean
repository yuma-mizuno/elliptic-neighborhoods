module

public import Mathlib.Data.DFinsupp.Module
public import TauCeti.Analysis.Complex.Laurent.Basic
public import EllipticNeighborhoods.HarmonicCoordinates

/-!
The standard and harmonic projections assign graded theta sections to meromorphic germs.
Their comparison uses the derivative of completion and the filtration by pole order.
-/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series

/-! ## Meromorphic germs and leading coefficients -/

/-- Germs along E of functions on punctured neighborhoods of E. -/
abbrev Off (S : Surface d) :=
  Germ (𝓝ˢ (Set.range S.ι) ⊓ 𝓟 (Set.range S.ι)ᶜ) ℂ

/-- The function `u` extends `t^m f` holomorphically across the axis in chart `i`. -/
def Clears {S : Surface d} (i : Patch S) (m : ℕ) (f : S.M → ℂ) (u : Plane → ℂ) : Prop :=
  AnalyticOnNhd ℂ u (axis i.U) ∧ ∀ z ∈ i.U, ∀ᶠ p in 𝓝 (z, (0 : ℂ)),
    p.2 ≠ 0 → p.2 ^ m * f (i.e.symm p) = u p

/-- Meromorphic germs `f` for which `t^m f` extends holomorphically in every boundary chart. -/
def poles (S : Surface d) (m : ℕ) : Submodule ℂ (Off S) where
  carrier := {a | ∃ f : S.M → ℂ, (f : Off S) = a ∧ ∀ i : Patch S, ∃ u, Clears i m f u}
  zero_mem' := by
    refine ⟨0, rfl, fun i ↦ ⟨0, analyticOnNhd_const, fun z _ ↦ ?_⟩⟩
    exact Eventually.of_forall fun p _ ↦ mul_zero _
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, rfl, fun i ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf i
    obtain ⟨v, hv, ev⟩ := hg i
    refine ⟨u + v, hu.add hv, fun z hz ↦ ?_⟩
    filter_upwards [eu z hz, ev z hz] with p h₁ h₂ t
    simp only [Pi.add_apply, mul_add, h₁ t, h₂ t]
  smul_mem' := by
    rintro c _ ⟨f, rfl, hf⟩
    refine ⟨c • f, rfl, fun i ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf i
    refine ⟨fun p ↦ c • u p, analyticOnNhd_const.smul hu, fun z hz ↦ ?_⟩
    filter_upwards [eu z hz] with p h t
    simp only [Pi.smul_apply, smul_eq_mul, ← h t, mul_left_comm]

/-- The complex vector space of meromorphic germs with pole order at most `m` along `E`. -/
abbrev Am (S : Surface d) (m : ℕ) := ↥(poles S m)

/-- The local numerator `u` represents the germ `a` after clearing a pole of order at most `m`. -/
def Numerator {S : Surface d} (i : Patch S) {m : ℕ} (a : Am S m) (u : Plane → ℂ) : Prop :=
  ∃ f : S.M → ℂ, (f : Off S) = a.val ∧ Clears i m f u

/-- Every theta section occurs as a leading coefficient `(t^k f)|_E / cᵢ^k` in degree `k`. -/
def LeadingOnto (g : BoundaryGerm d) (k : ℕ) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0, ∃ a : Am g.S k, ∀ i : g.Chart,
    ∃ u, Numerator i a u ∧ ∀ z (hz : z ∈ i.U),
      u (z, 0) = (TauCeti.holomorphicGerms.eval z hz (g.c i)) ^ k * σ.val z

/-- The graded direct sum in theta coordinates, with constants in degree zero. -/
abbrev Sections (d : Data) := ℂ × (Π₀ m : ℕ, Fin (d.n*m) → ℂ)

/-- The graded sections whose components in degrees above `m` vanish. -/
def Height (d : Data) (m : ℕ) : Set (Sections d) := {s | ∀ k > m, s.2 k = 0}

/-- The pairing of wall coefficients with positive degrees. Finite support makes the sum finite. -/
def pair (ξ : Walls d) (s : Sections d) : ℂ := by
  classical
  exact s.2.sum fun m a ↦ ∑ j, ξ m j * a j

/-! ## Standard and harmonic projections of meromorphic germs -/

/-- Pullback of each coefficient from the cylinder by `z ↦ exp(2πiz)`. -/
def onLog (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ coeff k F (Complex.exp (kappa * z))

/-- The standard expansion `F` of `v^m f` on `ℂˣ` at cut `μ`. For `t^m f = u` and `v = tR`,
the relation is `B^*F = R^m u`. The coefficients vanish at `x = 0` by convention. -/
def StandardExpansion (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  hol {0}ᶜ F ∧ (∀ k, coeff k F 0 = 0) ∧
  ∃ B, LocalStandard g Ω h μ B ∧ ∀ i, ∃ u, Numerator i a u ∧
    sameOn i.U ((B i).act (onLog F)) ((B i).R ^ m * jet u)

/-- The constant term at cut `0` and normalized coefficients of `x^j v^(−k)` at cut `j/k`. -/
def StandardProjection (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ ∀ μ : ℝ, (∃! F, StandardExpansion g Ω h μ a F) ∧
    ∀ F, StandardExpansion g Ω h μ a F →
      (μ = 0 → s.1 = TauCeti.circleLaurentCoeff (coeff m F) 0 1 0) ∧
      ∀ k, 0 < k → k ≤ m → ∀ j : Fin (d.n*k), μ = (j.val : ℝ) / k →
        s.2 k j = Complex.exp (-kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k)) *
          TauCeti.circleLaurentCoeff (coeff (m-k) F) 0 1 j.val

/-- The expansion `F = v^m Φ^*f` satisfies `R^m F = Φ^*(t^m f)` when `Φ^*t = vR`. -/
def HarmonicExpansion (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  (∀ k, ContDiff ℝ ⊤ (coeff k F)) ∧ ∀ i : g.Chart,
    ∃ (W : Opens d.E) (hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
      (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
      ∃ (u : Plane → ℂ) (T U : Formal g.S W),
        Numerator i a u ∧ Represents i hw Prod.snd T ∧ Represents i hw u U ∧
        let R : Series := PowerSeries.mk fun k ↦ coeff (k+1) (readLocal (p.φ W T))
        sameOn i.U (R ^ m * F) (readLocal (p.φ W U))

/-- The average over the period parallelogram parametrized by `z = r + sτ`. -/
def torusMean (d : Data) (f : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (r + s * d.τ)

/-- The residual is orthogonal to all sections of `Nᵏ` for the unitary inner product. -/
def Orthogonal (d : Data) (k : ℕ) (f : ℂ → ℂ) (s : Sections d) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0,
    (torusMean d fun z ↦
      frame d k z * (f z - ∑ j, s.2 k j * (sigma d k j).val z) *
        conj (frame d k z * σ.val z)) = 0

/-- The mean in degree zero and orthogonal projections of polar coefficients in the unitary frame. -/
def HarmonicProjection (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ (∃! F, HarmonicExpansion g p a F) ∧ ∀ F, HarmonicExpansion g p a F →
    s.1 = torusMean d (coeff m F) ∧
    ∀ k, 0 < k → k ≤ m → Orthogonal d k (coeff (m-k) F) s ∧
      ∀ j : Fin (d.n*k), s.2 k j = torusMean d fun z ↦
        frame d k z * coeff (m-k) F z * eta d k j z

/-- A family of linear maps on germs of bounded pole order, one for each bound. -/
abbrev Projection (S : Surface d) := ∀ m, Am S m →ₗ[ℂ] Sections d

/-- The image of a germ is independent of the chosen bound on its pole order. -/
def Coherent {S : Surface d} (P : Projection S) : Prop :=
  ∀ m n (a : Am S m) (b : Am S n), a.val = b.val → P m a = P n b

/-! ## The derivative of completion and the change of basis -/

/-- The map `J` records the directional derivatives of completion at `h` for fixed `u`.
In positive degrees `Jᵀ (Bσ)₊ = σ₊`. The constant term uses the original wall data `h`. -/
def ChangeOfBasis (h : Walls d) (H : Walls d → ℂ → Walls d) (u : ℂ)
    (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  (∀ m, B '' Height d m = Height d m) ∧
  ∃ J : Walls d →ₗ[ℂ] Walls d,
    (∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ H (h + t • ξ) u m k) (J ξ m k) 0) ∧
    ∀ s, (B s).1 = s.1 + pair (fun m j ↦ (m : ℂ) * h m j) s / (kappa * (d.τ - u)) ∧
      ∀ ξ, pair (J ξ) (B s) = pair ξ s

/-- `P = B ∘ q` and `P` separates germs. Leading coefficient lifts imply surjectivity up to the bound. -/
def ProjectionResult (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g)
    (h : Walls d) (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  ∃ q P : Projection g.S, Coherent q ∧ Coherent P ∧
    (∀ m a, StandardProjection g Ω h a (q m a) ∧ HarmonicProjection g p a (P m a)) ∧
    (∀ m a, P m a = B (q m a)) ∧
    (∀ m n (a : Am g.S m) (b : Am g.S n), P m a = P n b → a.val = b.val) ∧
    ∀ m, (∀ k, 1 ≤ k → k ≤ m → LeadingOnto g k) →
      Function.Injective (P m) ∧ Set.range (P m) = Height d m

/-- The coordinate theorem, unique completion for every `h`, and comparison at all pole bounds. -/
def ProjectionComparisonTheorem : Prop :=
  HarmonicCoordinatesTheorem ∧ ∀ d : Data, ∃ H : Walls d → ℂ → Walls d,
    (∀ h, IsCompletion h (H h) ∧ ∀ F, IsCompletion h F → F = H h) ∧
    (∀ h (u : ℂ), u.im < 0 → ∃! B, ChangeOfBasis h H u B) ∧
    ∀ g : BoundaryGerm d, ∃ Ω p h B,
      Normalized g Ω ∧ IsHarmonic g Ω p ∧ NormalWalls g Ω h ∧
      readGlobal p.A = thetaPotential (H h (conj d.τ)) ∧
      ChangeOfBasis h H (conj d.τ) B ∧ ProjectionResult g Ω p h B

/-- Injectivity on each filtered piece requires no lifting hypothesis. -/
theorem ProjectionResult.injective {g : BoundaryGerm d} {Ω : Volume g.S}
    {p : Candidate g} {h : Walls d} {B : Sections d ≃ₗ[ℂ] Sections d}
    (result : ProjectionResult g Ω p h B) :
    ∃ P : Projection g.S, (∀ m a, HarmonicProjection g p a (P m a)) ∧
      ∀ m, Function.Injective (P m) := by
  obtain ⟨_, P, _, _, proj, _, inj, _⟩ := result
  exact ⟨P, fun m a ↦ (proj m a).2, fun m a b hab ↦ Subtype.ext (inj m m a b hab)⟩

/-- In particular, the same B compares both projections for all pole bounds. -/
theorem ProjectionComparisonTheorem.projections (result : ProjectionComparisonTheorem) {g : BoundaryGerm d}
    {Ω : Volume g.S} (hn : Normalized g Ω) {p : Candidate g} (hp : IsHarmonic g Ω p)
    {h : Walls d} {μ : ℝ} (hw : Presents g Ω h μ) :
    ∃ (H : Walls d → ℂ → Walls d) (B : Sections d ≃ₗ[ℂ] Sections d),
      (∀ a, IsCompletion a (H a)) ∧ ChangeOfBasis h H (conj d.τ) B ∧
      ProjectionResult g Ω p h B := by
  obtain ⟨_, Ω₀, _, u, q, _, unique, _⟩ := result.1.2 d g
  obtain rfl := u Ω hn
  obtain ⟨H, sol, _, allGerms⟩ := result.2 d
  obtain ⟨Ω', p', h', B, hn', hp', normal, _, change, proj⟩ := allGerms g
  obtain rfl := u Ω' hn'
  have eh : h = h' := (normal μ).2 h hw
  have ep : p = p' := (unique p hp).trans (unique p' hp').symm
  subst h p
  exact ⟨H, B, fun a ↦ (sol a).1, change, proj⟩

end EllipticNeighborhoods
