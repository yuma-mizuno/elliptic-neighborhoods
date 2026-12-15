module

public import Mathlib.Data.DFinsupp.Module
public import TauCeti.Analysis.Complex.Laurent.Basic
public import EllipticNeighborhoods.HarmonicCoordinates

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series

/-! ## 7. 有理型関数の芽と最高次係数 -/

/-- E の開近傍から E を除いたところでの関数の芽。 -/
abbrev Off (S : Surface d) :=
  Germ (𝓝ˢ (Set.range S.ι) ⊓ 𝓟 (Set.range S.ι)ᶜ) ℂ

def Clears {S : Surface d} (i : Patch S) (m : ℕ) (f : S.M → ℂ) (u : Plane → ℂ) : Prop :=
  AnalyticOnNhd ℂ u (axis i.U) ∧ ∀ z ∈ i.U, ∀ᶠ p in 𝓝 (z, (0 : ℂ)),
    p.2 ≠ 0 → p.2 ^ m * f (i.e.symm p) = u p

/-- 𝒜_m。共通の近傍での関数 f に対し、各局所方程式 t の m 乗で極が消える。 -/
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

abbrev Am (S : Surface d) (m : ℕ) := ↥(poles S m)

def Numerator {S : Surface d} (i : Patch S) {m : ℕ} (a : Am S m) (u : Plane → ℂ) : Prop :=
  ∃ f : S.M → ℂ, (f : Off S) = a.val ∧ Clears i m f u

/-- t = cᵢ v + O(v²) より、最高次係数は (t^k f)|_E / cᵢ^k。 -/
def LeadingOnto (g : BoundaryGerm d) (k : ℕ) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0, ∃ a : Am g.S k, ∀ i : g.Chart,
    ∃ u, Numerator i a u ∧ ∀ z (hz : z ∈ i.U),
      u (z, 0) = (TauCeti.holomorphicGerms.eval z hz (g.c i)) ^ k * σ.val z

/-- S_τ のテータ基底表示。高さ 0 は定数、正次数は直和。 -/
abbrev Sections (d : Data) := ℂ × (Π₀ m : ℕ, Fin (d.n*m) → ℂ)

def Height (d : Data) (m : ℕ) : Set (Sections d) := {s | ∀ k > m, s.2 k = 0}

/-- 双対との評価。有限台なので和は有限。 -/
def pair (ξ : Walls d) (s : Sections d) : ℂ := by
  classical
  exact s.2.sum fun m a ↦ ∑ j, ξ m j * a j

/-! ## 8. 二つの射影を独立に定義する。F は分母 v^m を払った級数。 -/

def onLog (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ coeff k F (Complex.exp (kappa * z))

/-- 標準座標の v^m f ∈ 𝒪(ℂˣ)[[v]]。t^m f = u, v = tR なので B^*F = R^m u。
ℂˣ の外の値を固定して一意性を述べる。 -/
def StandardExpansion (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  hol {0}ᶜ F ∧ (∀ k, coeff k F 0 = 0) ∧
  ∃ B, LocalStandard g Ω h μ B ∧ ∀ i, ∃ u, Numerator i a u ∧
    sameOn i.U ((B i).act (onLog F)) ((B i).R ^ m * jet u)

/-- 各 μ での展開から、μ=0 の定数項、μ=j/k の x^j v^(-k) 係数を取る。 -/
def StandardProjection (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ ∀ μ : ℝ, (∃! F, StandardExpansion g Ω h μ a F) ∧
    ∀ F, StandardExpansion g Ω h μ a F →
      (μ = 0 → s.1 = TauCeti.circleLaurentCoeff (coeff m F) 0 1 0) ∧
      ∀ k, 0 < k → k ≤ m → ∀ j : Fin (d.n*k), μ = (j.val : ℝ) / k →
        s.2 k j = Complex.exp (-kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k)) *
          TauCeti.circleLaurentCoeff (coeff (m-k) F) 0 1 j.val

/-- F = v^m Φ^* f。Φ^*t = vR を用い R^m F = Φ^*(t^m f) を全座標で要求。 -/
def HarmonicExpansion (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  (∀ k, ContDiff ℝ ⊤ (coeff k F)) ∧ ∀ i : g.Chart,
    ∃ (W : Opens d.E) (hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
      (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
      ∃ (u : Plane → ℂ) (T U : Formal g.S W),
        Numerator i a u ∧ Represents i hw Prod.snd T ∧ Represents i hw u U ∧
        let R : Series := PowerSeries.mk fun k ↦ coeff (k+1) (readLocal (p.φ W T))
        sameOn i.U (R ^ m * F) (readLocal (p.φ W U))

def torusMean (d : Data) (f : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (r + s * d.τ)

/-- 射影残差と S_k の全切断の内積が零。正則切断は Tau Ceti の型を直接使う。 -/
def Orthogonal (d : Data) (k : ℕ) (f : ℂ → ℂ) (s : Sections d) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0,
    (torusMean d fun z ↦
      frame d k z * (f z - ∑ j, s.2 k j * (sigma d k j).val z) *
        conj (frame d k z * σ.val z)) = 0

/-- 単位枠で F_{-k} は frame k 倍。η との積分はノルム二乗で割った内積。 -/
def HarmonicProjection (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ (∃! F, HarmonicExpansion g p a F) ∧ ∀ F, HarmonicExpansion g p a F →
    s.1 = torusMean d (coeff m F) ∧
    ∀ k, 0 < k → k ≤ m → Orthogonal d k (coeff (m-k) F) s ∧
      ∀ j : Fin (d.n*k), s.2 k j = torusMean d fun z ↦
        frame d k z * coeff (m-k) F z * eta d k j z

/-- 𝒜 = ⋃ 𝒜_m 上の線形写像を、重なりで一致する線形写像の族で書く。 -/
abbrev Projection (S : Surface d) := ∀ m, Am S m →ₗ[ℂ] Sections d

def Coherent {S : Surface d} (P : Projection S) : Prop :=
  ∀ m n (a : Am S m) (b : Am S n), a.val = b.val → P m a = P n b

/-! ## 9. 補完の h 微分、基底変換と射影の比較 -/

/-- 下半平面の全 u に対し、J を全方向の複素微分で、B の正次数を
Jᵀ (Bσ)₊ = σ₊ で定める。第 1 行は補完前の h を使う。 -/
def ChangeOfBasis (h : Walls d) (H : Walls d → ℂ → Walls d) (u : ℂ)
    (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  (∀ m, B '' Height d m = Height d m) ∧
  ∃ J : Walls d →ₗ[ℂ] Walls d,
    (∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ H (h + t • ξ) u m k) (J ξ m k) 0) ∧
    ∀ s, (B s).1 = s.1 + pair (fun m j ↦ (m : ℂ) * h m j) s / (kappa * (d.τ - u)) ∧
      ∀ ξ, pair (J ξ) (B s) = pair ξ s

def ProjectionResult (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g)
    (h : Walls d) (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  ∃ q P : Projection g.S, Coherent q ∧ Coherent P ∧
    (∀ m a, StandardProjection g Ω h a (q m a) ∧ HarmonicProjection g p a (P m a)) ∧
    (∀ m a, P m a = B (q m a)) ∧
    (∀ m n (a : Am g.S m) (b : Am g.S n), P m a = P n b → a.val = b.val) ∧
    ∀ m, (∀ k, 1 ≤ k → k ≤ m → LeadingOnto g k) →
      Function.Injective (P m) ∧ Set.range (P m) = Height d m

/-- 調和座標の定理を含む。補完を全初期値で求め、同じ h, Ω, Φ を両射影で使う。 -/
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
