module

public import EllipticNeighborhoods.Geometry.Harmonic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series

/-! ## 4. 標準座標と壁の順序積 -/

/-- 標準形のための形式座標。標準座標の局所表示は Z と t * R。 -/
structure ChartMap where
  Z : Series
  R : Series

def ChartMap.act (p : ChartMap) : Series → Series := Series.pull p.Z (X * p.R)

/-- 解析的遷移 F による正則な局所切断 G の引き戻し。 -/
def alongTransition (F : Plane → Plane) (G : Series) : Series :=
  pull (jet (fun w ↦ (F w).1)) (jet (fun w ↦ (F w).2)) G

/-- 高さ 0 の添字型は空。 -/
abbrev Walls (d : Data) := (m : ℕ) → Fin (d.n * m) → ℂ

def Walls.entry (h : Walls d) (m : ℕ) (p : ℤ) : ℂ :=
  if e : (p % (↑(d.n * m) : ℤ)).toNat < d.n * m then
    h m ⟨_, e⟩
  else 0

def dz (F : Series) : Series := PowerSeries.mk fun m ↦ deriv (coeff m F)

/-- x ∂x = (2πi)⁻¹ ∂ζ。ここで x = exp(2πiζ)。 -/
def bracket (H F : Series) : Series :=
  C (fun _ ↦ kappa⁻¹) * (euler H * dz F - dz H * euler F)

def wall (h : Walls d) (s : ℚ) : Series :=
  PowerSeries.mk fun m z ↦
    let p : ℤ := ⌊s * m⌋
    if 0 < m ∧ (p : ℚ) = s * m then
      h.entry m p * Complex.exp (-kappa *
        (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
    else 0

/-- 正次数の Hamilton 関数なので m 次の係数には k ≤ m の項のみが寄与する。 -/
def wallFlow (h : Walls d) (s : ℚ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ ∑ k ∈ Finset.range (m+1),
    coeff m ((bracket (wall h s))^[k] F) z / k.factorial

def IsSlopeList (d : Data) (μ : ℝ) (M : ℕ) (ss : List ℚ) : Prop :=
  ss.Pairwise (· < ·) ∧ ∀ s : ℚ, s ∈ ss ↔
    μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

/-- 線形デッキ変換の引き戻しの後に壁を作用させる。右畳み込みで最小傾きが最も外側。 -/
def standardStep (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) (PowerSeries.mk fun m z ↦
    d.factor (0, 1) z ^ m * coeff m F (z + d.τ))

/-- B は (z,t) から標準座標 (Z,tR) への形式変換。R₀ cᵢ = 1 で標識を合わせる。 -/
def Adapted (g : BoundaryGerm d) (Ω : Volume g.S) (B : g.Chart → ChartMap) : Prop :=
  ∀ i, let p := B i
       let U := i.U
       hol U p.Z ∧ hol U p.R ∧
         (∀ z (hz : z ∈ i.U), coeff 0 p.Z z = z ∧
           coeff 0 p.R z * TauCeti.holomorphicGerms.eval z hz (g.c i) = 1) ∧
         sameOn U ((p.R + euler p.R) * dz p.Z - dz p.R * euler p.Z)
           (p.R * jet (rep (Ω i).val))

def agreesThrough (M : ℕ) (z : ℂ) (F G : Series) : Prop :=
  ∀ m ≤ M, coeff m F z = coeff m G z

/-- τ 方向は非負回の移動で検査する。逆方向は i,j を入れ替えた条件に含まれる。
一つの B を全打ち切り次数に用いる。整数方向の平行移動は周期的な壁の流と可換。 -/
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

def Presents (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ) : Prop :=
  ∃ B, LocalStandard g Ω h μ B

/-- すべての切断点で同じ h が標準表示を与え、その列が一意である。 -/
def NormalWalls (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) : Prop :=
  ∀ μ : ℝ, Presents g Ω h μ ∧ ∀ h', Presents g Ω h' μ → h' = h

end EllipticNeighborhoods
