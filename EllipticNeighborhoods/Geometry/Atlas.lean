module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import EllipticNeighborhoods.Analysis.NormalFrame
public import EllipticNeighborhoods.Formal.Euler
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.Analysis.Complex.Germ.Algebra
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Basic
public import TauCeti.Analysis.Complex.ThetaLine.Basic

/-! The analytic surface, the normal marking, smooth sections and the adic source. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

/-! ## 1. 楕円曲線、複素曲面、法束の同型と対数形式 -/

structure Data where
  n : ℕ
  hn : 0 < n
  τ : ℂ
  hτ : 0 < τ.im

def kappa : ℂ := 2 * Real.pi * Complex.I

def Data.shift (d : Data) (l : ℤ × ℤ) (z : ℂ) : ℂ :=
  z + l.1 + l.2 * d.τ

/-- 格子移動 (a,b) に対する法座標の乗数。負の b も含む。 -/
def Data.factor (d : Data) (l : ℤ × ℤ) (z : ℂ) : ℂ :=
  TauCeti.thetaFactor d.n d.τ 0 0 l.1 l.2 z

def Data.s (d : Data) (z : ℂ) : ℝ := z.im / d.τ.im

abbrev Data.lattice (d : Data) := (UpperHalfPlane.periodPair ⟨d.τ, d.hτ⟩).lattice

abbrev Data.E (d : Data) := AddAction.orbitRel.Quotient d.lattice ℂ

def Data.proj (d : Data) : ℂ → d.E := Quotient.mk (AddAction.orbitRel d.lattice ℂ)

abbrev Plane := ℂ × ℂ

structure Surface (d : Data) where
  M : Type
  [top : TopologicalSpace M]
  [haus : T2Space M]
  [atlas : ChartedSpace Plane M]
  [analytic : IsManifold 𝓘(ℂ, Plane) ω M]
  ι : TauCeti.SmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Plane) ω d.E M

attribute [instance] Surface.top Surface.haus Surface.atlas Surface.analytic

variable {d : Data}

/-- 境界を t = 0 と書く局所座標すべて。法方向の線形項も体積形式も固定しない。 -/
structure Patch (S : Surface d) where
  U : Opens ℂ
  e : OpenPartialHomeomorph S.M Plane
  chart : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Plane) ω S.M
  src : ∀ z ∈ U, S.ι (d.proj z) ∈ e.source
  axis : ∀ z ∈ U, e (S.ι (d.proj z)) = (z, 0)

def change {S : Surface d} (i j : Patch S) : Plane → Plane :=
  𝓘(ℂ, Plane).extendCoordChange i.e j.e

abbrev Surface.Normal (S : Surface d) (x : d.E) :=
  S.ι.isImmersion.NormalSpace x (by simp)

def axis (U : Opens ℂ) : Set Plane := {p | p.1 ∈ U ∧ p.2 = 0}

abbrev O (U : Opens ℂ) := ↥(TauCeti.holomorphicGerms (axis U))

/-- Taylor 係数と芽の等式を読むときだけ使う正則代表。 -/
def rep {U : Opens ℂ} (f : O U) : Plane → ℂ :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq f).choose

def residue {U : Opens ℂ} (f : O U) (z : ℂ) (hz : z ∈ U) : ℂ :=
  TauCeti.holomorphicGerms.eval (z, 0) (show (z, 0) ∈ axis U from ⟨hz, rfl⟩) f

def jac (F : Plane → Plane) (p : Plane) : ℂ :=
  let u := fderiv ℂ F p (1, 0)
  let v := fderiv ℂ F p (0, 1)
  u.1 * v.2 - u.2 * v.1

/-- 局所式 ρᵢ dlog tᵢ ∧ dzᵢ。単元性と、分母を払った重なりでの芽の等式。 -/
abbrev Volume (S : Surface d) := (i : Patch S) → (O i.U)ˣ

def Glues (S : Surface d) (ρ : Volume S) : Prop :=
  ∀ (i j : Patch S) (l : ℤ × ℤ) (z : ℂ), z ∈ i.U → d.shift l z ∈ j.U →
    ∀ᶠ p in 𝓝 (z, (0 : ℂ)), p.2 * rep (ρ j).val (change i j p) * jac (change i j) p =
      (change i j p).2 * rep (ρ i).val p

/-- §3 の次数 n の楕円境界芽の代表。mark は法空間そのものの同型。
cᵢ は dtᵢ = cᵢ dv という余法束の枠変換。各 cᵢ の正則性は mark の正則性を表す。
K(E) の自明性だけを課し、留数 1 の形式の存在・一意性は結論に残す。 -/
structure BoundaryGerm (d : Data) where
  S : Surface d
  mark : ∀ (x : d.E) (z : ℂ), d.proj z = x → S.Normal x ≃ₗ[ℂ] ℂ
  equivariant : ∀ x z l hz hw v,
    mark x (d.shift l z) hw v = d.factor l z * mark x z hz v
  c : ∀ i : Patch S, ↥(TauCeti.holomorphicGerms (i.U : Set ℂ))
  differential : ∀ (i : Patch S) z (hz : z ∈ i.U) (v : TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z))),
    (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S.ι (d.proj z)) v).2 =
      TauCeti.holomorphicGerms.eval z hz (c i) *
        mark (d.proj z) z rfl (S.ι.isImmersion.normalClass (d.proj z) (by simp) v)
  trivial : ∃ ρ : Volume S, Glues S ρ

abbrev BoundaryGerm.Chart (g : BoundaryGerm d) := Patch g.S

def Normalized (g : BoundaryGerm d) (Ω : Volume g.S) : Prop :=
  Glues g.S Ω ∧ ∀ (i : g.Chart) z (hz : z ∈ i.U), residue (Ω i).val z hz = 1

/-! ## 2. 滑らかな切断の層と境界イデアルによる完備化 -/

/-- N⁻ᵐ の切断を各リフトで読む。各ファイバーでの変換則と、被覆の
任意の開集合 V 上で Tau Ceti の滑らかな関数の層の切断になることを課す。 -/
def smoothLaw (d : Data) (m : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of d.E) (fun x ↦ ∀ z : ℂ, d.proj z = x → ℂ) where
  pred {W} f :=
    (∀ (x : W) z l hz hw, d.factor l z ^ m * f x (d.shift l z) hw = f x z hz) ∧
    ∀ (V : Opens ℂ) (h : Set.MapsTo d.proj (V : Set ℂ) (W : Set d.E)),
      ∃ a : (TauCeti.smoothSheafModule 𝓘(ℝ, ℂ) ℂ ℂ ℂ).obj.obj (Opposite.op V),
        ∀ z : V, (TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V a).val z =
          f ⟨d.proj z, h z.property⟩ z rfl
  res i _ hf := ⟨fun x ↦ hf.1 ⟨x.val, i.le x.property⟩, fun V h ↦ hf.2 V (fun _ hz ↦ i.le (h hz))⟩

/-- 原稿の 𝒞^∞(N⁻ᵐ)。制限は関数の制限、貼り合わせは mathlib の局所述語の層。 -/
def coeffSheaf (d : Data) (m : ℕ) : TopCat.Sheaf (Type) (TopCat.of d.E) :=
  TopCat.subsheafToTypes (smoothLaw d m).sheafify

abbrev SmoothSeries (d : Data) (W : Opens d.E) :=
  (m : ℕ) → (coeffSheaf d m).obj.obj (Opposite.op W)

abbrev Global (d : Data) := SmoothSeries d ⊤

/-- 曲面の構造層の茎と境界イデアル Iₓ = ker(ι*)。 -/
abbrev Stalk (S : Surface d) (x : d.E) :=
  ↥((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Plane) S.M).presheaf.stalk (S.ι x))

def boundaryIdeal (S : Surface d) (x : d.E) : Ideal (Stalk S x) :=
  RingHom.ker (TauCeti.holomorphicStructureSheaf.stalkPrecomp 𝓘(ℂ) d.E S.ι S.ι.contMDiff x)

abbrev Tower (S : Surface d) (x : d.E) := AdicCompletion (boundaryIdeal S x) (Stalk S x)

def cut (S : Surface d) (x : d.E) (m : ℕ) := AdicCompletion.evalₐ (boundaryIdeal S x) m

def underlying (S : Surface d) (x : d.E) :=
  TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Plane) S.M (S.ι x) (𝓝 (S.ι x)) le_rfl

/-- 同一の関数 f の正則芽で m 段目を表す。f の開集合外の値は問わない。 -/
def liftAt (S : Surface d) (m : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of d.E) (Tower S) where
  pred {W} F := ∃ f : S.M → ℂ, ∀ x : W, ∃ a : Stalk S x,
    underlying S x a = (f : Germ (𝓝 (S.ι x)) ℂ) ∧
    cut S x m (F x) = Ideal.Quotient.mk _ a
  res i _ h := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun x ↦ hf ⟨x.val, i.le x.property⟩⟩

/-- 各 m ごとに局所的な持ち上げを求める。全 m に共通の近傍も収束も要求しない。
Tower は点ごとの両立族を保持するための型であり、完備化した層の茎とは同一視しない。 -/
def completeLaw (S : Surface d) :
    TopCat.LocalPredicate (X := TopCat.of d.E) (Tower S) where
  pred F := ∀ m, (liftAt S m).sheafify.pred F
  res i _ h m := (liftAt S m).sheafify.res i _ (h m)
  locality F h m := (liftAt S m).sheafify.locality F fun x ↦ by
    obtain ⟨V, hx, i, hi⟩ := h x
    exact ⟨V, hx, i, hi m⟩

/-- E 上の lim_m ι⁻¹(𝒪_𝒰 / 𝓘^m)。 -/
def completedSheaf (S : Surface d) : TopCat.Sheaf (Type) (TopCat.of d.E) :=
  TopCat.subsheafToTypes (completeLaw S)

/-- 同じ切断を点ごとの演算を持つ複素代数として使う。 -/
def sections (S : Surface d) (W : Opens d.E) : Subalgebra ℂ (∀ x : W, Tower S x) where
  carrier := { F | (completeLaw S).pred F }
  algebraMap_mem' c m := by
    apply TopCat.PrelocalPredicate.sheafifyOf
    refine ⟨fun _ ↦ c, fun x ↦ ⟨algebraMap ℂ _ c, ?_, ?_⟩⟩
    · exact TauCeti.holomorphicStructureSheaf.toFilterGerm_algebraMap_stalk le_rfl c
    · exact AdicCompletion.evalₐ_of _ _ _
  add_mem' {F G} hF hG m := by
    refine TopCat.PrelocalPredicate.sheafify_inductionOn₂' (liftAt S m) (liftAt S m)
      (liftAt S m) (fun u v ↦ u + v) ?_ (hF m) (hG m)
    rintro U V a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, fun x ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf ⟨x, x.property.1⟩
    obtain ⟨v, hv, ev⟩ := hg ⟨x, x.property.2⟩
    exact ⟨u + v, (map_add _ _ _).trans (congrArg₂ (· + ·) hu hv),
      (map_add _ _ _).trans ((congrArg₂ (· + ·) eu ev).trans (map_add _ _ _).symm)⟩
  mul_mem' {F G} hF hG m := by
    refine TopCat.PrelocalPredicate.sheafify_inductionOn₂' (liftAt S m) (liftAt S m)
      (liftAt S m) (fun u v ↦ u * v) ?_ (hF m) (hG m)
    rintro U V a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f * g, fun x ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf ⟨x, x.property.1⟩
    obtain ⟨v, hv, ev⟩ := hg ⟨x, x.property.2⟩
    exact ⟨u * v, (map_mul _ _ _).trans (congrArg₂ (· * ·) hu hv),
      (map_mul _ _ _).trans ((congrArg₂ (· * ·) eu ev).trans (map_mul _ _ _).symm)⟩

abbrev Formal (S : Surface d) (W : Opens d.E) := ↥(sections S W)

def restrict {S : Surface d} {U V : Opens d.E} (h : U ≤ V) (F : Formal S V) : Formal S U :=
  (completedSheaf S).obj.map (CategoryTheory.homOfLE h).op F

/-! ## 3. 調和座標の条件。微分は正則枠 v で行う。 -/

/-- 微分と展開の計算用。局所式は指定した開集合上でのみ比較する。 -/
abbrev Series := PowerSeries (ℂ → ℂ)

def readGlobal (A : Global d) : Series :=
  PowerSeries.mk fun m z ↦ (A m).val ⟨d.proj z, trivial⟩ z rfl

namespace Series

def sameAt (z : ℂ) (F G : Series) : Prop := ∀ m, coeff m F z = coeff m G z

def sameOn (U : Set ℂ) (F G : Series) : Prop := ∀ z ∈ U, sameAt z F G

def hol (U : Set ℂ) (F : Series) : Prop :=
  ∀ m, DifferentiableOn ℂ (coeff m F) U

def jet (f : Plane → ℂ) : Series :=
  PowerSeries.mk fun m z ↦ iteratedDeriv m (fun v ↦ f (z, v)) 0 / m.factorial

def base : Series := C (R := ℂ → ℂ) id

/-- 正則な形式級数を (Z,V) に代入する。V の定数項は零の場合に使う。
高さ m の係数には j+k ≤ m の項だけが寄与する。 -/
def pull (Z V F : Series) : Series :=
  let z₀ := coeff 0 Z
  PowerSeries.mk fun m z ↦
    ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      iteratedDeriv k (coeff j F) (z₀ z) / k.factorial *
        coeff m ((Z - C z₀)^k * V^j) z

def D (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m ↦ normalD d.τ (coeff m F)

def nabla (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ TauCeti.wirtingerDeriv (coeff m F) z 1 -
    TauCeti.thetaConnectionForm d.n d.τ z * m * coeff m F z

end Series

end EllipticNeighborhoods
