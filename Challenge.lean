module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Data.DFinsupp.Module
public import TauCeti.Analysis.Complex.Laurent.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections

/-!
# 調和座標、標準射影と調和射影

二つの定理の入力は周期・次数と、法束の同一視を備えた楕円曲線の近傍の芽である。
局所座標は曲面の最大解析アトラスからすべて取る。t は局所方程式、
v は指定した法束 N の正則枠でのファイバー座標。両者の一次係数は区別する。
-/

@[expose] public section
noncomputable section

namespace Challenge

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

/-- 次数 n の楕円境界芽の代表。mark は法空間そのものの同型。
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

/-- 𝒞^∞(N⁻ᵐ)。制限は関数の制限、貼り合わせは mathlib の局所述語の層。 -/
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

def euler {R : Type*} [CommSemiring R] (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f

def normalD (τ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(τ - conj τ) * TauCeti.conjWirtingerDeriv f z 1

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

open Series

def kernelOp (d : Data) (A F : Series) : Series :=
  D d F + euler A * nabla d F

/-- W ⊆ E の全逆像。各リフトで滑らかな切断を正則枠 v で読む。 -/
def lifts (d : Data) (W : Opens d.E) : Opens ℂ :=
  ⟨d.proj ⁻¹' (W : Set d.E), W.isOpen.preimage (show Continuous d.proj from continuous_quotient_mk')⟩

abbrev Local (d : Data) (W : Opens d.E) := PowerSeries (lifts d W → ℂ)

def readSection {W : Opens d.E} (a : SmoothSeries d W) : Local d W :=
  PowerSeries.mk fun m z ↦ (a m).val ⟨d.proj z, z.property⟩ z rfl

/-- 微分の際に限って開集合の外を零で延長する。 -/
def readLocal {W : Opens d.E} (F : Local d W) : Series := by
  classical
  exact PowerSeries.mk fun m z ↦ if h : z ∈ lifts d W then coeff m F ⟨z, h⟩ else 0

def InKernel (A : Global d) {W : Opens d.E} (F : Local d W) : Prop :=
  (∃ a : SmoothSeries d W, readSection a = F) ∧
  sameOn (lifts d W) (kernelOp d (readGlobal A) (readLocal F)) 0

structure Candidate (g : BoundaryGerm d) where
  A : Global d
  φ : ∀ W : Opens d.E, Formal g.S W →ₐ[ℂ] Local d W

/-- 全開集合の全切断について、完備化した層の制限との可換性を要求する。 -/
def Compatible (g : BoundaryGerm d) (p : Candidate g) : Prop :=
  ∀ (U V : Opens d.E) (h : U ≤ V) (F : Formal g.S V),
    sameOn (lifts d U) (readLocal (p.φ U (restrict h F))) (readLocal (p.φ V F))

/-- 核への全単射、両方向の濾過、境界での恒等性。余法束の条件は下の OnChart。 -/
structure IsLocalIso (g : BoundaryGerm d) (p : Candidate g) (W : Opens d.E) : Prop where
  inj : Function.Injective (p.φ W)
  image : Set.range (p.φ W) = {F | InKernel p.A F}
  filtered : ∀ m (F : Formal g.S W),
    (∀ x : W, cut g.S x m (F.val x) = 0) ↔ ∀ k < m, coeff k (p.φ W F) = 0
  boundary : ∀ (F : Formal g.S W) (z : lifts d W) (a : Stalk g.S (d.proj z)),
    cut g.S (d.proj z) 1 (F.val ⟨d.proj z, z.property⟩) = Ideal.Quotient.mk _ a →
      coeff 0 (p.φ W F) z = TauCeti.holomorphicStructureSheaf.eval 𝓘(ℂ, Plane) g.S.M (g.S.ι (d.proj z)) a

/-- F はチャート上の正則関数 f の完備化。 -/
def Represents {S : Surface d} (i : Patch S) {W : Opens d.E}
    (h : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)) (f : Plane → ℂ) (F : Formal S W) : Prop :=
  ∀ z (hz : z ∈ i.U), ∃ a : Stalk S (d.proj z),
    underlying S (d.proj z) a = ((f ∘ i.e : S.M → ℂ) : Germ (𝓝 (S.ι (d.proj z))) ℂ) ∧
    F.val ⟨d.proj z, h hz⟩ = AdicCompletion.of _ _ a

/-- R dlog(vR) と dZ を (ω,dζ,λ) で表示し、外積の三成分を比較する。
ω ∧ dζ + dA ∧ λ の成分は (1, LA, ∇A)。分母を払うため両辺に R を掛ける。 -/
def PreservesForm (d : Data) (A Z R u : Series) (U : Set ℂ) : Prop :=
  let l := R + euler R
  let z := nabla d R - C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w) * R
  let b := -D d R
  let LZ := euler Z
  let Zz := nabla d Z
  let Zb := -D d Z
  sameOn U (u * (l * Zz - z * LZ)) R ∧
  sameOn U (u * (l * Zb - b * LZ)) (R * euler A) ∧
  sameOn U (u * (z * Zb - b * Zz)) (R * nabla d A)

/-- z,t,ρ の像を実際の層射で取る。t の像 vR の一次係数が cᵢ であることと
ρ dlog t ∧ dz の引き戻しを、各座標片で検査する。 -/
def OnChart (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g) (i : g.Chart) : Prop :=
  ∃ (W : Opens d.E) (h : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
    (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
    ∃ Z T u : Formal g.S W, Represents i h Prod.fst Z ∧ Represents i h Prod.snd T ∧
      Represents i h (rep (Ω i).val) u ∧
      let F := readLocal (p.φ W T)
      let R : Series := PowerSeries.mk fun m ↦ coeff (m+1) F
      (∀ z (hz : z ∈ i.U), coeff 1 F z = TauCeti.holomorphicGerms.eval z hz (g.c i)) ∧
      PreservesForm d (readGlobal p.A) (readLocal (p.φ W Z)) R (readLocal (p.φ W u)) i.U

/-- 一意性はこの条件だけで判定する。壁の係数や補完解を参照しない。 -/
structure IsHarmonic (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g) : Prop where
  positive : coeff 0 (readGlobal p.A) = 0
  harmonic : nabla d (readGlobal p.A) = 0
  compatible : Compatible g p
  iso : ∀ W, IsLocalIso g p W
  form : ∀ i, OnChart g Ω p i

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

/-! ## 5. 補完とテータ係数 -/

/-- Tau Ceti の基底の j 番目の Fourier 係数は 1。ここでは q^(j²/(2nm))。 -/
def sigma (d : Data) (m : ℕ) (j : Fin (d.n*m)) : TauCeti.thetaSections (d.n*m) d.τ 0 0 :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m)) •
    TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0 j

/-- テータ切断の積行列。積を Tau Ceti の基底に展開し、出力側の規格化を戻す。 -/
def productCoeff (d : Data) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k : Fin (d.n*(a+b))) : ℂ :=
  let f := sigma d a i
  let g := sigma d b j
  let fg : TauCeti.thetaSections (d.n*(a+b)) d.τ 0 0 :=
    ⟨fun z ↦ f.val z * g.val z, by
      simpa only [Nat.mul_add, add_zero] using TauCeti.mul_mem_thetaSections f.property g.property⟩
  let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) d.hτ 0 0
  B.repr fg k / Complex.exp (kappa * d.τ * (k.val : ℂ)^2 / (2 * d.n * ((a : ℂ) + b)))

/-- M*(u) は周期 conj u での切断の積行列を複素共役して得る。 -/
def anomaly (d : Data) (u : ℂ) (ξ : Walls d) (m : ℕ) (k : Fin (d.n*m)) : ℂ :=
  if hu : u.im < 0 then
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    let Y := (d.τ - u) / (2 * Complex.I)
    let rootY := Complex.exp (Complex.log Y / 2)
    (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * Complex.I * Y * rootY) *
      ∑ a : Fin m,
        let b := m-a.val
        let r : Fin (d.n*(a.val+b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin (d.n*a.val), ∑ j : Fin (d.n*b),
            conj (productCoeff e a.val b i j r) * ξ a.val i * ξ b j
  else 0

/-- 下半平面の外では等号のために零延長する。anomaly の a=0 は空和。
方程式は下半平面全体で、初期条件は Im u → −∞ のフィルターで課す。 -/
structure IsCompletion (h : Walls d) (H : ℂ → Walls d) : Prop where
  outside : ∀ u, 0 ≤ u.im → H u = 0
  equation : ∀ m k u, u.im < 0 →
    HasDerivAt (fun w ↦ H w m k) (anomaly d u (H u) m k) u
  initial : ∀ m k, Tendsto (fun u ↦ H u m k)
    (comap (fun u : ℂ ↦ u.im) atBot) (𝓝 (h m k))

/-- w^m = frame d m z * v^m。 -/
def frame (d : Data) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (kappa / 2 * d.n * m * d.τ * (d.s z : ℂ)^2)

def eta (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) : ℂ :=
  (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) *
    conj (frame d m z * (sigma d m j).val z)

/-- 正則枠 v での公式。w からの変換を明示する。 -/
def thetaPotential (ξ : Walls d) : Series :=
  PowerSeries.mk fun m z ↦ -kappa⁻¹ * frame d m z *
    ∑ j : Fin (d.n*m), ξ m j * eta d m j z

def HasFormula (A : Series) (h : Walls d) : Prop :=
  ∃ H : ℂ → Walls d, IsCompletion h H ∧
    (∀ H', IsCompletion h H' → H' = H) ∧ A = thetaPotential (H (conj d.τ))

/-! ## 6. 局所表示と近傍上の幾何学的データの比較 -/

/-- 近傍そのものを覆う座標で K(E) の自明化を与える。各 V i は座標像内。
全重なりで一致し、境界以外に極も零点もない。 -/
def OnNeighborhood (S : Surface d) (ρ : Volume S) : Prop :=
  ∃ V : Patch S → Opens Plane,
    (∀ i, axis i.U ⊆ V i ∧ (V i : Set Plane) ⊆ i.e.target ∧
      AnalyticOnNhd ℂ (rep (ρ i).val) (V i) ∧
      ∀ p ∈ V i, rep (ρ i).val p ≠ 0 ∧
        (p.2 = 0 ↔ i.e.symm p ∈ Set.range S.ι)) ∧
    (∀ x, ∃ i : Patch S, S.ι x ∈ i.e.source ∧ i.e (S.ι x) ∈ V i) ∧
    ∀ (i j : Patch S) p, p ∈ V i → i.e.symm p ∈ j.e.source → change i j p ∈ V j →
      p.2 * rep (ρ j).val (change i j p) * jac (change i j) p =
        (change i j p).2 * rep (ρ i).val p

abbrev Marking (S : Surface d) :=
  ∀ (x : d.E) (z : ℂ), d.proj z = x → S.Normal x ≃ₗ[ℂ] ℂ

/-- 逆座標の法方向ベクトルを標識で読んだ関数が正則。 -/
def HolMark (S : Surface d) (b : Marking S) : Prop :=
  (∀ x z l hz hw v, b x (d.shift l z) hw v = d.factor l z * b x z hz v) ∧
  ∀ i : Patch S, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f i.U ∧ ∀ z ∈ i.U,
    ∀ h : i.e.symm (z, 0) = S.ι (d.proj z),
      f z = b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp)
        (h ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e.symm (z, 0) (0, 1) :
          TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z))))

/-- 全曲面を量化。座標や BoundaryGerm の証人を入力にしない。 -/
def GermComparison (S : Surface d) : Prop :=
  (∀ z : ℂ, ∃ i : Patch S, z ∈ i.U) ∧
  (∀ ρ, Glues S ρ ↔ OnNeighborhood S ρ) ∧
  ∀ b : Marking S, (HolMark S b ∧ ∃ ρ, OnNeighborhood S ρ) ↔
    ∃ g : BoundaryGerm d, ∃ e : g.S = S, e ▸ g.mark = b

abbrev JetAt (S : Surface d) (x : d.E) (m : ℕ) :=
  Stalk S x ⧸ (boundaryIdeal S x ^ m)

/-- i⁻¹(𝒪/𝓘^m) の切断。商層なので各点の近傍で曲面の構造層から持ち上がる。 -/
def QuotientSection (S : Surface d) (W : Opens d.E) (m : ℕ)
    (a : ∀ x : W, JetAt S x m) : Prop :=
  let OX := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Plane) S.M).presheaf
  ∀ x : W, ∃ U : Opens S.M, S.ι x ∈ U ∧ ∃ f : OX.obj (Opposite.op U),
    ∀ (y : W) (hy : S.ι y ∈ U),
      a y = Ideal.Quotient.mk _ (CategoryTheory.ConcreteCategory.hom (OX.germ U _ hy) f)

/-- 全開集合上で有限段の自然な射影が逆極限を与える。 -/
def CompletionLimit (S : Surface d) : Prop :=
  ∀ W : Opens d.E,
    (∀ (F : Formal S W) m, QuotientSection S W m fun x ↦ cut S x m (F.val x)) ∧
    (∀ (F : Formal S W) m n (h : m ≤ n) (x : W),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := boundaryIdeal S x) h)
        (cut S x n (F.val x)) = cut S x m (F.val x)) ∧
    ∀ a : ∀ m, ∀ x : W, JetAt S x m, (∀ m, QuotientSection S W m (a m)) →
      (∀ m n (h : m ≤ n) (x : W),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := boundaryIdeal S x) h) (a n x) = a m x) →
      ∃! F : Formal S W, ∀ m (x : W), cut S x m (F.val x) = a m x

/-- 実際の連結被覆。複素構造は局所同相 π から引き戻す。境界は ℂ/ℤ。 -/
structure CylinderCover (S : Surface d) where
  V : Opens S.M
  Y : Type
  [top : TopologicalSpace Y]
  [connected : ConnectedSpace Y]
  π : Y → V
  covering : IsCoveringMap π
  lift : ℂ → Y
  continuous : Continuous lift
  over : ∀ z, (π (lift z)).val = S.ι (d.proj z)
  fiber : ∀ z w, lift z = lift w ↔ ∃ a : ℤ, w = z + a
  full : ∀ y, (π y).val ∈ Set.range S.ι → ∃ z, lift z = y
  deck : Y ≃ₜ Y
  over_id : ∀ y, π (deck y) = π y
  shift : ∀ z, deck (lift z) = lift (z + d.τ)

attribute [instance] CylinderCover.top CylinderCover.connected

/-- 被覆上の Γ(lim 𝒪/𝓘^m)。局所同相によって茎を下の曲面の茎で読む。 -/
def CoverSection {S : Surface d} (Cyl : CylinderCover S)
    (F : ∀ z, Tower S (d.proj z)) : Prop :=
  (∀ z w, Cyl.lift z = Cyl.lift w → HEq (F z) (F w)) ∧
  ∀ m z, ∃ f : S.M → ℂ, ∀ᶠ w in 𝓝 z, ∃ a : Stalk S (d.proj w),
    underlying S _ a = (f : Germ (𝓝 (S.ι (d.proj w))) ℂ) ∧
      cut S _ m (F w) = Ideal.Quotient.mk _ a

/-- Taylor 切断を実際に I^m を法として比較する。 -/
def Reads {S : Surface d} (i : Patch S) (F : ∀ z, Tower S (d.proj z)) (L : Series) : Prop :=
  ∀ z ∈ i.U, ∀ m, ∃ a : Stalk S (d.proj z),
    underlying S _ a =
      ((fun y ↦ ∑ k ∈ Finset.range m, coeff k L (i.e y).1 * (i.e y).2 ^ k) :
        Germ (𝓝 (S.ι (d.proj z))) ℂ) ∧ cut S _ m (F z) = Ideal.Quotient.mk _ a

def expBase : Series := C (fun z ↦ Complex.exp (kappa * z))

/-- x,v は被覆上の大域切断。deck による引き戻しを、各座標で壁積と比較する。 -/
def GlobalStandard (g : BoundaryGerm d) (Ω : Volume g.S) (Cyl : CylinderCover g.S)
    (h : Walls d) (μ : ℝ) (B : g.Chart → ChartMap) : Prop :=
  Adapted g Ω B ∧ ∃ x v : ∀ z, Tower g.S (d.proj z),
    CoverSection Cyl x ∧ CoverSection Cyl v ∧
    (∀ i, Reads i x ((B i).act expBase) ∧ Reads i v (X * (B i).R)) ∧
    ∀ M : ℕ, ∃ ss : List ℚ, IsSlopeList d μ M ss ∧
      ∀ (i j : g.Chart) z w, z ∈ i.U → Cyl.lift w = Cyl.deck (Cyl.lift z) →
        w ∈ j.U →
        ∀ F ∈ ({expBase, X} : Set Series),
          agreesThrough M z (alongTransition (change i j) ((B j).act F))
            ((B i).act (standardStep h ss F))

def SameCharts (g : BoundaryGerm d) (B B' : g.Chart → ChartMap) : Prop :=
  ∀ i, sameOn i.U (B i).Z (B' i).Z ∧ sameOn i.U (B i).R (B' i).R

def CoverComparison (g : BoundaryGerm d) (Ω : Volume g.S) : Prop :=
  Nonempty (CylinderCover g.S) ∧
  ∀ (Cyl : CylinderCover g.S) (μ : ℝ) (h : Walls d),
    (∀ B, LocalStandard g Ω h μ B ↔ GlobalStandard g Ω Cyl h μ B) ∧
    ∀ B B', GlobalStandard g Ω Cyl h μ B → GlobalStandard g Ω Cyl h μ B' → SameCharts g B B'

/-- 境界と標識を保つ開埋め込み。 -/
structure Shrinking (r g : BoundaryGerm d) where
  j : r.S.M → g.S.M
  embedding : Topology.IsOpenEmbedding j
  analytic : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j
  fixes : ∀ x, j (r.S.ι x) = g.S.ι x
  marked : ∀ x z hz v, r.mark x z hz (r.S.ι.isImmersion.normalClass x (by simp) v) =
    g.mark x z hz (g.S.ι.isImmersion.normalClass x (by simp)
      (fixes x ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j (r.S.ι x) v :
        TangentSpace 𝓘(ℂ, Plane) (g.S.ι x)))

def ShrinkInvariant (r g : BoundaryGerm d) (j : Shrinking r g) : Prop :=
  ∃ R : ∀ W, Formal g.S W ≃ₐ[ℂ] Formal r.S W,
    (∀ U V (i : U ≤ V) F, R U (restrict i F) = restrict i (R V F)) ∧
    (∀ W (F : Formal g.S W) (x : W) m (a : Stalk g.S x) (f : g.S.M → ℂ),
      underlying g.S x a = (f : Germ (𝓝 (g.S.ι x)) ℂ) →
      cut g.S x m (F.val x) = Ideal.Quotient.mk _ a →
      ∃ b : Stalk r.S x, underlying r.S x b = ((f ∘ j.j) : Germ (𝓝 (r.S.ι x)) ℂ) ∧
        cut r.S x m ((R W F).val x) = Ideal.Quotient.mk _ b) ∧
    ∀ Ω Ω', Normalized g Ω → Normalized r Ω' →
      (∀ h μ, Presents g Ω h μ ↔ Presents r Ω' h μ) ∧
      ∀ p p', IsHarmonic g Ω p → IsHarmonic r Ω' p' →
        p.A = p'.A ∧ ∀ W F, p.φ W F = p'.φ W (R W F)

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

/-! ## 10. 調和座標の存在・一意性と射影の比較 -/

/-- 被覆、正規化、調和座標の存在と一意性、標準形、補完と明示公式をすべて証明する。 -/
def CoordinateExistenceUniqueness : Prop :=
  ∀ (d : Data) (g : BoundaryGerm d),
    (∀ z : ℂ, ∃ i : g.Chart, z ∈ i.U) ∧
    ∃ Ω : Volume g.S, Normalized g Ω ∧ (∀ Ω', Normalized g Ω' → Ω' = Ω) ∧
    ∃ p : Candidate g, IsHarmonic g Ω p ∧ (∀ r, IsHarmonic g Ω r → r = p) ∧
    ∃ h : Walls d, NormalWalls g Ω h ∧ HasFormula (readGlobal p.A) h

def NeighborhoodComparison : Prop :=
  (∀ (d : Data) (S : Surface d), GermComparison S ∧ CompletionLimit S) ∧
  (∀ (d : Data) (g : BoundaryGerm d) Ω, Normalized g Ω → CoverComparison g Ω) ∧
  ∀ (d : Data) (r g : BoundaryGerm d) (j : Shrinking r g), ShrinkInvariant r g j

def HarmonicCoordinatesTheorem : Prop := NeighborhoodComparison ∧ CoordinateExistenceUniqueness

/-- 調和座標の定理を含む。補完を全初期値で求め、同じ h, Ω, Φ を両射影で使う。 -/
def ProjectionComparisonTheorem : Prop :=
  HarmonicCoordinatesTheorem ∧ ∀ d : Data, ∃ H : Walls d → ℂ → Walls d,
    (∀ h, IsCompletion h (H h) ∧ ∀ F, IsCompletion h F → F = H h) ∧
    (∀ h (u : ℂ), u.im < 0 → ∃! B, ChangeOfBasis h H u B) ∧
    ∀ g : BoundaryGerm d, ∃ Ω p h B,
      Normalized g Ω ∧ IsHarmonic g Ω p ∧ NormalWalls g Ω h ∧
      readGlobal p.A = thetaPotential (H h (conj d.τ)) ∧
      ChangeOfBasis h H (conj d.τ) B ∧ ProjectionResult g Ω p h B

/-! ## Palomar statements -/

/-- Completion and harmonic coordinates. A marked elliptic neighborhood admits
a unique normalized logarithmic volume form and a unique harmonic pair. The
potential is obtained by completing its cut-independent wall coefficients. -/
theorem harmonicCoordinates_full : HarmonicCoordinatesTheorem := by
  sorry

/-- Standard and harmonic projections. The derivative of completion and the
weighted wall coefficients determine their change of basis. Injectivity is
unconditional. Surjectivity through each degree requires leading-term lifts. -/
theorem harmonicProjection_full : ProjectionComparisonTheorem := by
  sorry

end Challenge
