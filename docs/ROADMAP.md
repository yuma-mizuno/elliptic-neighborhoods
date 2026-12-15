# 調和座標と射影の比較

[入口](../README.md) · [既存 API](LIBRARIES.md) · [幾何と形式代数](GEOMETRY.md) · [解析と輸送](TRANSPORT.md)

## 1. 二つの定理

$n\ge1$、$\tau\in\mathbb C$、$y=\operatorname{Im}\tau>0$ とする。$E_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$、$x=e^{2\pi i\zeta}$、$q^\alpha=\exp(2\pi i\tau\alpha)$。$N$ は $\zeta\mapsto\zeta+1$ で自明、$\zeta\mapsto\zeta+\tau$ でファイバー座標が $v\mapsto q^{-n/2}x^{-n}v$ と変換する線束。入力はこの $E_\tau$ を滑らかな因子として含む複素曲面の近傍、指定した法束同型、近傍での $K_{\mathcal U}(E)$ の自明性である。近傍の代表について証明し、縮小による移送を示せば芽に降りる。

$\mathcal I$ は境界イデアル、$i$ は境界の包含。Lean の `completedSheaf` と `SmoothSeries` で表す二つの層は
$$
\widehat{\mathcal O}=\varprojlim_{M\ge0}i^{-1}(\mathcal O_{\mathcal U}/\mathcal I^{M+1}),
\qquad \mathcal S=\prod_{\ell\ge0}\mathcal C^\infty(N^{-\ell}).
$$
いずれも $E_\tau$ 上に置く。$F^m$ を $m$ 次未満が消える濾過とする。

### 補完と調和座標

留数を $d\zeta$ に正規化した対数体積形式 $\Omega$ は一意に存在する。$\nabla$ はテータ計量の Chern 接続、$D=-(\tau-\bar\tau)\nabla_{\bar\zeta}$、$L$ は次数 $\ell$ の係数に $\ell$ を掛ける作用素とする。

被覆上で $\zeta=r+s\tau$（$r,s\in\mathbb R$）と書き、$w=\exp(\pi i n\tau s^2)v$、$\omega=d\log w+2\pi i n s\,dr$、$\lambda=d\bar\zeta/(\tau-\bar\tau)$ と置く。大域切断 $A\in F^1\mathcal S(E_\tau)$ と、全開集合に自然な写像 $\phi:\widehat{\mathcal O}\to\mathcal S$ の組に次の条件を課す。

1. $\nabla_\zeta A=0$。$K_A=D+(LA)\nabla_\zeta$ として、$\phi$ は完備濾過 $\mathbb C$ 代数の層の同型 $\widehat{\mathcal O}\simeq\ker K_A$ を与える。各開集合で単射、像が核と一致し、逆も濾過を保つ。
2. $\operatorname{gr}^0$ で正則関数の自然な包含、$\operatorname{gr}^1$ で指定した余法束の包含になる。標的を核に取ればそれぞれ恒等。
3. $\phi\Omega=\omega\wedge d\zeta+dA\wedge\lambda$。定義域を局所対数形式に延長し、**全成分**を比較する。

この条件を満たす組 $(A,\phi)$ は一意に存在する。標準形の壁係数の列 $h$ は切断点に依存しない。$\operatorname{Im}u\to-\infty$ で $h$ に収束する[正則アノマリー方程式](../Challenge.lean#L455-L478)の下半平面上の一意解を $H(h,u)$ とし、$\widehat h=H(h,\bar\tau)$ と置く。[単位枠の座標 $w$ と双対テータ係数 $\eta_{m,j}$](../Challenge.lean#L480-L491) を用いると、

$$
[A]_{w^m}=-\frac1{2\pi i}\sum_{j\bmod nm}\widehat h_{m,j}\eta_{m,j}\quad(m>0)
$$

が成り立つ。

### 標準射影と調和射影

$E_\tau$ に沿う極の位数が $m$ 以下の有理型関数の芽の空間を $\mathcal A_m$ とし、$S_k=H^0(E_\tau,N^{\otimes k})$、$S_{\le m}=\bigoplus_{k=0}^m S_k$ と置く。[標準射影](../Challenge.lean#L703) $p$ と [調和射影](../Challenge.lean#L734) $P$ は $\mathcal A_m$ から $S_{\le m}$ への線形写像で、極の位数の上限を上げても両立する。

補完の初期値に関する微分を次数 $m$ まで取って $J=d_h H(h,\bar\tau)$ とする。$s=(s_0,\ldots,s_m)$ の正次数部分を $s_+$ と書くと、$P=B\circ p$ であり、濾過を保つ線形同型 $B$ は

$$
(Bs)_+=(J^{\mathsf T})^{-1}s_+,\qquad
(Bs)_0=s_0+\frac{\sum_{k=1}^m k\,h_k(s_k)}{2\pi i(\tau-\bar\tau)}
$$

で与えられる。$P$ は常に単射である。各 $1\le k\le m$ で[最高次係数の写像](../Challenge.lean#L674) $\mathcal A_k\to S_k$ が全射ならば、$P:\mathcal A_m\to S_{\le m}$ は同型である。[比較の証明](PROJECTION.md)を参照。

## 2. Lean の公開面

二つの命題は [Challenge.lean](../Challenge.lean) だけで読める。末尾の二つの `sorry` は Palomar の比較用である。[Solution.lean](../Solution.lean) は定義部分だけを収めた [Statements.lean](../Statements.lean) を読み、別の名前空間で構成した証明をこの定義に移す。比較する宣言は [comparator.json](../comparator.json)、出典と証明範囲は [formalization.yaml](../formalization.yaml) に記載した。

```lean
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
```

[HarmonicCoordinatesTheorem.lean](../EllipticNeighborhoods/HarmonicCoordinatesTheorem.lean) の `harmonicCoordinates_full` は [harmonicCoordinatesTheorem_iff](../EllipticNeighborhoods/HarmonicCoordinates.lean) を用い、幾何的比較、構成、一意性を結合する。[ProjectionComparisonTheorem.lean](../EllipticNeighborhoods/ProjectionComparisonTheorem.lean) の `harmonicProjection_full` は比較等式を証明して [projectionComparison_of_identity](../EllipticNeighborhoods/Projection/Assembly.lean) に渡す。[Solution.lean](../Solution.lean) が両方を独立な出題側に移す。いずれの最終定理にも未供給の引数はない。

|証明側のファイル|既に固定した型と、別途示すこと|
|---|---|
|[Geometry/Atlas](../EllipticNeighborhoods/Geometry/Atlas.lean)|`Surface`、`Patch`、`BoundaryGerm`、`coeffSheaf`、`completedSheaf`、`Formal`、`Series.pull`。G1 で全点の局所座標、完備化と正則係数の級数表示の比較、近傍の縮小との整合を示す|
|[Geometry/Harmonic](../EllipticNeighborhoods/Geometry/Harmonic.lean)|`p.φ W` は `Formal g.S W` から全逆像上の係数級数への複素代数準同型。`IsLocalIso.image` が滑らかな切断と核への全射を含む。`Compatible` は任意の開集合の包含について層の制限との可換性を要求する。G1b の `pull_ext` で座標代入による記述を証明する|
|[Walls/Standard](../EllipticNeighborhoods/Walls/Standard.lean)|`Walls d := (m : ℕ) → Fin (d.n * m) → ℂ`。高さ 0 の添字型は空。`Walls.entry` は負の整数も剰余で読む。`Presents` と `NormalWalls` に列の存在、切断点独立性、各切断点での列の一意性を与える|
|[Completion/Equation](../EllipticNeighborhoods/Completion/Equation.lean)|`IsCompletion` の `outside` は下半平面外を零に固定する規約。`sigma` と `productCoeff` は Tau Ceti のテータ基底と切断の積を使う。`HasFormula` は補完解の存在と一意性、正則枠での公式を要求する。`ProductFormula` は計算用の別補題の目標|

**入力と証明義務。** `BoundaryGerm.mark` は各リフトで法空間を複素直線に移す。`equivariant` は格子移動に関する整合性。`c` と `differential` はその正則性を各局所方程式の微分で書く。`trivial` は `Glues` を満たす単元の族が存在するという $K(E)$ の自明性。被覆性、各 $c_i$ の非消滅、留数の定数性、大域適合座標、標準形、補完解、調和座標を入力に含めない。`Normalized g Ω` の存在と一意性は証明する。

**層の読み方。** `coeffSheaf` と `completedSheaf` は $E_\tau$ 上の型の層。`SmoothSeries d W` は各次数の切断の直積。`sections S W` は `completedSheaf` の同じ切断に点ごとの演算を入れた部分代数。`restrict` はこの層の制限そのものを使う。`IsLocalIso.filtered` で $m$ 段目の像が全点で零であることと、像の次数 $<m$ の係数が零であることを同値にする。[Limit.lean](../EllipticNeighborhoods/Geometry/Limit.lean) は各開集合で構造層からの有限段の局所持ち上げ、射影の両立性、両立族の一意復元を証明済み。座標での級数表示と近傍の縮小は別に示す。

### 実装と証明の対応

公開定理の検査は [Checks/Axioms.lean](../Checks/Axioms.lean)、出題側への移送は [Solution.lean](../Solution.lean) に置く。下表には当初の実装案も含む。

- F0–F2、G0–G1c、G5 の主要定理を証明した。とくに [harmonicRigidity](../EllipticNeighborhoods/Geometry/Uniqueness.lean) は任意の二候補を比較する。法座標の一致は体積形式の第 1 成分の差から従う。
- G2 では [BaseLift.lift_next](../EllipticNeighborhoods/Geometry/BaseLift.lean) が整数移動の貼り合わせを一段延長する。[formalAdapted](../EllipticNeighborhoods/Geometry/Adapted.lean) は底座標を先に選び、法座標の各係数を対数形式から決めて全次数で貼り合わせる。G3 の [split_degree_periodic](../EllipticNeighborhoods/Walls/PeriodicDifference.lean) は周期整関数から壁係数と補正を一意に取り出す。
- A0–A3 では `productFormula`、`existsUnique_solution`、`fields_pde`、H0 では `flat` が得られた。H1 の [transport_unique](../EllipticNeighborhoods/Hamilton/Transport.lean) は正次数の Hamilton 関数に対する係数ごとの初期値問題を扱う。
- [neighborhoodComparison](../EllipticNeighborhoods/Geometry/ShrinkInvariant.lean) が C1–C4 をまとめる。G3 の [existsUnique_normalWalls](../EllipticNeighborhoods/Walls/NormalWalls.lean) は標準化の帰納と切断点移動を結合した。いずれも出題側に移送した。
- H1 の [period_intertwine](../EllipticNeighborhoods/Hamilton/Deck.lean) は実ガウス場で成立する。H2 は [transport_stability](../EllipticNeighborhoods/Hamilton/Stability.lean) と [vertical_limit_moving](../EllipticNeighborhoods/Hamilton/VerticalLimit.lean) を証明した。導関数を Cauchy の評価で抑え、各次数につき半径を 1 だけ広げる。[period_limit](../EllipticNeighborhoods/Hamilton/PeriodLimit.lean) は H3 の水平極限を入力とする。
- G4 の [HarmonicChartData.isHarmonic](../EllipticNeighborhoods/Geometry/KernelDescent.lean) は局所座標の族から全開集合への降下を与える。P1、P2 では標準展開と調和展開の一意存在、P3 では補完の変分と基底変換の一意存在を証明した。
- H3 では [gaussian_conjugacy](../EllipticNeighborhoods/Hamilton/HorizontalLimit.lean) の仮定を [horizontalApproximation](../EllipticNeighborhoods/Hamilton/GaussianLimit.lean) が与える。G4 の形式と核は [StrictCalculus](../EllipticNeighborhoods/Hamilton/StrictCalculus.lean) で証明し、[harmonicCoordinates_full](../EllipticNeighborhoods/HarmonicCoordinatesTheorem.lean) と出題側の同名定理を証明した。
- P1、P2 の射影は線形で極位数の上限に依存しない。P4 は [differentiated_conjugacy](../EllipticNeighborhoods/Projection/PeriodVariation.lean) と [transverseCT_variation_integral](../EllipticNeighborhoods/Projection/PeriodPairing.lean) を用いる。[strictTransport_canonicalExpansion](../EllipticNeighborhoods/Projection/TransportComparison.lean) により、留数の計算に使う級数を同じ有理型関数の調和展開に同定する。
- P4 の正次数では [strict_variation_residue](../EllipticNeighborhoods/Projection/StrictResidue.lean) がヤコビアンを相殺する。P5 の定数項では [period_scalar_pairing_at](../EllipticNeighborhoods/Projection/StrictPole.lean) の補正項が残る。[projection_comparison](../EllipticNeighborhoods/ProjectionComparisonTheorem.lean) がこの二式と重みの恒等式から比較等式を導き、P6 の [projectionResult_of_comparison](../EllipticNeighborhoods/Projection/Result.lean) に必要な仮定を満たす。

|検証したいこと|参照する文書|
|---|---|
|各開集合の切断、完備化、標準形、存在と一意性の局所計算|[GEOMETRY.md](GEOMETRY.md)|
|ガウス核の評価、積行列、補完、輸送、壁極限|[TRANSPORT.md](TRANSPORT.md)|
|各工程で使う既存宣言、適用範囲の違い|[LIBRARIES.md](LIBRARIES.md)|

## 3. 当初の実装計画と検査項目

モジュール名は `EllipticNeighborhoods.` 以下。各行を独立にビルドできる単位に切る。表の依存は直前に必要な数学で、ファイルへの一括 import 指示ではない。「完了」は該当する宣言の証明と右端のテストの双方を指す。

|順|モジュール案|先行|作る宣言と完了検査|
|---|---|---|---|
|F0|`Formal.Order`|Formal.Euler|`EqBelow`、`coeff_mul_congr`、`EqBelow.euler`、`assemble_unique`。$M=0,1$ の境界も検査|
|F1|`Formal.Taylor`、`Formal.LogForm`|F0、Geometry.Atlas|`pull_mul`、`pull_comp`、`pull_form_comp`。非定数係数で基底移動と縦置換の順を検査|
|F2|`Formal.Poisson`、`Formal.Raising`|F0、Walls.Standard|`bracket_monomial`、`flow_mul`、`flow_poisson`、`flow_add_of_commute`。異なる二傾きの交換子で向きを固定|
|G0|`Analysis.Torus`、`Geometry.Sections`|Geometry.Harmonic、Analysis.NormalFrame|`readSection_injective`、`mem_range_readSection_iff`、`deck_mul`、`D_descends`、`nabla_descends`、`normalD_global_zero`、`harmonic_exact_zero`。任意の滑らかな負次数係数を扱う|
|G1a|`Geometry.Germ`、`Geometry.Completion`|Geometry.Harmonic、F0|`formal_ext_cut`、`cut_restrict`、`patch_cover`、`conormal_ne_zero`、`represents_unique`、`chartJetEquiv`、`completedChartEquiv`。定数項と一次係数を座標関数で検算|
|G1b|`Geometry.ChartPullback`|G1a、F1、Walls.Standard|`chart_transition`、`pull_ext`、`leading_image`。任意の濾過層射を座標で検出し、先頭係数の変換を示す|
|G1c|`Geometry.LogVolume`|G1a、G1b、G0|`residue_constant`、`normalizedOmega_unique`。正規化した単元の族を一意に構成する|
|G2|`Geometry.Adapted`|G1b、G1c、Analysis.Cover|`lift_next`、`formalAdapted`、`deck_logJac`。障害を実際に加法的 cocycle にする|
|G3|`Walls.Difference`、`Walls.NormalForm`|G2、F2、Analysis.Cover|`split_degree`、`normalize_step`、`normalPresentation`、`normalWalls_independent`。$G_0$、一壁、切断点移動で検査|
|A0|`Analysis.GaussianMass`、`Analysis.Modes`|Geometry.Atlas|`rho_mass`、`rho_offCenter`、`summable_modes`。$p<0$、端点に近い中心を含む|
|A1|`Theta.Product`、`Theta.Dual`|A0、Completion.Equation|`sigma_hasSum`、`matrix_periodic`、`productFormula`、`mode_product`、`mode_at_conj`。$n=1,a=b=1,k=0,1$ の偶奇分解|
|A2|`Completion.Primitive`、`Completion.Walls`|A1|`primitiveAtMinusIInfinity`、`existsUnique_solution`、`vertical_deriv`。高さ 1 は定数、高さ 2 は一重積分|
|A3|`Hamilton.Fields`|A2、Formal.Euler、G0|`fields_deck`、`fields_pde`、`potential_at_conj`。$T^2=-4Y^2$ と $32\pi i$ を検査|
|H0|`Formal.Substitution`、`Hamilton.Curvature`|F1、F2、A3、Formal.Flatness|`subst_parameter`、`bracket_subst`、`flat`。`primed_curvature` の全仮定を消す|
|H1|`Hamilton.Transport`、`Hamilton.Rectangle`|F2、H0|`transport_unique`、`transport_poisson`、`rectangle`、`period_intertwine`。逆向き区間でも確認|
|H2|`Analysis.TransportBounds`、`Hamilton.VerticalLimit`|H1、A0|`transport_stability`、`vertical_limit`。任意有限階の微分と合成を制御|
|H3|`Hamilton.WallLimit`、`Hamilton.Monodromy`|H2、Walls.Standard|`prime_error_L1`、`single_center_limit`、`ordered_limit`、`monodromy_intertwine`。同中心に高さ 1,2 を置き、別中心二つの順序も検査|
|G4|`Geometry.Descent`、`Geometry.Kernel`|H3、G1b、G0、Walls.Standard|`chart_equivariant`、`pull_form`、`kernel_equiv`、`harmonicOfNormalForm`。局所正則関数への作用まで証明|
|G5|`Geometry.Uniqueness`|G0、G1b|`leading_base_global`、`leading_ratio_global`、`harmonic_unique`。明示公式も輸送も使わず二解を比較|
|C|`Geometry.Comparison` の各命題|G1a–c、G3–5、Geometry.Limit|`GermComparison`、`CompletionLimit`、`CoverComparison`、`ShrinkInvariant` を合わせて `NeighborhoodComparison` を閉じる。詳細は [C1–C4](PROJECTION.md)|
|Z|`HarmonicCoordinatesTheorem`|C、HarmonicCoordinates、G1c、G3、G4、G5、A2|`harmonicCoordinates_full : HarmonicCoordinatesTheorem`。実引数、依存公理、独立ビルドを検査|
|P0–P6|`Projection` の各命題|G1–4、A1–3、H1–3、Z|[射影の実装順](PROJECTION.md) に沿って `harmonicProjection_full : ProjectionComparisonTheorem` を閉じる|

**循環を防ぐ境界。** F1 は局所級数の代入計算だけを扱う。G1b で初めて任意の層射を代入として記述する。G5 は正規化済みの形式に対する一意性なので G1c の存在証明を待たなくてよい。H3 は `Walls.Standard` の定義を使って任意の列について共役を示す。G4 の補題は `NormalWalls` を受け取り、Z で G3 がそれを供給する。

**早期の検算。** G1b の後に G5 の $m=1$ を任意の二候補に対して実行する。A0 と F2 の後に [輸送の最初の検算](TRANSPORT.md#最初の検算) を実行する。数値例の成功だけでは工程を閉じない。

### F0 の一つ目の変更

`EllipticNeighborhoods/Formal/Order.lean` で、最初に次の二宣言を作る。この例、[G1a の例](GEOMETRY.md)、下の Z の例はそれぞれ単独で検査できる。実装ファイルでは既存の `Formal/Euler.lean` に合わせて `module`、`public import`、`public section` を使い、後続ファイルで展開する定義には `@[expose]` を付ける。

```lean
import EllipticNeighborhoods.Formal.Euler

namespace EllipticNeighborhoods
open PowerSeries

variable {R : Type*} [CommSemiring R] {k : ℕ} {f g : R⟦X⟧}

def EqBelow (k : ℕ) (f g : R⟦X⟧) : Prop :=
  ∀ j < k, coeff j f = coeff j g

theorem EqBelow.euler (h : EqBelow k f g) : EqBelow k (euler f) (euler g) := by
  intro j hj
  rw [coeff_euler, coeff_euler, h j hj]

end EllipticNeighborhoods
```

`lake build EllipticNeighborhoods.Formal.Order` で確認し、次の順で進める。

1. `EqBelow.mono`、`EqBelow.add`、`EqBelow.mul`。積は `PowerSeries.coeff_mul` の反対角線上で両添字が $j$ 以下を使う。
2. `order_mul` で $F^a F^b\subset F^{a+b}$。`EqBelow.euler` は `coeff_euler` を書き換えるだけ。`EqBelow 0` は自明、`EqBelow 1` は定数項の一致。
3. `assemble` は $f_{k+1}\equiv f_k\bmod X^k$ から `PowerSeries.mk (fun j ↦ coeff j (f (j+1)))` を作る。`assemble_spec` を帰納法で、`assemble_unique` を級数の外延性で証明。
4. 基底移動には `EqBelow (m+1)`、法変数の像には `EqBelow (m+2)` が必要になる例をテストする。相対次数 $m$ は $v$ 自身の次数を数えない。

### Z で組み合わせる七つの結果

[HarmonicCoordinates.lean](../EllipticNeighborhoods/HarmonicCoordinates.lean) は命題と分解定理を公開している。結合先は [HarmonicCoordinatesTheorem.lean](../EllipticNeighborhoods/HarmonicCoordinatesTheorem.lean) と [ProjectionComparisonTheorem.lean](../EllipticNeighborhoods/ProjectionComparisonTheorem.lean) で、両者を [EllipticNeighborhoods.lean](../EllipticNeighborhoods.lean) が再公開する。

以下は現行の型で検査した**接続例**。各引数がどの工程から来るかを固定する。引数を残したまま最終定理としない。

|引数|供給元|注意点|
|---|---|---|
|`geometry`|C|比較四項を証明してから供給する|
|`cover`|G1a|すべてのリフトで局所座標が存在する|
|`norm`|G1c|任意の自明化から留数 1 を得て、芽の段階で一意性を示す|
|`walls`|G3|一つの列で全実切断点に対応する。各切断点で他の列を排除する|
|`solve`|A2|任意の列について下半平面全体で一意に解く|
|`descend`|G4|与えられた同じ $h,H$ を使って候補と公式を同時に返す|
|`rigid`|G5|任意の二候補を比較する。列も公式も引数に取らない|

```lean
import EllipticNeighborhoods.HarmonicCoordinates

namespace EllipticNeighborhoods

example
    (geometry : NeighborhoodComparison)
    (cover : ∀ (d : Data) (g : BoundaryGerm d) (z : ℂ), ∃ i : g.Chart, z ∈ i.U)
    (norm : ∀ (d : Data) (g : BoundaryGerm d), ∃! Ω, Normalized g Ω)
    (walls : ∀ (d : Data) (g : BoundaryGerm d) (Ω : Volume g.S),
      Normalized g Ω → ∃ h, NormalWalls g Ω h)
    (solve : ∀ (d : Data) (h : Walls d), ∃! H, IsCompletion h H)
    (descend : ∀ (d : Data) (g : BoundaryGerm d) (Ω : Volume g.S)
      (h : Walls d) (H : ℂ → Walls d), Normalized g Ω → NormalWalls g Ω h →
      IsCompletion h H → ∃ p, IsHarmonic g Ω p ∧
        readGlobal p.A = thetaPotential (H (starRingEnd ℂ d.τ)))
    (rigid : HarmonicRigidity) : HarmonicCoordinatesTheorem := by
  refine harmonicCoordinatesTheorem_iff.mpr ⟨geometry, ?_, rigid⟩
  intro d g
  obtain ⟨Ω, hΩ, uΩ⟩ := norm d g
  obtain ⟨h, hw⟩ := walls d g Ω hΩ
  obtain ⟨H, hH, uH⟩ := solve d h
  obtain ⟨p, hp, formula⟩ := descend d g Ω h H hΩ hw hH
  exact ⟨cover d g, Ω, hΩ, uΩ, h, p, hw, hp, H, hH, uH, formula⟩

end EllipticNeighborhoods
```

`example` の証明を `theorem harmonicCoordinates_full : HarmonicCoordinatesTheorem := by` の中へ移し、七つの引数を上表の定理の適用に置き換える。`#check harmonicCoordinates_full` の型が余分な前提を持たないことを確認する。`completionLimit` は任意の開集合で逆極限の切断を与える。圏論の `IsLimit` として束ねる作業と、`toKernelIso` による層射への変換は別補題。近傍の縮小は `NeighborhoodComparison` の一部。

## 4. 二つの定理と証明

|定理|証明本体|独立に定義した命題の証明|
|---|---|---|
|調和座標|[EllipticNeighborhoods.harmonicCoordinates_full](../EllipticNeighborhoods/HarmonicCoordinatesTheorem.lean)|[Challenge.harmonicCoordinates_full](../Solution.lean#L282)|
|射影の比較|[EllipticNeighborhoods.harmonicProjection_full](../EllipticNeighborhoods/ProjectionComparisonTheorem.lean)|[Challenge.harmonicProjection_full](../Solution.lean#L430)|

## 5. ビルドと検査

Git、Elan、Python 3 を用意し、リポジトリのルートで次を実行する。Lean のバージョンは [lean-toolchain](../lean-toolchain)、依存パッケージのリビジョンは [lake-manifest.json](../lake-manifest.json) で固定している。

```sh
python Checks/Statements.py
lake build
lake env lean -DwarningAsError=true Checks/Roadmap.lean
lake env lean -DwarningAsError=true Checks/Axioms.lean
```

[Statements.py](../Checks/Statements.py) は Python 3 で定義部分の一致と二つの宣言の対応を確認する。[Roadmap.lean](../Checks/Roadmap.lean) は両定理の型、次数のずれ、座標の代入、壁の符号と作用順を検査する。[Axioms.lean](../Checks/Axioms.lean) は各定理が依存する公理を表示する。出力に現れる公理が `propext`、`Classical.choice`、`Quot.sound` に限られることを確認する。

[ZeroWalls.lean](../EllipticNeighborhoods/Geometry/ZeroWalls.lean) では $h=0$ のとき $A=0$ となり、$\phi$ が通常の正則展開を与えることを証明している。`zeroWalls_independent` は切断点と適合座標を変えた解を比較する。
