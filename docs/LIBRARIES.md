# Tau Ceti と mathlib の対応表

[作業順](ROADMAP.md) · [幾何](GEOMETRY.md) · [輸送](TRANSPORT.md)

固定したソースは [Tau Ceti 8707c96d](https://github.com/TauCetiProject/TauCeti/tree/8707c96d4b211322e01282a8edd0f438f55ca9ae/TauCeti) と [mathlib a7bad5ae](https://github.com/leanprover-community/mathlib4/tree/a7bad5ae42e320dcf36ebf887120108d5239c727/Mathlib)。Lean は `v4.37.0-rc2`。Tau Ceti のパッケージ名、ディレクトリ、モジュール接頭辞はいずれも `TauCeti`。Git の別 checkout や現在の main を暗黙に参照しない。

## 1. このリポジトリで使用し、型検査した宣言

|Tau Ceti の import|宣言|入力と出力、使う場所|
|---|---|---|
|`TauCeti.Analysis.Complex.Cousin`|`TauCeti.exists_differentiableOn_sub_eq_of_cocycle`|任意の平面開集合族と Banach 空間値の正則加法的 1-cocycle から $c_{ij}=b_i-b_j$ を得る。`split_lift_error` は差から補正項を引く向きに整えた。G2 では $W=\mathbb C$ または $\mathbb C^2$|
|`TauCeti.Analysis.Complex.Laurent.Expansion`|`DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton`|$\mathbb C\setminus\{0\}$ 上正則、係数を取る半径 $1>0$ から内半径 0、外半径 $\infty$ の展開を得る|
|`TauCeti.Analysis.Complex.Laurent.Series`|`TauCeti.HasLaurentSeriesOnAnnulus.summable_norm_mul_zpow`|各半径 $r$ で $\sum_j\|a_j\|r^j$ が収束。`summable_laurent_all_radii` で $a_j$ の取り方を固定。G3 の $x^{-j}$ 規約では添字が逆|
|`TauCeti.Analysis.Complex.Wirtinger.Holomorphic`|`TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero`|`DifferentiableAt ℝ f z` を仮定して複素微分可能性と $\bar\partial f=0$ を同値にする。G0、G4 の `normalD_eq_zero_iff`|
|`TauCeti.Analysis.Complex.Wirtinger.Basic`|`TauCeti.conjWirtingerDeriv`、`TauCeti.conjWirtingerDeriv_fun_mul`|反線形連続写像の $1$ での評価。`normalD_mul` で積の法則を確認。微分不能点での形式的な零を使わない|
|`TauCeti.RingTheory.PowerSeries.Derivative`|`PowerSeries.coeff_X_mul_derivative`、`PowerSeries.X_mul_derivative_mul`|可換半環上の $X\,d/dX$ の係数と積の微分。A3 の対称化は `twice_coeff_mul_euler`。この $X$ は法変数|

### チャレンジの型を決める宣言

|Tau Ceti のモジュール（先頭の `TauCeti.` を省略）|用いている定義と役割|
|---|---|
|`Analysis.Complex.UpperHalfPlane.PeriodPair`、`Geometry.Manifold.Algebra.Quotient`|`UpperHalfPlane.periodPair` の格子で `AddAction.orbitRel.Quotient` を取る。`Data.proj_shift` は `intCast_mul_add_intCast_mem_lattice_periodPair` を使う|
|`Geometry.Manifold.SmoothEmbedding.Basic`、`Geometry.Manifold.Immersion.NormalSpace.Basic`|`TauCeti.SmoothEmbedding` を正則性 $C^\omega$ で使用。`Manifold.IsImmersion.NormalSpace` と `normalClass` が接空間の商とその射|
|`Geometry.Manifold.ContMDiff.Analytic`|最大アトラスの遷移に `ModelWithCorners.analyticAt_extendCoordChange` を適用。`change_analytic` で利用|
|`Geometry.Manifold.Complex.StructureSheaf.Germ`|`TauCeti.holomorphicStructureSheaf` の茎、`stalkPrecomp` の核、`toFilterGerm` による代表の検査、`eval` による境界の値|
|`Analysis.Complex.Germ.Algebra`|`TauCeti.holomorphicGerms` の単元で対数形式を記述。法方向の線形項は境界の開集合に沿う芽|
|`Geometry.Manifold.Sheaf.Smooth.Basic`|`TauCeti.smoothSheafModule`、`sectionsEquiv`、`smoothSections`。実滑らかな複素数値関数の層を被覆上で使う。`coeffSheaf` で変換則を課す|
|`Analysis.Complex.ThetaLine.Basic`|`TauCeti.thetaFactor` が法束の乗数、`thetaConnectionForm` が接続係数。`frame_metric` で `thetaMetric` との一致を証明済み|
|`NumberTheory.ModularForms.JacobiTheta.Sections`|`TauCeti.thetaSectionsBasis` の基底に $q^{j^2/(2nm)}$ を掛ける。`TauCeti.mul_mem_thetaSections` で積を作り、基底の `repr` と規格化の除算で積行列を定義|

mathlib の `TopCat.PrelocalPredicate.sheafify` と `TopCat.subsheafToTypes` が両方の層の局所性と貼り合わせを担う。`Mathlib.RingTheory.AdicCompletion.Algebra` の `AdicCompletion`、`evalₐ`、`of` を各点で使用する。`completeLaw` の局所可表性が切断を選び出す。

### 幾何の比較と定理 4.4

|使う箇所|固定版から直接使うもの|このリポジトリでの役割|
|---|---|---|
|C2|Tau Ceti の `holomorphicStructureSheaf.ofContMDiff`、`toFilterGerm_germ`、`exists_toFilterGerm_nhds_eq_iff`、`toFilterGerm_nhds_injective`|[Limit](../EllipticNeighborhoods/Geometry/Limit.lean) で有限段の商層の局所代表を双方向に移す|
|C2|mathlib の `AdicCompletion.factor_eval_eq_evalₐ`、`factor_evalₐ_eq_eval`、`Ideal.Quotient.factor`|加群としての逆極限と環の商への射影を結び、両立族を復元する|
|C3|mathlib の `Mathlib.Topology.Covering.Basic` の `IsCoveringMap`|近傍上の連結被覆を指定する。境界の持ち上げ、生成元、存在は [Comparison](../EllipticNeighborhoods/Geometry/Comparison.lean) の条件に従い証明する|
|P0|mathlib の `Filter.Germ`、`Submodule`、`AnalyticOnNhd`|穿孔近傍での芽と極位数の濾過。Tau Ceti の `Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm` の複素直線の一点の結果を、曲面の因子にそのまま適用することはできない|
|P1|Tau Ceti の `Analysis.Complex.Laurent.Basic` の `circleLaurentCoeff`|半径 1 で $x^j$ 係数を抽出。標準座標の $x$ は指数化した変数|
|P2|Tau Ceti の `thetaSections`、`thetaSectionsBasis`、mathlib の区間積分|直交性をすべての正則切断について要求し、基底係数の公式も示す|
|P3|mathlib の `DFinsupp.sum`、`HasDerivAt`、`LinearEquiv`|正次数直和と全双対の評価、全方向の複素微分、濾過を保つ自己同型|

## 2. 固定ソースで宣言と適用範囲を確認した候補

この節は証明に必要な個別の API を挙げる。既に import したモジュールも含む。表中の各補題の適用はこれから検査する。下の表はモジュール名の先頭の `TauCeti.` を省く。

|モジュール|宣言|使い方と残る証明|
|---|---|---|
|`Geometry.Manifold.Complex.StructureSheaf.Basic`|`TauCeti.holomorphicStructureSheaf`、同名前空間の `restrictAlgHom`、`ext`|複素多様体の正則構造層と制限。G1 の解析的入力から制限写像を取る。複素代数構造は開集合ごとに使える|
|`Geometry.Manifold.Complex.StructureSheaf.Hyperplane`|`TauCeti.holomorphicStructureSheaf.restrictHyperplane_surjective`、`ker_restrictHyperplane`、`hyperplaneQuotientEquiv`、`hyperplaneQuotientEquiv_mk`、`prime_hyperplaneCoordinateGerm`|$E\times\mathbb C$ の点で最後の座標を固定する制限の核が主イデアル。G1a では $E=\mathbb C$、$b=0$。商同型の順方向は制限、逆は法方向への定数延長。座標での茎の比較を先に示す|
|`Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic`|`TauCeti.holomorphicBundleSections`、`TauCeti.holomorphicSectionSheaf`|束を構成した後の正則切断層。被覆上の変換則との比較を作る。滑らかな係数には別に実 $C^\infty$ 条件が要る|
|`Analysis.Complex.HolomorphicSheaf`|`TauCeti.HolomorphicPresheaf.analyticOnNhd_sectionFun`、`germAt_eq_iff`|平面上の型値の層と関数代表の往復。環や積の構造が必要な箇所は上の構造層を使う|
|`Analysis.Complex.Laurent.Expansion`|`TauCeti.HasLaurentSeriesOnAnnulus.coeff_unique`、`deriv`、`hasSum_deriv`|G3 の Laurent 係数の比較、微分。変数の中心と半径の一致を揃える|
|`Analysis.Complex.Laurent.Series`|`TauCeti.HasLaurentSeriesOnAnnulus.exists_summable_norm_bound_on_closedAnnulus`、`tendstoUniformlyOn_closedAnnulus`|正則な Laurent 和を閉円環上一様に扱う。$\beta$ について一様な評価は A0 で別に示す|
|`Analysis.Complex.Wirtinger.Basic`|`TauCeti.wirtingerDeriv`、`wirtingerDeriv_conj_comp_apply`、`conjWirtingerDeriv_conj_comp_apply`、`conjWirtingerDeriv_add_const`、`Filter.EventuallyEq.wirtingerDeriv_eq`|G0 の $\nabla_m$、共役、局所延長への非依存性。`conjWirtingerDeriv_wirtingerDeriv_self` と逆順の式で混合微分も比較できる|
|`Analysis.Complex.ParametricIntegralHolomorphy`|`TauCeti.analyticOnNhd_integral_of_dominated`、`TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn`|A2 の垂直積分と H1 の $x$ 依存。局所可積分優関数、可測性、ほとんど全ての積分変数での正則性を渡す|
|`Analysis.Complex.HasPrimitives.SimplyConnected`|`DifferentiableOn.isExactOn_of_isSimplyConnected`|下半平面の原始関数。開性・単連結性を渡す。無限遠での積分定数は A2 で決定する|
|`Analysis.SpecialFunctions.JacobiTheta.Basic`|`TauCeti.hasSum_int_jacobiThetaThree`、`TauCeti.differentiableOn_uncurry_jacobiThetaThree`|$p=j+d\ell$ と置くと $\sigma=e^{\pi i\tau j^2/d+2\pi i j\zeta}\vartheta_3(\pi(d\zeta+j\tau),d\tau)$。引数の $\pi$ に注意。A1 の二重和の積には直接の級数表示が便利|
|`RingTheory.PowerSeries.Coordinate.Basic`|`TauCeti.FormalCoordinate.ofStrictCoeffs`、`substAlgEquiv`、`substAlgEquiv_apply`|H0 で $v\exp(tA)$ を線形係数 1 の形式座標にして代入同型を得る。代入写像は座標積と逆順に合成する|
|`RingTheory.PowerSeries.Coordinate.Jet`|`TauCeti.FormalCoordinate.jet_eq_jet_iff_coeff`、`Jet.truncate`、`jetLimitEquiv`|法変数だけの同型を高さ $M$ に制限する。`jet M` は $M$ **以下**の一致。`EqBelow (M+1)` に対応|
|`RingTheory.PowerSeries.Exp.Subst`|`PowerSeries.constantCoeff_subst_exp`、`PowerSeries.derivative_subst_exp`|形式指数の定数項、法変数の微分。パラメータ微分は係数ごとの有限和で作る。係数環の有理数代数構造を用意する|

### G1 で使う解析的な芽

|モジュール（先頭の `TauCeti.` を省略）|宣言|対象|
|---|---|---|
|`Analysis.Analytic.Germ`|`TauCeti.analyticGerms`、`TauCeti.analyticGerms.equivOfInverse`|点でのスカラー値解析関数の芽の環、局所逆による同型|
|`Analysis.Complex.Germ.Algebra`|`TauCeti.holomorphicGerms`、同名前空間の `ofFun`、`ofFun_eq_iff`、`restrict`、`eval`、`isUnit_iff`|複素ノルム空間の部分集合全体に沿う正則関数の芽の代数。二変数のチャートにも使える|
|`Geometry.Manifold.ContMDiff.Germ`|`ModelWithCorners.analyticGerms`、`ModelWithCorners.analyticGermsChartEquiv`|解析多様体の一点の芽とチャートでの表示|
|`Geometry.Manifold.Complex.StructureSheaf.Germ`|`TauCeti.holomorphicStructureSheaf.toFilterGerm`、`toFilterGerm_nhds_injective`、`exists_toFilterGerm_nhds_eq_iff`、`toFilterGerm_stalkPrecomp`、`exists_toFilterGerm_nhds_eq_iff_analyticAt`|正則構造層の茎と関数の芽の比較|
|`Geometry.ComplexAnalyticSpace.Manifold`|`TauCeti.ComplexAnalyticSpace.ofManifold`、`ofManifoldMap`|多様体とその正則写像を複素解析空間の圏で扱う|

具体的にはチャートの開集合 $U\subset\mathbb C$ に対して $S_U=U\times\{0\}\subset\mathbb C^2$ と置く。`Volume S` は各片で `TauCeti.holomorphicGerms S_U` の単元を取る。`isUnit_iff` は局所係数が零にならないこととの比較に使う。`change` は曲面の座標変換そのもの。`ofFun_eq_iff` により等号は $S_U$ の近傍での一致になる。`holomorphicGerms.comp` と `dvd_iff_eval_eq_zero` はこの版では一変数用なので二変数の遷移合成や法変数での除法にはそのまま適用できない。

この代数は固定した周囲空間の正則関数を扱う。原稿の `def:germ` では周囲の曲面そのもの、因子の埋め込み、法束の同一視も変動する。`BoundaryGerm` が担うこの幾何的データと区別する。完備化の比較では各有限次数の局所同型を層として貼ってから逆極限を取る。

## 3. mathlib で補う部分

|import|使う宣言|
|---|---|
|`Mathlib.RingTheory.AdicCompletion.Algebra`|`AdicCompletion.ext_evalₐ` で全有限段の等号から両立族の等号を得る。`evalₐ_of` は正則芽を送った元の切り詰め、`evalₐ_mk` は Cauchy 列から作った元の切り詰め。`surjective_evalₐ` は一点の全射で、開集合上の切断の全射は別証明|
|`Mathlib.RingTheory.PowerSeries.Basic`|`PowerSeries.mk`、`coeff_mk`、`coeff_mul`、`ext`。有限次数の組み立てと積の係数|
|`Mathlib.RingTheory.PowerSeries.Derivative`|`PowerSeries.derivative_subst`。法変数の連鎖律|
|`Mathlib.Analysis.Complex.Liouville`|`Differentiable.exists_eq_const_of_bounded`。G0 で `IsBounded (Set.range p)` を渡す|
|`Mathlib.Analysis.Calculus.SmoothSeries`|`hasFDerivAt_tsum_of_isPreconnected`。局所開球での導関数列の一様な総和可能上界と一点での収束から項別微分|
|`Mathlib.Analysis.Calculus.ParametricIntegral`|`hasFDerivAt_integral_of_dominated_of_fderiv_le`、`ContDiffOn.parametric_integral`。実パラメータの積分微分交換|
|`Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`|`integral_gaussian`。$\int_\mathbb R e^{-b x^2}dx=\sqrt{\pi/b}$ に $b=\pi d(y+\beta)$ を入れる|

## 4. 取り違えを防ぐ

- `Geometry.Manifold.Complex.StructureSheaf.Completion.Basic` は一点の極大イデアルでの完備化。今回の完備化は境界の主イデアルだけについて行い、接線変数の正則性を残す。
- `Analysis.Complex.Wirtinger.FlatTorus.SmoothInverse` の `flatLineConjWirtingerDerivEquiv` は平坦な指標の問題。$N^{-m}$ は $m>0$ で曲率を持ち、今回の $D$ には余核がある。これを可逆とすると明示公式の調和項を失う。
- `FormalCoordinate` は係数環を固定する。$x$ も動かす $E_H$ と $G$ には F1–F2 が必要。実時間輸送を法変数の一変数形式 ODE と同一視しない。
- `AlgebraicGeometry.EllipticCurve.TateCurve` の名前だけから複素トーラス上の滑らかな負線束の解析を推論しない。必要な $q^\alpha$ は $\tau$ を保持した指数関数で扱う。
- 本調査でこの定理全体を閉じる既製の宣言は確認していない。とくに係数ごとの $L^1$ 評価から順序積に至る極限、標準形と解析的な芽の比較、二解のずれの大域化には本プロジェクトの定理が必要。

## 5. 固定版での再確認方法

`.lake/packages/TauCeti/TauCeti/` 以下の対応するファイルを開く。モジュール単位の依存を確認してから必要な名前を試す。一例として現行の依存だけなら次を `Checks` 内の作業ファイルに置き、`lake env lean` で調べられる。

```lean
import EllipticNeighborhoods
#check TauCeti.exists_differentiableOn_sub_eq_of_cocycle
#check DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton
#check TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
#check PowerSeries.X_mul_derivative_mul
#check EllipticNeighborhoods.primed_curvature
```

新たな依存は `lake build TauCeti.RingTheory.PowerSeries.Coordinate.Basic` のように対象を指定して先にビルドする。`lake env lean` 単独では未ビルドの import は作られない。依存更新時は `lakefile.toml` の SHA、`lean-toolchain`、manifest、影響した証明を一組として検証する。
