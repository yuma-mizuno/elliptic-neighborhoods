# 証明の構成と検証

[一般のロードマップ](../Roadmap/FormalNeighborhoods.md) と [次数 9 のロードマップ](../Roadmap/MockModularity.md) の
証明を [FormalNeighborhoods](../FormalNeighborhoods/) に分野別に置く。
[Solution.FormalNeighborhoods](../Solution/FormalNeighborhoods.lean) と [Solution.MockModularity](../Solution/MockModularity.lean) はその公開入口である。
両方を使う場合は `import FormalNeighborhoods` とする。
[問題と証明の対応表](THEOREMS.md) から各主定理の証明へ移動できる。

## 単独で使える代数と解析の結果

以下のモジュールは形式近傍の塔や次数 9 のデータを必要としない。
下表の定義と定理は名前空間 `FormalNeighborhoods` にある。

| モジュール | 入力と結論 |
|---|---|
| [Algebra.LaurentRecurrence](../FormalNeighborhoods/Algebra/LaurentRecurrence.lean) | 定数項が単位行列の Laurent 級数系について、係数の漸化式と有限範囲での一意性を示す |
| [Analysis.LaurentSystem](../FormalNeighborhoods/Analysis/LaurentSystem.lean) | 原点で正則かつ可逆な行列と有理型の右辺が与えられたとき、解の有理型性と Laurent 係数の有理性を有理係数の形式的な系から導く |
| [ModularForms.CuspGerm](../FormalNeighborhoods/ModularForms/CuspGerm.lean) | カスプにおける有理型関数の芽の Laurent 級数を Tau Ceti の `laurentQExpansion` と同定し、行列方程式の解に適用する |
| [Analysis.NormalTaylorSum](../FormalNeighborhoods/Analysis/NormalTaylorSum.lean) | 正規収束する和の各次数に有限個の項しか寄与しない場合に、有理係数の Taylor 級数を項別に加える |
| [Analysis.ConjugateDiagonal](../FormalNeighborhoods/Analysis/ConjugateDiagonal.lean) | 上半平面と下半平面の積上の正則関数は共役対角上の値で決まる |
| [Analysis.LowerHalfPlane](../FormalNeighborhoods/Analysis/LowerHalfPlane.lean) | 下半平面での微分と虚部が負の無限大に向かうときの極限から、`IsNormalizedPrimitive.unique` が原始関数の一意性を与える |
| [Analysis.HolomorphicPart](../FormalNeighborhoods/Analysis/HolomorphicPart.lean) | `HasHolomorphicPart` は二変数の関数と上半平面の正則関数の関係を、第二変数の極限で表す。`HasHolomorphicPart.eqOn` は上半平面上での正則部分の一意性を示す |
| [ModularForms.LaurentExpansion](../FormalNeighborhoods/ModularForms/LaurentExpansion.lean) | 正の周期、正則性、周期性、カスプでの有理型性から、`HasLaurentExpansion.hasSum` が Tau Ceti の Laurent 級数の各点での収束と和を与える |
| [ModularForms.ShadowDepth](../FormalNeighborhoods/ModularForms/ShadowDepth.lean) | `ShadowDepthLE` は上半平面の実解析的関数に対する微分条件を定める。`shadowDepthLE_zero_iff` は深さ 0 と正則性の同値を示し、`ShadowDepthLE.mono` は任意の上界をより大きい上界に緩める |

## 一般の場合

問題の4定理は名前空間 `FormalNeighborhoods` にある。

| 定理 | 結論 | 証明 |
|---|---|---|
| `classification` | 標識付き形式近傍の同型類と、各正の高さ m におけるテータ切断空間の双対の直積との全単射。任意の切断位置での標準模型による実現と、標識を保つ同型の一意性も与える | [Classification/Theorem.lean](../FormalNeighborhoods/Classification/Theorem.lean) |
| `formal_lift_iff` | 指定した極部分と定数項の持ち上げが存在することを障害対の消滅で特徴づける。各有限段と全形式次数で持ち上げの一意性も示す | [Polar/Leading.lean](../FormalNeighborhoods/Polar/Leading.lean) |
| `liftable_rigidity` | 法束の次数が5以上なら、全高さで持ち上げ可能な壁列は高さ1の係数から一意に決まる | [Theta/Bracket/Rigidity.lean](../FormalNeighborhoods/Theta/Bracket/Rigidity.lean) |
| `harmonic_completion` | 壁列の補完は一意で、任意の切断位置で調和座標が存在し、その係数は補完の共役周期での値に等しい | [Harmonic/Coordinates.lean](../FormalNeighborhoods/Harmonic/Coordinates.lean) |

分類の対象は滑らかな解析空間の塔に楕円曲線上の境界同型と一次厚みによる法方向の標識を与えたもので、標識に適合する円筒表示と不変な対数体積形式の存在を課す。

円筒表示と不変な対数体積形式を与えると、[Volume.Basic](../FormalNeighborhoods/Formal/Volume/Basic.lean)
で密度 u の定数項を 1 に正規化できる。底座標 z を固定して法座標を vR に変えると、
体積の条件は v∂ᵥR = (u − 1)R になる。先頭係数 R₀ = c を指定すれば、m > 0 では
mRₘ = u₁Rₘ₋₁ + ⋯ + uₘR₀ によって Rₘ が決まる。
[Formal.Adapted](../FormalNeighborhoods/Formal/Adapted.lean) の `existsUnique_adaptedChart` が
この形式解の存在と一意性を示す。u の各係数と c が 1 周期の整関数で c がどこでも消えないとき、
[Analytic.Adapted](../FormalNeighborhoods/Analytic/Adapted.lean) の `existsUnique_adaptedIso` が
この座標変換を厚みの塔の自己同型として実現する。
標識付き円筒では、同じファイルの `Cylinder.IsMarking.existsUnique_adaptedIso` が
不変な対数体積形式の存在から、密度の正規化と座標変換の一意性を順に適用する。
自己同型の一意性は円筒表示と標識 c を固定した上での主張である。
[Normalize.AtCut](../FormalNeighborhoods/Formal/Normalize/AtCut.lean) の `adaptedChart_wallStage` が
この座標から壁の標準化を始める。

標識を保つ塔の同型を円筒被覆に持ち上げ、一次厚みの標識の保存から法方向の一次係数を読み取る。[Marking](../FormalNeighborhoods/Classification/Marking.lean)、[Lift](../FormalNeighborhoods/Classification/Lift.lean)、[Read](../FormalNeighborhoods/Classification/Read.lean)、[Cancel](../FormalNeighborhoods/Classification/Cancel.lean)、[Transport](../FormalNeighborhoods/Classification/Transport.lean)

この持ち上げを標準形の一意性の定理に適用し、壁係数を正規化テータ基底の双対座標に移す。[MarkedIso](../FormalNeighborhoods/Analytic/MarkedIso.lean)、[Dual](../FormalNeighborhoods/Classification/Dual.lean)

[Formal.Jet](../FormalNeighborhoods/Formal/Jet.lean) は各次数で整合する有限ジェットから形式級数を構成する。
[Formal.Exponential](../FormalNeighborhoods/Formal/Exponential.lean) は指数関数による法変数の置換とその微分を扱う。
形式級数とその代入は [Formal.Series](../FormalNeighborhoods/Formal/Series.lean)、
順序付きの壁作用は [Formal.Wall.Defs](../FormalNeighborhoods/Formal/Wall/Defs.lean)、
座標変換と標準化の条件は [Formal.Chart.Defs](../FormalNeighborhoods/Formal/Chart/Defs.lean) にある。
[Polar.Flow.Inverse](../FormalNeighborhoods/Polar/Flow/Inverse.lean) は、壁の順序を逆にして各 Hamiltonian の符号を変えると逆作用が得られることを示す。
解析的な厚みと円筒表示は [Analytic.Defs](../FormalNeighborhoods/Analytic/Defs.lean) と
[Cylinder.Defs](../FormalNeighborhoods/Cylinder/Defs.lean) で定義する。

[Theta.Coordinates](../FormalNeighborhoods/Theta/Coordinates.lean) でテータ切断の座標を固定する。
[Polar.Defs](../FormalNeighborhoods/Polar/Defs.lean) と [Harmonic.Defs](../FormalNeighborhoods/Harmonic/Defs.lean)
で極の分子の標準射影と調和射影をそれぞれ定める。
[Theta.Fourier](../FormalNeighborhoods/Theta/Fourier.lean) のテータ積の係数から
[Completion.Equation](../FormalNeighborhoods/Completion/Equation.lean) で補完方程式を定め、
[Completion.Parameters](../FormalNeighborhoods/Completion/Parameters.lean) で正則族と有限段での基底変換を扱う。

| モジュール | 入力と構成 |
|---|---|
| [Basic](../FormalNeighborhoods/Basic.lean) | 周期と次数、格子作用、法束の乗数、壁の係数とテータ切断空間 |
| [Formal](../FormalNeighborhoods/Formal/) | 係数を次数ごとに比較して標識付き正規形を構成し、各切断での一意性と族に対する正則依存性を示す |
| [Analytic](../FormalNeighborhoods/Analytic/) | 厚みを持つ軸上の写像と横方向の Taylor 係数を比較し、正規化座標から解析空間の塔の同型を降下させる。逆に、標識を保つ同型から正規化座標を復元する |
| [Quotient](../FormalNeighborhoods/Quotient/) | 各次数で格子作用の不変切断を貼り合わせ、商写像が茎の同型を誘導することと降下の普遍性を示す。調和座標から得る作用に適用し、全次数共通の局所座標と楕円曲線上の境界同型を構成する |
| [Cylinder](../FormalNeighborhoods/Cylinder/) | 任意の滑らかな塔と境界の同型から円筒被覆を構成する。第一周期で割った複素平面上で法方向の一次の生成元を貼り、Cousin 問題を解いて全段へ持ち上げる。茎の同型から射を構成し、第二周期の被覆変換を整関数係数の級数で表す |
| [Theta](../FormalNeighborhoods/Theta/) | テータ切断の括弧とその商の次元、標識による引き戻し、積の Fourier 係数、次数 1〜4 のテータ錐の方程式を扱う |
| [Deformation](../FormalNeighborhoods/Deformation/) | 重み付き方程式の族から標識付き正規形の族を作る。壁の正則依存性と法変数のスケーリングから各係数の重み付き斉次性を得る。ヤコビアンの余核の補空間でパラメータを分離し、高さごとの三角形の逆写像で持ち上げ可能な壁を分類する |
| [Polar](../FormalNeighborhoods/Polar/) | 極の分子への作用、射影の次数ごとの記述、障害対の交代性、差分方程式と持ち上げを扱う |
| [Completion](../FormalNeighborhoods/Completion/) | 高さについて再帰し、下半平面での原始関数から補完を構成する。有限段での多項式性と逆写像、パラメータへの正則依存性、座標変換、積に対する接続を扱う |
| [Harmonic](../FormalNeighborhoods/Harmonic/) | 無理数で定めた切断から平行移動で調和座標を作る。トーラス上の部分積分で一意性を示し、有限個の傾きが一致する切断同士の比較で一般の切断に移る |
| [Harmonic/Projection](../FormalNeighborhoods/Harmonic/Projection/) | 壁の積を微分し、極の分子との対を一周期で積分する。二つの周期での不変性からトーラス平均に戻し、ヤコビアンの定数項補正も含めて二つの射影と積を比較する |
| [Naturality](../FormalNeighborhoods/Naturality/) | 標識変更で調和座標と極の分子を移し、直交性から射影と積が保たれることを示す。両側で持ち上げが可能な場合は、テータ切断の括弧の商が非零の高さの比較で延長を判定する |

## 次数 9

[DegreeNine](../FormalNeighborhoods/DegreeNine/) では、次の定義を個別に読み込める。

| モジュール | 数学的な役割 |
|---|---|
| [Basic](../FormalNeighborhoods/DegreeNine/Basic.lean) | `IsPolarRepresentative` の四条件から極部分を定め、`IsNextRow` で高さごとの線形方程式を書く |
| [Plane.Model](../FormalNeighborhoods/DegreeNine/Plane/Model.lean) | 三次曲線の方程式と極の分子の対応を定める |
| [Theta.Basis](../FormalNeighborhoods/DegreeNine/Theta/Basis.lean) と [Theta.Kernel](../FormalNeighborhoods/DegreeNine/Theta/Kernel.lean) | ガウス因子による基底の正規化、テータ切断の積とその縮約、生成元の作用を定める |
| [Completion.Defs](../FormalNeighborhoods/DegreeNine/Completion/Defs.lean) | 下半平面の変数に関する微分方程式と正則極限を定める |
| [Fourier.Defs](../FormalNeighborhoods/DegreeNine/Fourier/Defs.lean) | `untwist` が成分ごとの位相を除き、`fourier` が Tau Ceti の Laurent 展開を取る |

[Bridge](../FormalNeighborhoods/DegreeNine/Bridge.lean) の `isPolarRepresentative_iff` は、各代表の条件を一般論の極部分と先頭係数の指定に移す。
[LiftCriterion](../FormalNeighborhoods/DegreeNine/LiftCriterion.lean) は `formal_lift_iff` と障害対の差の公式から復元方程式を導く。
[Reconstruction](../FormalNeighborhoods/DegreeNine/Reconstruction.lean) の `walls_eq_below` は有限段の解を再帰的に定めた壁列と比較する。
[Plane.Boundary](../FormalNeighborhoods/DegreeNine/Plane/Boundary.lean) は三次方程式と射影像を同定する。
[Theta.Cubic.Coboundary](../FormalNeighborhoods/Theta/Cubic/Coboundary.lean) は同じ三次方程式の二つの持ち上げから、底座標の一次係数の差を周期関数のコバウンダリで表す。
[Formal.Wall.Coboundary](../FormalNeighborhoods/Formal/Wall/Coboundary.lean) はこの条件から第 1 行の一致を導く。
`Plane.Symmetry` と `Plane.First.Symmetry` では三等分点による平行移動を用いて
最初の壁が指定された初期値の非零定数倍になることを示す。`Plane.Normalization` で
その定数を調整する。ここでは [Polar.Scale](../FormalNeighborhoods/Polar/Scale.lean) の法変数の置換を使う。
[Plane.Reconstruction](../FormalNeighborhoods/DegreeNine/Plane/Reconstruction.lean) は平面三次曲線から解を構成し、
有限段の比較から `unique_next` を、全段で持ち上げ可能な壁列の剛性から `unique_solution` を導く。
[Plane.Comparison](../FormalNeighborhoods/DegreeNine/Plane/Comparison.lean) は η のべきによる正規化を比較する。
[Wall.Reduction](../FormalNeighborhoods/DegreeNine/Wall/Reduction.lean) では周期と反転対称性から各行を縮約し、
[Completion.Construction](../FormalNeighborhoods/DegreeNine/Completion/Construction.lean) では縮約した各成分の正則性を示して補完を構成する。
`Theta.Unary` は積の係数を一次元のテータ和に書き直す。
`Theta.Inversion` と `Shadow.Inversion` は核のモジュラー変換を証明し、`Theta.BracketSpan` は括弧の生成性を示す。
[Fourier.Rationality](../FormalNeighborhoods/DegreeNine/Fourier/Rationality.lean) の
`fourier_expansion` は任意の高さで有理係数の Laurent 展開を与える。
`hasSum_fourier_g` は位相を戻し、上半平面の各点で級数の和が元の成分になることを示す。
[Naturality.Criterion](../FormalNeighborhoods/Naturality/Criterion.lean) の `ThetaPullback.completion_compatible_of_first` は、
次数が 5 以上なら、持ち上げ可能な二列の高さ 1 での変換則が補完の共役対角上で全ての高さに及ぶことを示す。
[Modular.FullTransform](../FormalNeighborhoods/DegreeNine/Modular/FullTransform.lean) はこの定理を S と T に適用する。
`Completion.FullTransfer` と `Modular.Completion` は全成分の変換則を縮約したベクトルに移し、
共役対角上の等式を二変数の正則関数の等式に延長する。
`Completion.CuspGrowth` では高さについての帰納法でカスプでの増大を評価し、対角の指数増大評価を得る。

### 各成分の補完と変換則

[Completion.Primitive](../FormalNeighborhoods/DegreeNine/Completion/Primitive.lean) では
$m,k,\tau$ を固定し、分割 $m=a+b$ の両因子の補完で微分方程式の右辺を定め、境界値 $g_{m,k}(\tau)$ から
$u\mapsto H_{m,k}(\tau,u)$ を一意に決める。`H_eq` が証明内部で同時に構成した補完との一致を示す。
[Completion.Component](../FormalNeighborhoods/DegreeNine/Completion/Component.lean) は各成分の正則極限、
変換則、実解析性、増大度、反正則微分を与える。
[Modular.Vector](../FormalNeighborhoods/DegreeNine/Modular/Vector.lean) では、高さを固定した対角の
変換則を二つの行列で書く。任意のベクトルに対する群の関係式は主張に含めない。
[Shadow.Component](../FormalNeighborhoods/DegreeNine/Shadow/Component.lean) は高さ 2 の第 0 成分の反正則微分が i で非零であることから、対角の非正則性を示す。
[Theta.HalfIntegral](../FormalNeighborhoods/DegreeNine/Theta/HalfIntegral.lean) では核の各成分を同じレベルの半整数重さの形式と同定する。
[Shadow.Depth](../FormalNeighborhoods/DegreeNine/Shadow/Depth.lean) は核の分解を使い、対角の各成分の深さが高さから 1 を引いた値以下になることを示す。

### 高さ 2〜5 の有限計算

[Fourier.Coefficients](../FormalNeighborhoods/DegreeNine/Fourier/Coefficients.lean) が、各独立成分について、先頭指数と
そこから連続する 7 係数を [Finite.Candidate.Verification](../FormalNeighborhoods/DegreeNine/Finite/Candidate/Verification.lean)
の補題により読み出す。以下はその前提となる `candidate_verified` の証明順である。

1. 変数を $s=\exp(2\pi i\tau/1080)$ に取り、$q=s^{1080}$ とする。
   [Cusp.Wall.Induction](../FormalNeighborhoods/DegreeNine/Cusp/Wall/Induction.lean) は
   実際の壁の Laurent 展開が満たす行列方程式を与える。
   [Cusp.Mode.Bounds](../FormalNeighborhoods/DegreeNine/Cusp/Mode/Bounds.lean)、
   [Cusp.TestBounds](../FormalNeighborhoods/DegreeNine/Cusp/TestBounds.lean) と
   [Cusp.JetPrecision](../FormalNeighborhoods/DegreeNine/Cusp/JetPrecision.lean) で、
   楕円方向のモードを $-100$ から $100$ に限定できることと、積に必要な精度を確かめる。
2. [Finite](../FormalNeighborhoods/DegreeNine/Finite/) では、有限 Laurent 多項式を共通分母と
   整数の指数・分子の対のリストで表す。高さ $m$ の上限は $s$ の指数で
   $B_m=1080(10+6(5-m))$、極の分子の法次数 $j$ では $B_m+120+1215(m-j)$ を使う。
   `Finite.Polynomial.Series` と `Jet` で演算を級数に移し、
   [Step.Basic](../FormalNeighborhoods/DegreeNine/Finite/Step/Basic.lean) で順序付きの壁の作用を、
   `Finite.Polar.Basic` で差分方程式の解を比較する。[右辺の比較定理 `normalizedRHS_correct`](../FormalNeighborhoods/DegreeNine/Finite/RHS/Basic.lean) が
   障害対から得る各行を結び付ける。
   対の和は実際に現れる項を走査し、同じ法次数の行を再利用する。多項式積では第2因子の
   指数が昇順であることを確認した場合に限り、上限を超えた時点でその行の計算を終える。
   `Finite.Polynomial.Series` で、この分岐を含む演算の正しさを証明する。
3. [候補表](../FormalNeighborhoods/DegreeNine/Finite/Candidate/Data.lean) の各行を
   [有限行列](../FormalNeighborhoods/DegreeNine/Finite/Matrix/Algorithm.lean) に代入する。
   [Step.Algorithm](../FormalNeighborhoods/DegreeNine/Finite/Step/Algorithm.lean) が有限個の壁の作用を計算する。
   [Matrix.Basic](../FormalNeighborhoods/DegreeNine/Finite/Matrix/Basic.lean) で有限行列と形式的な行列の作用を比較する。
   `Finite.Residual.Basic`、`Finite.Residual.Four`、`Finite.Residual.Five` では左辺と右辺の差を
   `decide +kernel` で計算し、[Finite.Residual.Certificates](../FormalNeighborhoods/DegreeNine/Finite/Residual/Certificates.lean)
   が独立な 10 行の結果をまとめる。
4. [Cusp.ReducedResidual](../FormalNeighborhoods/DegreeNine/Cusp/ReducedResidual.lean) では、
   実際の壁と候補の対称性、行列の定数項が単位行列であることを使い、独立行の比較を全行に移す。
   [Finite.Induction](../FormalNeighborhoods/DegreeNine/Finite/Induction.lean) で高さごとに一致を証明する。
   各段階で次に必要な下位行の負冪の消滅もここから従う。
5. [Cusp.Coefficients](../FormalNeighborhoods/DegreeNine/Cusp/Coefficients.lean) で位相を戻す。
   先頭より低い指数での消滅と先頭の非零性から、周期化した関数の Laurent 展開の位数を決める。

## 検証

ビルドと検証の手順は [README](../README.md#verification) にある。問題ファイルに含まれる `sorry` は出題用である。

[Statements](../Checks/Statements.lean) は両問題のコンパイル済みデータを別々に読み、
解答が問題をインポートしていないことを確認する。一般の 4 定理、次数 9 の 32 定理について、
同名の定理の型を定義的等しさで比較し、依存公理を検査する。定義の型と本体、帰納型と構成子も比較する。
依存公理は `propext`、`Classical.choice`、`Quot.sound` のみ許す。

[Dependencies](../Checks/Dependencies.lean) は、二つの名前空間にある宣言の本体をたどり、
有限段と全段の一意性、S・T の変換則の証明が使う主定理と補題を表示する。
`vector_transformations` からは `formal_lift_iff`、`liftable_rigidity`、`harmonic_completion` に到達する。
分類の証明とは、[平面三次曲線の標準化](../FormalNeighborhoods/DegreeNine/Plane/Unseeded.lean)に使う
`ChartMap.normalizes_at_cut` を共有する。

[Analysis](../Checks/Analysis.lean) は両解答から独立に、境界値と微分による補完の一意性、正則部分の深さの上界、Laurent 係数の一致から関数の一致が従うことを確かめる。

[DegreeNine](../Checks/DegreeNine.lean) は極部分の四条件との同値と、高さ 2 の成分 1 における指数のずれを確認する。

[SmallCases](../Checks/SmallCases.lean) は高さ 0 と 1、零の壁、対角上の障害対、
定数との積、底座標の変化を検査する。[WallOrder](../Checks/WallOrder.lean) は同じ傾きの
可換性、異なる傾きの交換子と次数 2、3 での順序を検査する。
任意の格子移動と引き戻しに対する `CompatibleAt` は
[Naturality.Lattice](../FormalNeighborhoods/Naturality/Lattice.lean) で直接証明している。

候補表を生成した有理数計算は `python -B Checks/generate_degree_nine_candidates.py --check`
で再実行できる。Lean の検証は Python を起動せず、表に書かれた値そのものから残差を計算する。
初回のビルドでは特に高さ 5 の計算が重いため、残差の検証を 1 行ずつ順番に実行する。
