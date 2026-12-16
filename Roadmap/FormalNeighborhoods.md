# 楕円曲線の形式近傍、持ち上げ障害と補完

楕円曲線 Eτ = ℂ/(ℤ + τℤ) と、その上の次数 n > 0 のテータ線束 N を固定する。
[問題文](../Challenge/FormalNeighborhoods.lean) では、標識付き形式近傍の分類、極部分の持ち上げ判定、法束の次数が 5 以上のときの剛性、調和座標の正則補完を扱う。
この文書では証明に使う補題に加えて、低次数の変形理論や積の補完も扱う。
[解答](../Solution/FormalNeighborhoods.lean) から証明を読み込める。
[定理一覧](../docs/THEOREMS.md) は各問題と証明を一対一に結ぶ。

## 最初に現れる関数

τ を上半平面に固定し、z を楕円曲線の被覆上の変数、v を法方向の形式変数とする。
q = exp(2πiτ)、x = exp(2πiz) とし、分数冪は q[r] = exp(2πirτ) と書く。高さ m は v の次数である。
`Walls d` の元 h は各 m > 0 に対して nm 個の複素数 hₘ,ⱼ を与える。
傾き s の壁とは、ここでは次のハミルトニアンから作る座標変換を指す。

~~~text
Hₛ(z,v) = ∑[m > 0, p = ms ∈ ℤ] hₘ,ⱼ q[−p²/(2nm)] x⁻ᵖ vᵐ
          ただし j は p を nm で割った余り
~~~

この級数が `wall h s` である。例えば傾き 0 では H₀ = ∑[m > 0] hₘ,₀ vᵐ。
`flow` はハミルトニアンの導分を指数化し、極付き関数 v⁻ᵃU(z,v) の分子 U を変換する。
周期移動と一周期分の壁の作用を合成したものが `poleStandardStep` である。
この作用に関する不変性が、被覆上の級数から近傍上の関数を作る条件になる。

| 問い | 用いる関数と結論 |
|---|---|
| 同型類を何で分類するか | [`classification`](../Challenge/FormalNeighborhoods.lean#L293) は同型類と正の高さ m にわたる H⁰(E,Nᵐ)∨ の直積との全単射を与える |
| 極部分を延長できるか | [`formal_lift_iff`](../Challenge/FormalNeighborhoods.lean#L328) は定数項を含む極部分の延長を、障害対 `polarPair` の消滅で特徴づける |
| 高さ 1 の行から何が決まるか | [`liftable_rigidity`](../Challenge/FormalNeighborhoods.lean#L346) は n ≥ 5 で全高さの先頭切断が持ち上がるとき、壁列全体が一意に決まることを示す |
| 調和座標をどう求めるか | [`harmonic_completion`](../Challenge/FormalNeighborhoods.lean#L459) は下半平面の変数 u に関する正則な解の一意存在を示す。虚部が負の無限大に向かうと壁列 h に近づき、u = τ̄ で調和座標を返す |

法束が次数 9 の平面三次曲線について、τ を動かして得る関数とその Fourier 展開は
[モックモジュラー性](MockModularity.md) で扱う。

## 1. 境界に沿う形式近傍

**形式近傍は、Tau Ceti の複素解析空間の圏で、同じ楕円曲線を順に厚くする図式として定義する。** 境界上の関数は正則、法方向の展開は形式的である。解析曲面が与えられればその完備化を使える。逆に、任意の壁係数列から形式近傍を作る `exists_wall_quotient`では、周囲の解析曲面の存在を仮定しない。

### 1.1 基本対象と射

E は複素一次元トーラス、N はその上の次数 n > 0 の正則線束とする。ここではトーラスは全格子による ℂ の商として考え、Lean では基底 1, τ を選んだ表示を使う。𝒪 は E の正則構造層、N∨ は双対線束である。Sₘ を Nᵐ の大域正則切断、S[≤M] を 0 ≤ j ≤ M の Sⱼ の直和とする。N⁰ は自明束、負の冪は双対束の冪である。

**定義。** E と N を固定した滑らかな形式近傍 X の基礎となる図式は ℕ ⥤ `TauCeti.ComplexAnalyticSpace` である。ℕ には通常の順序を使い、i ≤ j に射 Yᵢ → Yⱼ を対応させる。次の条件を課す。

1. **空間の列と境界。** 図式 Y₀ → Y₁ → ⋯ と E ≃ Y₀ を与える。E は `ofManifold` で解析空間に移す。各段への合成 E → Yₘ は台の同相を誘導する。この同相で Yₘ の構造層を E に移したものを Aₘ と書く。関数の射は A₀ ← A₁ ← ⋯ となり、A₀ ≃ 𝒪。空間の射は ℂ 上の射とする。
2. **滑らかさ。** 各点のある座標近傍 U で、列全体が次の標準列と同型であることを要求する。U × ℂ の第二座標を v とし、第 m 段 Dₘ(U) を vᵐ⁺¹ で切り出す閉解析部分空間とする。段を上げる射はイデアル (vᵐ⁺²) ⊆ (vᵐ⁺¹) による閉埋め込みである。同じ U で全段の同型を取り、零段の同定と遷移の両方を保つことが必要である。被覆も座標も最終的な同型のデータには含めない。
3. **法束の標識。** 円筒表示 P の被覆写像を p、テータ線束の枠を c とする。v² = 0 での試験写像 j を、(z,v) ↦ (z + a(z)v, b(z)v) に p₁ を合成して作る。a, b は任意の整関数である。j の法成分 r は c(z)b(z) であり、接方向の a は自由に動かせる。`Cylinder.normalJet` は j と r のこの関係を表す。

[`MarkedNeighborhood`](../Challenge/FormalNeighborhoods.lean#L260) は塔、滑らかさ、境界の同定と法成分の関係を記録する。この関係を与える円筒表示と枠、および不変な対数体積形式の存在を課す。表示や体積形式の選択は同型類に含めない。

[`PreservesMarking`](../Challenge/FormalNeighborhoods.lean#L270) は塔の同型 f が零段で境界の同定を保ち、任意の j とその合成 f₁ ∘ j の法成分が一致することを要求する。この定義では零段と一次の厚みだけを使う。

**𝒪 代数としての分裂を要求しない。** たとえば厚み 1 の座標変換 z ↦ z + a(z)v、v ↦ v は、h を h + a h′v に移す。これは境界と法束を固定するが、底の関数を固定しない。E から各段への埋め込みだけを指定し、各段から E への引き戻し用の射影は指定しない。

### 1.2 Tau Ceti の対象をどう使い分けるか

以下でモジュール名は先頭の `TauCeti.` を省略し、同じ接頭辞の下のモジュールを波括弧でまとめる。宣言名は同じ名前空間の繰り返しを省く。

| 対象 | Tau Ceti の定義と定理 | 形式近傍への応用 |
|---|---|---|
| 解析空間と射 | `Geometry.ComplexAnalyticSpace.{Basic,Manifold}` の `TauCeti.ComplexAnalyticSpace`、`ofManifold`、`ofManifoldMap` | 自然数で添字付けた図式に 1.1 の局所条件と標識を課す |
| 標準列 | `TauCeti.ComplexAnalyticSpace.ofClosedAnalyticSubspace`、`TauCeti.closedAnalyticSubspace.inclusion` | 単項イデアルの有限生成性、各段の台が U であること |
| 開制限と貼り合わせ | `Geometry.ComplexAnalyticSpace.{OpenSubspace,Gluing}` の `restrict`、`restrictLift`、`GlueData`、`glueMorphisms` | 同じ開被覆で段を変えても遷移が可換になること |
| 正則関数と束 | `TauCeti.holomorphicStructureSheaf`、`restrictAlgHom`、`TauCeti.holomorphicSectionSheaf` | 各次数商を束の切断の層に同定し、乗算を比較する |
| 局所計算 | `PowerSeries.jet`、`TauCeti.FormalCoordinate.jetSubstAlgEquiv` | 底の移動と極を含む代入、解析空間の射との同値 |
| 切断の逆極限 | `TauCeti.ModuleTower`、`lim`、`limπ`、`limLift` | 開集合ごとの切断を取り、極の上限を変える写像と積を定める |
| 代数曲面からの入力 | `AlgebraicGeometry.Scheme.formalCompletion`、`Ideal.toComplexAnalyticSpace` | 明示的なアフィン表示ごとの解析化を境界上で貼る |

`ComplexAnalyticSpace` は ℂ 上の局所環付き空間のうち、局所的に有限個の正則方程式で定まるものを集めた充満部分圏である。したがって形式近傍専用の空間、射、層、逆極限の理論をそれぞれ作る必要はない。とくに冪零元をもつ空間の射の一致は、点写像と構造層の引き戻しの両方で確認する。

**代数幾何との境界。** `TauCeti.FormalScheme` は局所模型が形式スペクトルであり、`TauCeti.AlgebraicGeometry.AdicThickeningSystem` は各段がスキームである。いずれも射影曲面を扱う場面と相性がよい。一方、円筒上の正則関数による降下で直接得るのは解析空間の列である。これをスキームの列として分類するには、非被約な各段とその射の代数化、さらに段をまたぐ両立性まで要る。この問題の定理はこの逆向きの比較を使わずに証明する。楕円錐の変形で使う向きは、与えられた方程式と切断を各段で解析的に読む向きに限る。

### 1.3 最初の定理は標準列と jet の自然同型

**各開集合 W ⊆ U で、Dₘ(U) の W 上の切断環は 𝒪(W)[v]/(vᵐ⁺¹) と自然に同型である。** この同型は開集合の制限、段の切り詰め、零段への射、v の乗算と可換である。以下の四段階で証明する。

1. **台と段間の射を同定する。** `TauCeti.closedAnalyticSubspace.zeroLocus_span_singleton` で台を U × {0} に同定する。`inclusion` は ℂ のスペクトル上の射を与えるので、`ofClosedAnalyticSubspace_obj` で対象を同定して充満部分圏の射にする。`inclusion_refl` と `inclusion_comp` で図式の恒等射と合成を得る。`toOverStalkEquiv_stalkMap_inclusion` で各射の茎が自然な商写像であることを確認する。零段で `TauCeti.holomorphicStructureSheaf.hyperplaneQuotientEquiv` を使う。開部分多様体を先に取った場合は `ofManifoldOpensIso` で解析空間の開制限と同定する。
2. **多項式を送る。** 第一射影で係数を引き戻し、v の冪との積を加える。vᵐ⁺¹ の像が零なので商から写像が出る。第一射影を使うのは局所模型だけである。
3. **茎で逆を作る。** 座標開集合の茎を ℂ² の (z, 0) での茎に移す。各法係数の正則な局所代表を取り、有限多項式 ∑[j ≤ m] aⱼ(z)vʲ を作ると、係数を取る写像の全射性が従う。法方向の Taylor 展開で m 次までの係数が消えることと vᵐ⁺¹ で割れることが同値なので、核は (vᵐ⁺¹) である。
4. **係数を貼る。** 有限個の係数の一致は `PowerSeries.jet_eq_jet_iff` で判定する。各係数を 𝒪 の層条件で貼り、切り詰めと係数の制限を `algHomOfDvd_jet` と `map_jet` で比較する。茎の商から直接に大域切断の商へ移る推論は使わない。

**検査。** m = 0 では定数項、m = 1 では v の係数が標識を与える。底を動かす 1.1 の例で一次係数が a h′ になることも確認する。以降の局所的な証明は、この自然同型で jet の計算に移してよい。

### 1.4 座標の貼り合わせ、完備化、対数形式

**局所的な射。** W から W′ への正則写像 f の上で、境界を保つ射 Dₘ(W) → Dₘ(W′) と、Z ≡ f, V ≡ 0 mod v を満たす W 上の二つの jet の組は一対一に対応する。Z, V は相手の座標 z′, v′ の引き戻しである。

1. 既存の射からは、各 z₀ ∈ W で h の f(z₀) における m 次 Taylor 多項式を差し引く。余りは (z′ − f(z₀))ᵐ⁺¹ で割れる。引き戻し後に係数を z₀ で評価すると余りが消えるので、h の像は ∑[k ≤ m] (h⁽ᵏ⁾ ∘ f)(Z − f)ᵏ/k! に等しい。評価するのは全係数である。
2. 逆にこの式と v′ ↦ V から制限と可換な環写像を作る。定数を保つことから ℂ 上の射であり、各茎の単元は冪零イデアルを法とした像で判定できるので局所準同型である。合成は二座標で判定する。f が同型で V/v の定数項が単元なら、一次から順に逆代入を解く。段ごとの逆は一意性で両立する。
3. 開集合の像の包含を示して `restrictLift` を使い、`restrictLift_comp_ofRestrict` で周囲への合成を計算する。重なりで互いに逆な代入と三重交叉の合成則を証明し、各 m で `GlueData` に局所環付き空間、開埋め込み、ℂ 上の構造射の一致を渡す。`GlueData.ι_desc` と `GlueData.hom_ext` で段間の射とその合成を確認する。既存の空間から出る局所射には `glueMorphisms` と `hom_ext_of_ofRestrict` を使う。共通細分で恒等な局所射を両向きに貼ると被覆に依存しない同型を得る。

**完備な層との同値。** 各開集合 W で A(W) = lim←ₘ Aₘ(W)、I = ker(A → 𝒪) とおく。両立族は段ごとに貼れる。座標近傍内では `PowerSeries.exists_forall_jet_eq` と `eq_of_forall_jet_eq` で A(W) ≃ 𝒪(W)⟦v⟧、I(W) = (v) を得る。法 v⁰ の自明な項も補って添字を合わせる。従って層として A/Iᵐ⁺¹ ≃ Aₘ、I/I² ≃ I₁。局所生成元の積を貼ると Iʲ/Iʲ⁺¹ ≃ N⁻ʲ となり、次数をまたぐ積も束の積に一致する。商を取るのは層であり、大域切断の商や茎と無限逆極限の交換は要らない。

逆に E 上の ℂ 代数の層 A → 𝒪 が局所的に正則係数の形式冪級数と定数項写像なら、各冪商を 1.3 と上の貼り合わせで解析空間にする。局所的に両方の往復が恒等となる自然同型を作り、標識とすべての段間の射を保つことを示す。これで完備な層による記述と 1.1 の図式による記述を、射も含めて行き来できる。

**対数標準束。** 局所生成元を d log v ∧ dz とする。Z = z′, v′ = vL に対して遷移の乗数は

```text
(1 + v∂ᵥL/L) ∂[z] Z − (∂[z] L/L) v ∂ᵥ Z.
```

形式的な連鎖律で乗法的な合成則を示す。定数項は f′ なので、境界上での留数は K[E] に値を取る。法次数 m までの乗数には V の m+1 次までを使う。このため対数形式は列全体で定めてから制限する。自明な場合には生成元の留数と所与の非零正則微分 η の比が定数となる。この文書の第 2 節で大域単元が定数であることを示せば留数 η の生成元 Ω[η] が一意に決まる。

### 1.5 解析曲面の芽との比較

**入力。** 楕円曲線の滑らかな埋め込みを含む解析曲面の芽から 1.1 への写像を構成する。ここでは周囲の曲面がある。逆向きの収束定理は仮定しない。

1. `TauCeti.SmoothEmbedding` の局所標準形で、境界を v = 0 とする座標開集合を取る。`TopCat.Presheaf.quotientIdealSheaf` は周囲の大域切断のイデアルを入力とするので、まず局所方程式 v をもつ開集合に制限し、そこで (vᵐ⁺¹) を渡す。`TauCeti.closedAnalyticSubspace.map` を座標同型と逆に適用する。重なりでは単元倍が同じイデアルを生成し、`TopCat.Presheaf.quotientIdealSheaf.restrictRingHom_map` が制限を比較する。1.4 で貼り、開近傍を縮小しても同じ図式になることを示す。
2. 茎では `TauCeti.holomorphicStructureSheaf.stalkPrecomp` の核 J を使う。座標で J = (v) を示し、Jᵐ⁺¹ = (vᵐ⁺¹) と 1.3 の係数写像により、茎の完備化の有限商と Aₘ の茎を同定する。v の一次類は J/J² の生成元で、座標変換の法一次係数が標識の遷移則を与える。点の極大イデアルでの `adicCompletionQuotientEquiv` では底座標も完備化されるので、この比較には使わない。
3. 開集合 W 上で、各点の J 進完備化の元の族を取り、各有限精度で局所正則代表があると仮定する。その精度の局所代表を商に送ると W 上の切断に貼れ、逆に両立する切断列から各点の完備化の元を取れる。この二つが互いに逆であり、制限と積に可換であることを各有限商で示す。全精度共通の正則代表は要求しない。法一次と対数形式の局所表示を照合し、周囲の開近傍を縮めても比較が可換であることを示す。
4. 極位数 ≤ a の解析的な芽は vᵃ 倍した分子を各段で展開し、この文書の第 2 節の極付き逆極限に送る。単射性は各点で全法係数が消える正則関数の局所消滅と芽の同値から示す。全射性を使う場合は解析的な最高次係数の全射を別に仮定または証明し、極位数を下げて比較する。解析的な芽を仮定する公開定理はこの比較の後で特殊化する。

## 2. 証明の順序と共通の道具

標識と不変な対数体積形式をもつ円筒表示の標準化、標準形の間の同型判定、極付き切断の持ち上げ判定、壁と調和代表の比較、係数と積の補完を順に扱う。楕円錐の一次変形と低次数の射影的実現も含む。

次の表に証明の依存関係を示す。§1.5 の解析的な芽との比較はこの議論から独立である。対数標準束の自明性は Ω を使う段階から課す。

| 段階 | 入力 | 次に渡す定理 |
|---|---|---|
| 1.3–1.4 | 標準的な閉解析部分空間 | 冪商と jet の自然同型、座標による射の判定、降下と完備化 |
| 極付き切断 | 上の比較、線束の切断 | 正負の次数商、Ω の一意性、極付き切断の逆極限と積 |
| 円筒上の局所計算 | Ω、周期表示 | 円筒自明化、三種類の差分分解、CT の不変性 |
| 標準化と同型判定 | 正次数の分解、1.4 | 任意の壁列の実現、標準化の降下、標準形の間の標識付き同型の存在判定と一意性 |
| 有限段の双対性 | 円筒自明化、差分分解、CT | V の濾過完全列、連結写像を含む完全対、(L[M]) の同値条件 |
| 標準射影と持ち上げ判定 | 壁の標準化、有限段の双対性 | 壁の変分と標準射影、延長障害、括弧の余核による復元 |
| 楕円錐の変形 | 切断環と線束の双対性、実現には壁の標準化・持ち上げ判定 | 全 n の余核、n ≤ 4 の射影的実現と正則な逆 |
| 調和座標 | 線束の差分分解と積分の比較、1.4 | 調和代表、同型の延長判定、調和射影 |
| 射影比較 | 壁の標準化、標準射影、調和座標 | 全壁空間での微分、定数を含む射影比較。有限高さの判定に持ち上げ判定・楕円錐の変形を使う |
| 係数の補完 | 壁の標準化、調和座標、テータ積、固定周期の補完定理 | 一周期の標準化、正則な族の方程式と局所一様な極限 |
| 積の補完 | 標準射影、調和座標、射影比較、補完、積を作れる高さでの持ち上げ | 定数を含む積の補完と一意性 |

同じ局所計算を複数の表示で証明しない。解析空間の射は 1.4 で座標に移し、円筒上では周期関数を ζ 平面上の整関数に移す。各段で一致する作用を制限に関して比較してから極限を取る。解析曲面上の関数が必要な箇所は 1.5 に戻る。

### 共通の記法と極付き切断の層

∨ は双対、≃ℂ は複素線形同型を表す。角括弧は主に添字を表し、V[M] は X と M に依存する。周期表示では q[r] = exp(2πiτr) と約束し、分数冪の分枝の選択を避ける。

極の上限 a と正側に残す次数 b を非負整数とする。I は局所的に v で生成される可逆イデアルである。I⁻ᵃ はその双対の a 乗とする。

| 対象 | 定義 | 局所的に残る次数 |
|---|---|---|
| Y[M] の構造層 | A[M] = A/Iᴹ⁺¹ | 0 から M |
| 極付き切断の層 | I⁻ᵃ/Iᵇ⁺¹ | −a から b |
| ℒ[M] | I⁻ᴹ/I、すなわち a = M, b = 0 の場合 | −M から 0 |
| V[M] | ℒ[M] の大域切断 | −M から 0 |
| 𝒜̂[M] | I⁻ᴹ の大域切断 | −M 以上の全次数 |

V₀ ≃ ℂ は零段で従う。V₁ → S₁ の全射性は壁の標準化の定数項の計算の後で示す。

### 極を許したときの局所計算

`RingTheory.PowerSeries.Jet` と `RingTheory.PowerSeries.Coordinate.{Basic,Jet,TruncatedSubstitution,Infinitesimal}`、`RingTheory.PowerSeries.Substitution` を使う。厚み m は vᵐ⁺¹ を法とする。したがって `PowerSeries.jet` の引数は m+1、`TauCeti.FormalCoordinate.jetSubstAlgEquiv` の引数は m になる。

1. 平面の座標開集合 U に移り、𝒪(U) を関数の値で `Analysis.Complex.HolomorphicFunctions.Basic` の `TauCeti.holomorphicFunctions` と同定する。`TauCeti.HolomorphicFunctions.extend`、`differentiableOn_extend`、`extend_restrict`、`comp_apply` で開集合上の微分と制限を処理する。J[M] (R) = R[v]/(vᴹ⁺¹) は `PowerSeries.jet` の終域 `AdjoinRoot` そのものである。座標変換の群 `TauCeti.FormalCoordinate.Jet` とは区別する。`PowerSeries.jet_surjective`、`ker_jet`、`jet_eq_zero_iff` で代表独立性、`algHomOfDvd_jet` と `map_jet` で次数制限と開集合制限の可換性を示す。
2. 極付き切断の層は I⁻ᵃ/Iᵇ⁺¹ で、局所的には F ↦ vᵃF で J[a+b] (R) に移す。v′ = vL に対する引き戻しでは分子を代入して L⁻ᵃ を掛ける。底は a + b 次、v′ は a + b + 1 次まで要る。極の上限を上げる包含は分子の v 倍、右端を下げる射は jet の制限。この二つが可換なことと各写像の核を係数で確かめる。
3. 係数を固定した代入には `TauCeti.FormalCoordinate.substAlgEquiv`、`jetSubstAlgEquiv_jet`、`jetSubstAlgEquiv_mul` を使う。引き戻しでは合成順が反転する。一般の底移動 z′ = f(z) + D、D ∈ (v) は
   h ↦ ∑[k = 0,…,a+b] (h⁽ᵏ⁾ ∘ f) Dᵏ/k!
   という ℂ 代数準同型。Leibniz 則で積、正則関数の局所 Taylor 展開を冪零商に送って合成を証明する。`Analysis.Complex.HolomorphicFunctions.Jet` の `TauCeti.HolomorphicFunctions.jet` は点での導関数を階乗で割らずに並べるので、`jet_restrict` で制限を処理し、Taylor 係数に移すときに k! で割る。この係数写像で終域に係数環上の代数構造を局所的に与え、v′ を `PowerSeries.aevalOfPowEqZero` に渡す。`PowerSeries.coeff_subst_eq_sum_range` と `jetSubstAlgHom_comp` で係数固定の場合への特殊化を検算する。滑らかな係数への拡張は調和座標で行う。

**厚み 1 の検査例。** z′ = f(z) + a(z)v + O(v²)、v′ = g(z)v(1 + e(z)v + O(v²))、g は単元とする。極付き代表を引き戻すと

```text
u(z′)/v′ + w(z′)
  ≡ u(f(z))/(g(z)v) + w(f(z))
    + (a(z)u′(f(z)) − e(z)u(f(z)))/g(z)   (mod I)
```

この式から代表変更の独立性と二つの遷移の合成則を検査する。切断に残す法次数は零まででも、代入には底の一次項と法座標の二次項が要る。さらに大域的な全射性には、円筒上で先頭項を固定した後の零次の差分方程式を使える。右辺の定数項が消えることは対数形式の保存から証明する。

### 束の切断とテータ表示を接続する

**利用**　`Geometry.Manifold.Complex.StructureSheaf.{Basic,LineBundle.Basic}` の `TauCeti.holomorphicStructureSheafModules`、`TauCeti.holomorphicBundleSections`、`TauCeti.holomorphicSectionSheaf` を使う。`Bundle.Trivialization.holomorphicSectionLinearEquiv` で局所成分に移り、`TauCeti.holomorphicBundleSections.topEquivContMDiffSection` で大域切断を読む。テンソル冪、双対、積はフレーム変更則を証明して使う。

**証明手順**

1. **周期表示の固定。** E を基底を指定しない全格子による複素一次元トーラスとして扱う。一般のコンパクト種数一曲線を入口にする場合はトーラスへの一意化も要る。`Analysis.Complex.UpperHalfPlane.PeriodPair` の `UpperHalfPlane.periodPair` は順に τ, 1。積分には ζ = r + sτ の順と向き dr ∧ ds を使う。`Geometry.Manifold.Algebra.Quotient` の `AddAction.orbitRel.Quotient` と `Analysis.Complex.UpperHalfPlane.PeriodPair.Uniformization` の `UpperHalfPlane.latticeQuotientDiffeomorphZPowers`、`latticeQuotientDiffeomorphZPowers_mk` を通して、格子商から ℂˣ/⟨q⟩ への写像と周期生成元を特定する。
2. **テータ因子と切断の降下。** `Analysis.Complex.ThetaLine.Basic` の `TauCeti.thetaFactor`、`thetaFactor_add`、`thetaFactor_mul_thetaFactor` を遷移関数、コサイクル条件、テンソル積則に用いる。N[τ] はレベル n の束。`Analysis.Complex.Theta.Sections` の `TauCeti.mem_thetaSections_iff` と `add_eq_thetaFactor_mul_of_mem_thetaSections` で、商上の切断を持ち上げる写像と局所逆で降ろす写像を構成する。これで Sₘ と `TauCeti.thetaSections` のレベル nm、指標 (0,0) の空間との複素線形同型を得る。`TauCeti.mul_mem_thetaSections` との可換性も示す。
3. **正次数の法束を周期表示に移す。** `Analysis.Complex.RiemannSurface.Cohomology.{FiniteDimensional,MeromorphicSection}` の `TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one` と `exists_ne_zero_meromorphicAt_trivializationAt` をコンパクト Hausdorff な E と N に適用する。得た切断の零極の局所有限性と整数位数から因子 D = ∑ᵢ nᵢ[pᵢ] を作り、`Analysis.Complex.RiemannSurface.Divisor.{LineBundle,LinearEquivalence}` の `holomorphicSectionSheafIsoDivisorSheaf`、`divisorSheafIsoOfPrincipalDivisorEq` を使う。持ち上げ zᵢ に対して a = (∑ᵢ nᵢzᵢ)/n。原点に単純零をもつよう平行移動したレベル一のテータ関数 ϑ で
   (∏ᵢ pow(ϑ(ζ − zᵢ), nᵢ)) / ϑ(ζ − a)ⁿ
   を作る。両周期の変換因子が消え、零極の因子は D − n[a]。局所生成元の比が単元であることから層同型を束同型に戻し、平行移動で N[τ] に合わせる。単純零の入力は楕円錐の変形の基底構成とも共有する。
4. **負次数の消滅。** k = nm > 0 とする。負の束の切断は s(z + τ) = exp(πikτ + 2πikz) s(z) を満たす。z − τ を代入して s(z − τ) = exp(πikτ − 2πikz) s(z) に直し、周期 −τ、レベル k の正次数の変換則を得る。Im(−τ) < 0 なので `TauCeti.thetaSections_eq_bot_of_im_nonpos` がこの空間の消滅を与える。零次数は `Analysis.Complex.Theta.Vanishing` の `TauCeti.mem_thetaSections_zero_iff_const` を自明な指標と Im τ ≠ 0 で使う。これで I の各商の消滅を順に証明できる。
5. **正次数の基底と積。** `NumberTheory.ModularForms.JacobiTheta.Sections` の `TauCeti.thetaSectionsBasis`、`thetaSectionsBasis_repr_apply`、`finrank_thetaSections`、`hasSum_characteristicTheta` を k > 0、Im τ > 0 で使う。q[r] は常に exp(2πiτr)。基底を q[j²/(2k)] 倍したものが
   σ[m,j] = ∑[l ≡ j mod k] q[l²/(2k)] xˡ
   となることを級数の添字変更で証明する。m = 0 は定数基底を使う。

**切断の積と壁の座標。** 周期表示での積は関数の点ごとの積とし、`TauCeti.mul_mem_thetaSections` のレベルの和を n(a+b) に合わせる。積の係数は積を高さ a+b の σ 基底で展開して取る。高さ零の切断は定数であり、独立の成分として S[≤M] に残す。

正の高さ m では `wallValue` は `Module.Dual ℂ (ThetaPiece d m)` の元である。`Module.Basis.coord` と `TauCeti.thetaSectionsBasis_repr_apply` を使い、σ[m,j] 上の値がちょうど h[m,j] であることを証明する。次に任意の線形汎関数を σ 上の値から復元する。`thetaLevel` は逆方向にベクトルから切断を作る。m = 0 では `Fin (n*0)` は空で、壁汎関数は零、切断はスカラー成分の定数関数となる。この二つを区別する。

- H⁰(E, N⁻ʲ) = 0（j > 0）から H⁰(I/Iᴹ⁺¹) = H⁰(I) = 0、各厚みと完備化で大域正則関数は定数。留数 0 ≠ η ∈ H⁰(E, K[E]) に対する Ω[η] の一意性と Ω[λη] = λΩ[η] を示す。

原点を固定せず、周期表示への同型には平行移動を許す。標識変更の延長判定からは周期とテータ基底の選択を消す。

### 有限段の切断と形式関数

**定義**　`Algebra.Category.ModuleCat.Tower.Basic` の `TauCeti.ModuleTower` を使う。a を固定し、第 b 項を Γ(E, I⁻ᵃ/Iᵇ⁺¹)、隣接射を右端の制限とする。これを `Functor.ofOpSequence` で組んで T と書く。極の上限 a と逆系の添字 b を取り違えない。

- 𝒜̂[a] は `T.lim` と同定し、V[a] への切り詰めを `T.limπ 0` とする。形式級数表示との同型は各チャートの jet を `TauCeti.ModuleTower.limLift` に渡し、`limπ_comp_limLift` と `lim_ext` で両方向を証明する。
- 隣接射の核は H⁰(E, N⁻⁽ᵇ⁺¹⁾) なので零。合成の単射性から各 b から零段への制限 `TauCeti.ModuleTower.transitionOfLE` の単射性を得る。各段で同じ零段の切断を延長できれば、制限した解は一意性で一致する。`TauCeti.ModuleTower.mem_lim` でこの族を極限の元にする。制限の全射性は不要である。
- 積は二つの極の上限 a, c を固定し、出力の右端 b に対して入力をそれぞれ b+c と b+a まで取る。これで積の捨てた項は出力の b 次までに寄与しない。双線形な積をテンソル積上の線形写像に直し、制限との可換性から `limLift` で形式関数の積を作る。後で零段への射影を合成する。

## 3. 壁標準形と持ち上げ

### 標準化と降下

η = dζ、x = exp(2πiζ)、q = exp(2πiτ)、ω = dx/x = 2πiη。括弧は Ω[ω] による。Â = 𝒪(ℂˣ)⟦v⟧、G₀(x) = qx、G₀(v) = q[−n/2] x⁻ⁿv。𝒢 は d log v ∧ d log x を保ち、x mod v と v mod v² を固定する形式代入の群。

1. **適合座標。** 円筒上で法変数を v exp(∑[j > 0] uⱼvʲ/j) に替えて対数形式の単元を消す。先頭のずれ vʲ(a x∂ₓ + e v∂ᵥ) は x∂ₓa + je = 0 により Hamilton 関数 avʲ/j に対応する。加法的コサイクルを円筒で解き、次数ごとに補正する。族では多重円板との積で正則な解を得る。
2. **差分分解。** 正の重みで 1 − G₀ は単射、像は全 Sₘ との定数項対が零の部分。q[−j²/(2nm)] x⁻ʲvᵐ の添字が j + nm に移ることから、一周期の代表と補正を一意に決める。負の重みの全射性と核、零次の定数項条件も証明する。尾和と有限個の微分は少し広い閉円環のノルムで制御し、周期を含む正則パラメータへの依存、コンパクト一様連続性、双対数上の一次変形を扱う。
3. **共役。** hₘ ∈ Sₘ∨ とし、Hₛ は j/m = s の単項式に hₘ(σ[m, j mod nm]) を掛けた和。すべての実数 μ と GG₀⁻¹ ∈ 𝒢 に対して
   G = C[μ] G[μ] (h) C[μ]⁻¹、
   G[μ] (h) = (∏↗[μ < s ≤ μ+n] exp {Hₛ, ·}) G₀
   となる (C[μ], h) の一意存在を示す。積は各有限段で有限個の傾きに制限し、小さい傾きを左に置く。底の m 次と法座標を v で割った比の m 次を揃える。μ < μ′ のとき (μ, μ′] の積の逆による共役、切断点独立性、共役同値と列の一致の同値を示す。
4. **実現と降下。** `exists_wall_quotient` は任意の壁列 h と切断点 μ に対し、各厚みを `G[μ](h)` の整数冪で降下して標準形の塔を作る。`descend_normalization` は、指定した標準化の座標をもつ被覆同型に持ち上がり、境界の同定を保つ塔の同型が一意に存在することを示す。
5. **同型を被覆へ持ち上げる。** 境界を保つ塔の同型 f について、各段で被覆射が茎に誘導する同型を逆にたどり、底で恒等となる同型 L を構成する。各段の一意性から遷移との両立が従う。[`Cylinder.lift_boundary_iso`](../FormalNeighborhoods/Classification/Lift.lean) がこの持ち上げを与える。
6. **一次の標識を読む。** L の座標を (Z,V) とし、二つの枠を c, c′ とする。法成分を保つ条件は c′V₁ = c と同値である。実際、一次の試験写像を合成すると法方向の係数は V₁b になる。逆向きには b = 1 の試験写像を使う。標準形では c = c′ = 1 なので、[`Cylinder.normalJet_transport`](../FormalNeighborhoods/Classification/Transport.lean) によって `marked_iso_iff` の仮定が従う。
7. **同型類から双対空間へ。** 任意の二つの塔をそれぞれ標準形に移し、標識を保つ同型の存在と壁列の一致が同値であること、同型があれば一意であることを示す。`Quot.lift` で同型類上の写像を作る。任意の壁列の実現から全射性が従い、各行を正規化テータ基底における汎関数の値と読めば [分類定理](../FormalNeighborhoods/Classification/Theorem.lean) を得る。
8. **族。** `normal_form_family` は、標識と体積形式を正規化した正則な円筒作用の族に対し、各点で選んだ標準化の座標と壁係数がパラメータに正則に依存することを示す。

#### 円筒表示と有限代入

1. **被覆を引き戻す。** ℂ → ℂˣ → E の第二の被覆の局所逆を選び、1.4 の開制限を各シートに移す。遷移はシート番号の差で決まる。法束の引き戻しにはテータ因子の第一周期が 1 であることからフレームがある。留数 ω とこのフレームを固定して局所的に適合座標を作り、下記の加法的補正を行う。周囲の解析曲面の円筒近傍の存在は不要である。
2. **作用を比較する。** x = exp(2πiζ) で持ち上げた周期作用を、ζ と v の像の組で記述する。底座標の先頭を ζ + τ とし、底の補正と法座標の係数は 1 周期とする。正則係数には底座標のずれで有限 Taylor 展開を行い、法変数の像の冪を掛ける。積と合成を各有限段で確かめる。微分は ∂[ζ] = 2πiD、一次のずれは ζ 座標で x∂ₓ の係数の 1/(2πi) 倍である。整関数全体への作用を得てから周期部分に制限する。大域切断の抽象自己同型から局所射を推定しない。
3. **指数と極付き代入。** Hamilton 導分の指数を法次数で切り詰める。入力の最低次数が l なら次数 k には k − l 回までの反復が寄与する。極位数 a の分子 F に代入する場合、v ↦ vR に対し F の代入に R⁻ᵃ を掛ける。R は定数係数が非消滅なので形式的に可逆である。二つの代入では法座標の比が、第一の比と第二の比の引き戻しの積になる。G₀ による R = q[−n/2]x⁻ⁿ も含めて合成則を証明する。

#### 壁の標準化の証明手順

1. **有限段の Hamilton 流。** L = v∂ᵥ、D = x∂ₓ = (2πi)⁻¹ ∂[ζ]、{F, H} = LF DH − DF LH。`RingTheory.PowerSeries.Derivative` の `PowerSeries.coeff_X_mul_derivative` で L を次数の乗算にする。局所対数形式の保存を対数 Jacobian が 1 であることと同値にし、先頭次数で発散条件を得る。正次数 Hamilton 関数の有限直和を次数付き Lie 代数にし、`Algebra.Lie.Filtered.Exponential` の `TauCeti.AlgFiltration.quotientExpLieAction` に `IsPositiveGrading`、`IsFiltrationRaising`、`IsDerivationAction`、`DirectSum.Decomposition` と係数代数の `Module ℚ` 構造を渡す。`quotientExpLieAction_neg` と `factor_quotientExpLieAction` で逆と制限を得る。無限和は各商で有限和にしてから極限を取る。
2. **極を許した作用と留数。** 一つの商では `LinearAlgebra.End.Exp` の `Module.End.expAlgEquiv`、極付き加群では冪零な線形作用の指数を使う。`Module.End.map_exp` と `LinearMap.exp_bilinear_of_leibniz` で制限・括弧・異なる極範囲の積との両立性を示す。`RingTheory.LaurentSeries.Substitution.{Coordinate,Lattice}` の `TauCeti.LaurentSeries.substAlgEquiv`、`substAlgEquiv_mem_lattice_iff`、`derivative_substAlgEquiv`、`coeff_neg_one_substAlgEquiv_mul_derivative` は形式変数 v の座標変更と留数に使う。x の解析的 Laurent 展開とは役割を分ける。
3. **円筒上の自明化。** `Analysis.Complex.Cousin` の `TauCeti.exists_differentiableOn_sub_eq_of_cocycle` に、先頭のずれを円筒の開被覆上の加法的コサイクルとして渡す。解の差の向きを二重交叉で確認し、指数で補正する。族はパラメータを小さい閉多重円板に制限し、内部で正則な連続関数の上限ノルム閉部分空間の完備性を示して同じ定理を適用する。`Analysis.Complex.HolomorphicFunctions.DiscAlgebra` の `TauCeti.DiscAlgebra.analyticAt_mkD_of_analyticAt`、`analyticAt_extend_of_analyticAt` が一変数の移行に使える。評価の連続性と別々の正則性から同時正則性に戻す。局所解から得る壁係数は一意性で貼る。

4. **差分の三つの重み。** `Analysis.Complex.Laurent.{Basic,Expansion,Series}` の `TauCeti.circleLaurentCoeff`、`TauCeti.norm_circleLaurentCoeff_le`、`DifferentiableOn.hasLaurentSeriesOnAnnulus_compl_singleton`、`TauCeti.HasLaurentSeriesOnAnnulus.coeff_unique`、`exists_summable_norm_bound_on_closedAnnulus` を使う。d = nm とし、正側では 1 周期の整関数 R を Laurent 展開する。各剰余類 i で μ < j/m ≤ μ+n を満たす代表 j ≡ i mod d を一つ取る。規格化した単項式で G₀ は j ↦ j+d の移動なので、各剰余類の係数の総和を代表に集める。残りは総和が零であり、両端の尾和で R + K − G₀K = 壁 を一意に解く。代表の項を傾き順に並べ、σ との CT で各係数を抽出する。ζ のずれを分解したときは m/(2πi) を壁係数に掛けたものが右辺になる。零次は j ≠ 0 で 1 − qʲ で割り、定数は零に取る。

5. 負側は uⱼ = q[j²/(2d)] x⁻ʲv⁻ᵐ、G₀uⱼ = u[j−d]。右辺を ∑ⱼ rⱼx⁻ʲv⁻ᵐ とし、各剰余類で絶対値最小の代表を一つ固定し、そこで bⱼ = 0 を課し、bⱼ − b[j+d] = rⱼ q[−j²/(2d)] を両方向に有限和で解く。核は剰余類ごとの定数列で Sₘ に戻る。R⁻¹ ≤ ∣x∣ ≤ R、R > 1 で有限和の添字 i を ∣i∣ ≤ ∣j∣/2 と残りに分ける。前者は ∣q[(j²−i²)/(2d)]∣、後者は R′ > R² の Laurent 評価で抑える。代表を含む有限範囲を除き ∣i∣ ≤ ∣j∣。項数の一次増大と微分の多項式因子を吸収する。正側では可解条件を除いた後に両端でそれぞれ外向きの尾和を取る。∣i∣ ≥ ∣j∣ で係数を C(R′)^(−∣i∣) と Gaussian 因子 ∣q[(i²−j²)/(2d)]∣ の積で抑え、優級数の隣接項比を一様に 1 未満にする。`Analysis.Complex.CauchyIntegralPolydisc` の `TauCeti.analyticOnNhd_circleIntegral`、`analyticOnNhd_tsum_of_summable_norm` に必要なコンパクト一様評価を記録する。

6. **次数ごとの標準化と降下。** 周期代入が整関数係数と法次数ごとの一致を保ち、各先頭項で G₀ の代入と一致することを先に示す。重み m の共役補正の寄与を K − G₀K と計算して、差分分解の符号を揃える。底の m 次と法の m+1 次を確認し、切断点を越える積の逆で共役する。各段で有限リストを分割し、G₀ による傾きの n 移動を使う。均等被覆の局所逆の差である整数を重なりの各成分で取り、G[μ] (h) の冪を 1.4 で貼る。整数の加法則が三重交叉の条件を与える。二つの往復が恒等になることをそれぞれ証明する。標識を保つ二同型の最初の差は正次数で 1 − G₀ の核に入り零。1.5 の入力では局所 jet がこの共役を解析的な芽の有限展開に移すことも確認する。

**族の正則性。** `marked_normal_form` で各点の存在を得た後に `normal_form_family` を適用する。あらかじめ法座標を標識 c で合わせ、対数体積を留数 1 に揃えて適合座標に移す。後者の宣言ではこの枠で c = 1、体積の係数も 1 としている。G の各係数は (τ, t, ζ) に同時正則とする。μ を固定すると高さ M までのリストはパラメータによらない。低次数の合成、差分方程式の左右の尾和、代表の抽出をこの順に行い、B と h の各係数の正則性を得る。各点での一意性で局所解が一致する。この手順で任意の有限高さの正則族を処理する。

#### 定数項の不変性と最初の全射

CT を円筒の Laurent 展開の x⁰v⁰ 係数とする。G₀ はこれを保つ。L と D の微分の定数項は零であり、部分積分から CT{U,V} = 0 を得る。極位数 a の分子 F では v⁻ᵃF の CT は F の vᵃ 係数を ζ ↦ ζ+1 に沿って平均した値である。また vᵃ{H,v⁻ᵃF} = {H,F} + a(DH)F となる。これを積分し、正次数 Hamilton 関数の指数の非定数項が CT に寄与しないことを示す。適合座標の変更は先頭項を消す操作の反復により各段で有限個の流の積になる。従って周期作用と座標変更の両方が CT を保つ。

V₀ ≃ ℂ。f ∈ S₁ について F₋ = f v⁻¹ とすると (G − 1)F₋ は負次数をもたず、定数項も零。従って (1 − G₀)w = [(G − 1)F₋]₀ を解ける。F₋ + w は V₁ に属し、解の差は定数である。これが 0 → ℂ → V₁ → S₁ → 0 の全射性の証明である。ここで [ ]₀ は v⁰ 係数であり、さらに x⁰ を取った CT とは区別する。

### 有限の厚みと双対性

V[M] は法次数 −M から 0 を残す。円筒では GF − F ∈ I で十分である。𝒜̂[M] の円筒表示では全次数で GF = F を課す。この差が標準射影、持ち上げ判定、射影比較の仮定を決める。

1. Cartier 因子の長さ 1 の分解と随伴から ω[Y[M]] = K[X] ((M + 1)E)∣Y[M] ≃ ℒ[M]。H¹(𝒪[Y[M]]) → H¹(𝒪[Y[M−1]]) は全射で核は H¹(N⁻ᴹ)。双対の包含は局所生成元を v 倍する写像である。
2. トレースと積による完全対を構成し、
   H¹(Y[M], 𝒪[Y[M]])∨ ≃ V[M]、
   H¹(X, I/Iᴹ⁺¹)∨ ≃ V[M]/ℂ、
   0 → V[M−1] → V[M] → S[M] → 0（M > 0）を示す。円筒の二項複体で計算する場合、その核・余核と層のコホモロジー、連結写像、トレースとの比較を含める。次元の一致だけでは対の符号が決まらない。
3. trunc[M] ∶ 𝒜̂[M] → V[M] は常に単射。高さ 1 ≤ j ≤ M の最高次係数 𝒜̂ⱼ → Sⱼ がすべて全射という条件を (L[M]) とする。これは trunc[M] が同型であることと同値。片方向では最高次を合わせて極位数を下げ、逆方向では上位の係数が零であることを関数へ戻す。
4. **V[M] に代表の積を入れない。** 捨てた v と相手の v⁻¹ が定数を作る。積は実際に持ち上げた関数を掛けてから切り詰める。解析的な芽や射影曲面の関数を使うときは、それぞれの最高次係数の全射性を別途示すか仮定する。

### 層のコホモロジーを差分で計算する手順

**利用**　`Geometry.Manifold.Complex.StructureSheaf.Dolbeault` の `TauCeti.dolbeaultSequence`、`dolbeaultSequence_exact` を係数ごとに使う。`isZero_cechCohomology_one_holomorphicStructureSheafModules` は Čech 群についての結果である。導来関手の H¹ と連結写像には以下の分解を用いる。

**証明手順**　壁の標準化の円筒自明化と差分分解を使う。以下では X 上の有限商のコホモロジーは同じ台 E 上で取る。壁の一意性は不要。

1. **周期作用の短完全列。** p ∶ ℂˣ → E、ℱ を有限個の法次数を残した層、ℱ̃ を円筒での表示とする。加法群の層として
   0 → ℱ → p∗ℱ̃ ──(1 − G)→ p∗ℱ̃ → 0
   を証明する。局所的にシートを整数で番号付けし、遷移で同じ空間に移して、零番の値を固定し両方向に差分を解く。核は降下条件。底を動かす G について 𝒪[E] 線形性を要求しない。
2. **押し出した層の高次消滅。** 円筒上の各係数に滑らかな関数と (0,1) 形式の二項分解を使う。開集合の逆像は平面の開集合なので `Analysis.Complex.Wirtinger.DolbeaultLemma` の `IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq` を滑らかな係数に適用でき、押し出しても完全。`Geometry.Manifold.PartitionOfUnity.Complex` の `TauCeti.exists_locallyFinite_finsum_complex_eq_one` を底で取り、引き戻して掛ける。台と局所有限性を確認し、`Topology.Sheaves.Fine` の `TopCat.Sheaf.IsFine.of_iso`、`TopCat.Sheaf.IsFine.subsingleton_H_of_pos` を加法群に忘れて使う。大域でも同じ解法が使えるので長完全列から押し出しの全正次数が消える。
3. **差分の余核と一次コホモロジー。** `CategoryTheory.Sites.SheafCohomology.LongExactSequence` の `CategoryTheory.Sheaf.H.exact_map_δ`、`exact_δ_map`、`δ_surjective` を使い、H⁰ = ker(1 − G)、H¹ = coker(1 − G)、Hⁱ = 0 (i > 1) を得る。スカラー乗法と短完全列の射への自然性を証明して複素線形同型に上げる。二項複体の連結写像は持ち上げ F̃ に (1 − G)F̃ を施す。分解間の比較で符号を固定し、境界で 1 を表すコサイクルのトレースが +1 であることを別途検査する。
4. **極を許した切断との完全対。** 線束の各次数で壁の標準化の差分分解を使い、非零次数ではテータ基底と双対単項式、零次では 1, 1 が双対になることを示す。K を A[M] のコチェイン、F を V[M] の元として CT(KF) を取る。K に (1 − G)R を足したときの差は CT(R(F − G⁻¹F)) = 0 であり、F の代表変更も正次数に入る。H¹(𝒪[E]) → H¹(ℒ[M]) は負次数の差分の全射性から全射で、CT により生成元が残る。これでトレースを固定し、制限と包含が随伴になることを証明する。V₀ から帰納し、S[M] の切断を極の先頭に置いて下位の負次数の差分を解く。零次の可解条件は CT 不変性で満たす。二つの短完全列を対で結び、両端の同型から中央の同型を得る。局所 Cartier 分解での生成元と留数でこのトレースを照合する。`AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality` の整曲線に対する双対性を非被約な厚みには適用しない。
5. **切り詰めが同型になる条件。** 有限段での完全列を使い、M に関する帰納で同値の両方向を証明する。切り詰めの単射には H⁰(I) = 0 だけを使う。

### 微分と標準射影

τ, G₀ を固定する。Ġ G⁻¹ = ad[K]、Ċ C⁻¹ = ad[R] とし、壁の変分を L[ḣ] と書く。正次数 Hamilton 関数を回収してから打ち切り、K = C L[ḣ] + (1 − G)R を証明する。高さ M までの K ↦ ḣ の全射性、核が (1 − G)(vÂ/vᴹ⁺¹Â) であること、円筒の高次消滅と巡回群の二項複体による
H¹(X, I/Iᴹ⁺¹) ≃ ⨁[1 ≤ j ≤ M] Sⱼ∨ を示す。

CT は x⁰v⁰ の係数。F ∈ V[M] に対して CT(((1 − G)R)F) = 0 は R(G⁻¹F − F) ∈ I から従う。周期の生成元に 1 を送る類のトレースを 1 として Serre 対と定数項対を揃える。次を満たす線形同型 p ∶ V[M] → S[≤M] の一意存在が目標である。

```text
p₀(F) = CT(F)
∑[1 ≤ j ≤ M] ḣⱼ(pⱼ(F)) = CT(KF)                                      (1)
```

厚みの包含と両立し、各次数商で恒等となること、傾きごとの係数抽出公式との一致まで示す。同傾きの可換性、左側の因子を対の反対側に移す操作、周期代表変更時の正次数誤差を個別に検査する。(L[M]) の下で初めて p ∘ trunc[M] の逆から標準持ち上げを得る。合計高さ ≤ M で定数を含む積 α とその随伴次数の積を示す。

**証明手順**

1. **変分の核と像。** `PowerSeries.subst_add_of_sq_eq_zero`、`TauCeti.infinitesimalSubstAlgEquiv_apply` で双対数上の代入を展開し、底移動の Taylor 項を足す。法変数の定数項零と一次係数固定を直接確認する。`TauCeti.FormalCoordinate.Jet.substAlgEquivMulEquiv` の被約性仮定は双対数では満たせない。順序積を複素直線上で微分し、各指数は有限和として一項ずつ微分する。同傾きの Hamilton 関数の括弧は零なので各指数の微分をその指数と変分導分の積にできる。積の Leibniz 則から ε² = 0 での一次項と一致させる。正次数で Hamilton 関数から導分への写像が単射であることを使う。与えた K には (1 + ε ad[K])G を標準化する。逆に任意の ḣ には K = C L[ḣ] を取れる。ḣ = 0 の場合の式と、共役による変分に対する一意性が核の両包含を与える。

2. **標準射影の構成。** 変分が誘導する商の同型を双対化し、有限段の完全対と合成することで、定数の分裂を p₀ で与える。変分の Hamilton 関数は整関数係数をもち、正次数かつ 1 周期であることを有限積の式から示す。各壁の左側の流の積を CT 不変性で F 側に移し、同傾きの壁と変分の括弧が零であることから、その傾きの流も F 側に移せる。残る変分単項式との積の定数項を取り、標準形の代表に対し
   pₖ(F) = ∑[0 ≤ a < nk] q[−a²/(2nk)] [xᵃv⁻ᵏ] (W[a/k,μ] F) σ[k,a]
   を示す。W[t,μ] は切断点を μ から t に変える作用で、t > μ なら (μ,t] の順序積の逆、逆向きは逆作用。一般の G では先に C[μ]⁻¹ を作用させる。次数商で恒等であることから三角に逆を取る。全傾きで指定係数をもち CT も一致することを標準持ち上げの判定に使う。

**切断点と端点の扱い。** `standard_slope` では k > 0、j ∈ ℤ/(nk) ごとに μk < p ≤ (μ+n)k かつ p ≡ j を満たす唯一の整数 p を取る。p < 0 も許す。傾きが p/k 以下の因子を小さい順に負の流で分子に作用させる。これは小さい傾きを外側に置いた積の逆である。端点 p/k の壁は試験単項式と括弧が零なので、端点を含めても抽出値は変わらない。`TauCeti.twistedFourierCoeff 0` で分子の次数 M−k の第 p 係数を取り、q[p²/(2nk)] で割る。窓をまたぐ代表変更では W[t+n,t] = G₀ G[t]⁻¹ と G₀(xᵖv⁻ᵏ) = q[p+nk/2] xᵖ⁺ⁿᵏv⁻ᵏ が規格化の差を相殺する。

**持ち上げと積。** `standard_graded` を分子 F ↦ vF に適用し、M を上げても低い成分が変わらず、新しい最高次が零になることを示す。M = 0 では平均が定数そのものになる。`IsProjectedProduct` は各高さ j ≤ a+b の任意の入力に対する全分子の一意存在と、任意の二つの持ち上げでの積公式を要求する。全分子を掛けてから射影する。定数入力はスカラー倍、出力高さ a+b は切断の積 M[a,b] である。高さ c を得るのに必要な法次数の和は a+b−c なので、標準化の帰納からその係数が同じ重みの多項式になる。

**解析的な芽との照合。** 1.5 の分子を円筒に展開すると周期作用の下で不変であり、同じ有限順序積と係数抽出が使える。一般の V[M] については GF ≡ F mod I から (1) を示す。

### 交代形式、復元、比較

X 上の完全列 0 → I/Iᵇ⁺¹ → I⁻ᵃ/Iᵇ⁺¹ → I⁻ᵃ/I → 0 の連結写像を δ[a,b] とする。中項を Y[b] 上の加群と仮定しない。F ∈ V[a], H ∈ V[b] に対し、微分を 1 − G として

```text
Π[X] (F,H) = −⟨δ[a,b] F, H⟩ = CT(((G − 1)F)H)
```

右辺では円筒上で F, H を任意に持ち上げて計算する。H の代表変更は (G − 1)F ∈ I から消え、F の代表変更 U ∈ I は CT(U(G⁻¹H − H)) = 0 から消える。交代性には持ち上げた積の CT 不変性を使う。CT(FH) 自体を二つの商の対として定義する必要はない。

代表と極の上限に依存せず、定数を消す交代形式になる。交代性には (GF − F)(GH − H) の定数項が零であることを使う。`IsPoleJet h μ a b` では vᵃ 倍した分子を a+b 次まで残し、順序積による不変性を vᵃ⁺ᵇ⁺¹ を法として課す。b = 0 が極部分である。`formal_lift_iff` では有限段と全段の双方で、二解の一致と存在の判定を別々に示す。Π[X] (F,V[b]) = 0 とこの一段への延長可能性が同値である。すべての b で消えれば延長の一意性から制限が両立し、形式関数を得る。

[f,g] ω = b g df − a f dg、βₘ ∶ ⨁[a+b=m, a,b>0] (S[a] ⊗ S[b]) → Sₘ をこの括弧、Qₘ = coker βₘ = HP₀(S)ₘ とする。m ≥ 2、a + b < m の全正整数対で障害が消えるとき、和が m の対は最高次係数に降りる。高さ m 以上の壁を消した X[<m] と V[a], V[b] を同一視し、低次消滅を移してから

```text
πₘ(X) = πₘ(X[<m]) + βₘ∨ hₘ                                           (2)
```

を示す。復元の右辺 −πₘ(X[<m]) は低次変数の重み m の多項式。これが ker βₘ 上で消えることが可解性と同値で、解全体は Qₘ∨ 上のアフィン空間。二近傍で高さ m 未満の列が一致し双方に (L[m−1]) があれば h′ₘ − hₘ ∈ Qₘ∨。m = 1 は Q₁ = S₁ から直接従う。

**証明手順**

1. **延長の必要十分条件。** 差分による一次コホモロジーの計算と有限段の完全対を同じ δ に適用する。有限段での繊維の差は H⁰(I/Iᵇ⁺¹) に属する。唯一の解を制限して一致させる。全 a, b の障害消滅と全高さの (L[M]) の同値をここで確定する。
2. **最高次の壁の寄与。** G − G[<m] の最低上昇次数は m。高さ m の壁一つだけが残るため、CT の部分積分で導分を相手側に移し、極を払う式 vᵃ{H,v⁻ᵃF} = {H,F} + a(DH)F も用いて (2) の正号を得る。a,b < m なので V[a], V[b] の同一視に hₘ は要らない。先頭係数の核を片方ずつ下げて低次消滅を使う。
3. **復元の解空間。** 括弧は `TensorProduct.lift` と有限直和から線形写像 βₘ にし、`LinearMap.range` でその像を取って Sₘ を割る。`LinearMap.range_dualMap_eq_dualAnnihilator_ker` を βₘ に適用し、双対写像の像が核の零化空間に等しいことを示す。壁の標準化の線形解法で各段の核成分を零に固定し、重みが足し合わされることを帰納する。以下の係数恒等式も同じ最低次数の計算から取り出す。

**形式係数環での恒等式。** a + b = m、F₀ = fv⁻ᵃ, F′₀ = gv⁻ᵇ は G₀ 不変、U = F₀ + O(v¹⁻ᵃ)、K⁽ᵐ⁾ は一周期の高さ m の壁の和とする。

```text
CT(F′₀(G − 1)U) = CT(F′₀(G[<m] − G₀)U) + CT(K⁽ᵐ⁾ {F₀, F′₀})
```

**共通の証明。** `wall_constant_term` は可換 ℚ 代数 R、導分 D、加法写像 ct ∶ R → A、環自己同型 ρ、単元 t を取る。A は加法可換群でよい。ct ∘ D = 0、ct ∘ ρ = ct とする。G₀ は係数に ρ を作用させ、v を tv に送る。分子 U の次数 j の係数は tʲ⁻ᵃ ρ(Uⱼ) に移る。仮定は f = U₀、ρ(f) = tᵃ f、ρ(g) = tᵇ g である。U 自身の不変性、g を先頭とする極部分の存在、(L[M]) は不要である。

1. `flow` の導分は L(H) D(U) − D(H)(L(U) − aU) である。壁 H の定数係数は零なので各適用で次数が一つ以上上がる。`PowerSeries.trunc` を m で適用して次数 m 以上を除く。リストの順序は保つ。
2. 元の反復と切った反復の差を一因子ずつ置き換えて展開する。一因子は m 以上、他は各々 1 以上次数を上げる。次数 m には反復回数 1 の差だけが寄与する。リスト長の帰納により、K を全壁の次数 m の係数の和として、差の次数 m は mK Df + a(DK)f となる。
3. g を掛け、ct(D(Kfg)) = 0 を使うと ct(K(b g Df − a f Dg)) が残る。差し引いた G₀ の項では g tᵇ ρ(Uₘ) = ρ(g Uₘ) を使う。これで等式の符号と係数が決まる。

| 特殊化 | R と D | ρ と t | ct |
|---|---|---|---|
| 解析円筒 | 周期 1 の整関数環、D = (2πi)⁻¹∂ζ | ζ ↦ ζ+τ、t = q[−n/2] x⁻ⁿ | 実周期上の積分 |
| 形式 Tate 展開 | 𝒪_q、D = x₀∂ₓ₀ | x₀ ↦ qx₀、t = c x₀⁻ⁿ | x₀⁰ の係数、値は `ℂ((q))` |

解析側は整関数の部分代数への制限で導分の Leibniz 則を得る。全関数型に拡張した `deriv` に無条件で Leibniz 則を使わない。形式側では q を形式変数とし、c は `ℂ((q))` の任意の非零元とする。𝒪_q は、複素係数で全整数 l に対する x₀ ↦ qˡx₀ の後で任意の q 次数以下に現れる項が有限個の Laurent 展開とする。この条件を和・積・D・ρ とその逆が保つことから始める。高さ m 以下の壁だけを並べれば十分で、固定した次数に無限個の傾きを作用させる必要はない。

**余核への移行。** `thetaBracket_mem` では変換因子を微分して現れる二項が相殺する。各括弧が Sₘ に入ることを確認し、`thetaBracketSpan` と βₘ の像が一致することを純テンソルの生成性で示す。m > 0 ではテータ基底から有限次元性を商にも移し、finrank が零なら商が零と結論する。`polarPair_wall_difference` を高さ m 未満が一致する二列に適用するとき、切断点を揃え、両方に (L[m−1]) があれば両方の対が零になる。差はこの像を消すので商に因子化する。これが `first_wall_difference` である。

**剛性。** n ≥ 5 では m ≥ 2 の全ての高さで括弧の像が Sₘ 全体になる。全高さで持ち上げ可能な二列の高さ 1 が一致すれば、`first_wall_difference` の与える差は帰納的に全て零となる。これが `liftable_rigidity` である。高さ 1 の任意の値に対する存在までは主張しない。

### 関連結果　楕円錐の変形と実現

全高さで持ち上がる列の集合を ℳ[τ]、その上の評価 h ↦ hₘ(f) が生成する代数を D[τ] とする。境界と法束の同一視を固定し、拡大作用で割らない。

| dim Qₘ | m = 1 | 2 | 3 | 4 | 5 | 6 | m > 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| n = 1 | 1 | 2 | 2 | 2 | 1 | 1 | 0 |
| n = 2 | 2 | 3 | 2 | 1 | 0 | 0 | 0 |
| n = 3 | 3 | 3 | 1 | 0 | 0 | 0 | 0 |
| n = 4 | 4 | 2 | 0 | 0 | 0 | 0 | 0 |
| n ≥ 5 | n | 0 | 0 | 0 | 0 | 0 | 0 |

- **低次数。** n = 1, 2, 3, 4 の切断環の生成元の重みは順に (1,2,3), (1,1,2), (1,1,1), (1,1,1,1)、関係式の次数は (6), (4), (3), (2,2)。この完全交叉表示、曲線が自由な商の開集合に入ること、Euler 列と法束列を正当化し、可換代数の一次変形空間 T¹[−m] ≃ Qₘ∨ を示す。双対写像の像が括弧の像と一致することを両包含で証明する。sⱼ = dim Sⱼ を負次数で零とし、∑[λ] s[deg F[λ] − m] − ∑ᵢ s[wᵢ − m] から表を得る。

- **高次数。** n ≥ 5, m ≥ 2 は、切断を楕円関数に移して括弧の全射性を示す。
- **具体的な族。** 以下は 1 ≤ n ≤ 4 に限定する。変形の斉次代表 P[λ,m] を選び、重み 1 の s と方程式 F[λ] + ∑ₘ sᵐ P[λ,m] (tₘ) = 0 で Zₜ を構成する。整性、境界での滑らかさ、対数標準束の自明性、豊富な Cartier 因子 E、全高さでの大域切断の全射性を示す。
- **重み付き多項式による実現。** s ↦ λs は Z[(λʲ tⱼ)ⱼ] → Zₜ に向かう。双対数上で壁の標準化と関係式の一次係数を比較し、持ち上げ判定と合わせて対角の線形同型を得る。t ↦ h(Zₜ) が ⨁[m > 0] T¹[−m] → ℳ[τ] の全単射で、順逆とも各高さで重み付き多項式、局所的に正則な表示と代表の選択に対し τ に正則であることを示す。これから D[τ] の重み m の生成元数が dim Qₘ の多項式環であることと、任意の許容列の実現を得る。

#### 楕円錐の変形の証明手順

1. **極の位数による基底。** `Analysis.SpecialFunctions.JacobiTheta.Product` の `TauCeti.jacobiThetaThree_eq_zero_iff`、`deriv_jacobiThetaThree_ne_zero_of_eq_zero` で t = θ₃(πζ, τ) の唯一の零 p = (1 + τ)/2 が単純と分かる。X = ℘(ζ − p), Y = ℘′(ζ − p)/2、A = −g₂/4, B = −g₃/4 と置く。`Analysis.SpecialFunctions.Elliptic.{AdditionTheorem,Uniformization,Weierstrass.Order}` の `PeriodPair.hasDerivAt_weierstrassP`、`hasDerivAt_derivWeierstrassP`、`equation_weierstrassP`、`weierstrassCurve_Δ_ne_zero`、`weierstrassCurve_Δ`、`meromorphicOrderAt_derivWeierstrassP` と mathlib の `PeriodPair.order_weierstrassP` で
   X′ = 2Y, Y′ = 3X² + A, Y² = X³ + AX + B, 4A³ + 27B² ≠ 0
   を得る。レベル d > 0 で tᵈ に 1, Xⁱ (i ≥ 1), XⁱY (i ≥ 0) のうち極の位数が d 以下のものを掛ける。除去可能特異点を埋め、異なる極位数 0, 2, …, d で独立性、`TauCeti.finrank_thetaSections` で生成を示す。

2. **次数 5 以上の括弧の全射性。** n ≥ 5 なら W(f,g) = fg′ − gf′ を上の有理関数部分で計算する。共通因子 tⁿ の微分は相殺する。異なる極位数 a,b ∈ {0, 2, …, n} で a + b = 2, …, 2n − 1 をすべて作れる。n = 5 を列挙し n を一つ増やすとき上端の二つを補う。先頭係数は a − b に比例し、極位数 3, …, 2n が得られる。残る 1, X は
   ```text
   W(1,XY) − 5W(X,Y) = 8AX + 12B
   3W(Y,X²) − W(X,XY) − (8A/3)W(1,Y) = 12BX − (8/3)A²
   ```
   の係数行列の行列式が判別式の非零定数倍であることを使う。ここで切断としての W は関数部分の W に t²ⁿ を掛けたものとする。m > 2 では u ∈ S[m−2] に対し
   [f,gu] − [g,fu] = −m u W(f,g)/(2πi)
   を切断で示す。S₂ S[m−2] の線形包が Sₘ であることは、二つの極位数集合の和が 0, 2, …, nm を覆うことから従う。括弧の像をイデアルと仮定しない。

3. **切断環の表示。** `MvPolynomial.weightedGradedAlgebra` から切断環への評価を、次の表の各行で構成する。

   | n | (U,V,Z) または (U,V,Z,W) | 関係式 | 標準単項式の指数制限 |
   |---|---|---|---|
   | 1 | (t,t²X,t³Y) | Z² = V³ + AU⁴V + BU⁶ | Z < 2 |
   | 2 | (t²,t²X,t⁴Y) | Z² = UV³ + AU³V + BU⁴ | Z < 2 |
   | 3 | (t³,t³X,t³Y) | UZ² = V³ + AU²V + BU³ | V < 3 |
   | 4 | (t⁴,t⁴X,t⁴Y,t⁴X²) | V² = UW, Z² = VW + AUV + BU² | V,Z < 2 |

   最終列は変数の指数の上限を表す。モニックな関係で順に除算する。n = 4 では Z を先に減らす。残る単項式が各高さで極の位数による基底に一対一に移ることから核も決まる。正則列はモニック性で証明し、`RingTheory.GradedAlgebra.HilbertSeries.RegularSequence` の `TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular` でも次数別次元を得られる。

4. **斉次な一次変形。** S = P/I、P を重み付き多項式環とする。`RingTheory.Extension.SquareZero.{Basic,Pushout}` の `TauCeti.SquareZeroExtension`、`TauCeti.Exal`、`TauCeti.SquareZeroExtension.pushout` と `Ideal.cotangentEquivIdeal` を用いる。P/I² を次数 −m の写像 I/I² → S で押し出し、重み m の ε を入れる。ker(ε·) = im(ε·) と斉次基底の持ち上げから双対数上の自由性を示す。逆に平坦な変形で座標を持ち上げて関係式を評価するとこの写像を回収できる。座標選択の差が導分であり、その像が Jacobian の像であることを両方向に示す。こうして
   T¹[−m] = coker(⨁ᵢ S[wᵢ−m] ──(∂ᵢF[λ])→ ⨁[λ] S[deg F[λ]−m])
   を得る。`Algebra.Extension.cotangentComplex_mk` は余法束から微分への写像の計算に使う。

5. **変形空間の双対と括弧の余核。** ここでは N(d) を N の d 乗として、ℬ = ⨁ᵢ N(wᵢ)、𝒟 = ⨁[λ] N(deg F[λ])、𝒦 = ker(ℬ → 𝒟) とする。下記のチャートで Jacobian の全射性と 0 → 𝒪 → 𝒦 → T[E] → 0 を確認する。T[E] ≃ 𝒪 なので −m で捩ると H⁰(𝒦(−m)) = 0。よって上の Jacobian は大域切断上で単射。長完全列で余核を H¹(𝒦(−m)) → H¹(ℬ(−m)) の核に移す。Euler 射の双対 ∑ᵢ wᵢxᵢgᵢ は Sₘ へ全射なので、H¹(𝒪(−m)) → H¹(ℬ(−m)) は単射。従って余核の双対は Sₘ を ∑ᵢ wᵢxᵢgᵢ = 0 を満たす組の ∑ᵢ gᵢ dxᵢ/ω で割ったものになる。ここで用いる随伴性は各線束の CT 対と乗算で証明する。

   `RingTheory.MvPolynomial.WeightedHomogeneous.Derivation` の `MvPolynomial.IsWeightedHomogeneous.derivation_eq_nsmul` を使う。Euler 条件を微分すると m ∑ᵢ gᵢ dxᵢ/ω = ∑ᵢ [xᵢ,gᵢ]。逆に f, g の斉次多項式の持ち上げから gᵢ = b g ∂ᵢf − a f ∂ᵢg を取れば Euler 条件と所要の微分式を得る。表は s₀ = 1, sⱼ = nj（j > 0）を代入し、最大関係次数を超える範囲も証明する。

6. **重み付き射影曲面の構成。** s を加えた環で s = 0 への還元が上記正則列であることを使う。各段で sx = Fy を還元すると s ∣ y なので次の商でも s は正則。F の零因子も還元で順次 s で割れ、次数有界性で消える。随伴次数環から整性を得る。`AlgebraicGeometry.Proj.basicOpenIsoSpec` で U ≠ 0 を Weierstrass アフィン式に移す。以下は s = 0 での曲線の式であり、曲面では必ず変形項を戻す。無限遠では順に次の式を使う。

   - n = 1 は D₊(VZ) 上の次数一単元 T = Z/V、u = U/T, v = V/T² = Z/T³ で v² = v³ + Au⁴v + Bu⁶。点 (0,1) で v 微分は −1。
   - n = 2 は V = 1 で z² = u + Au³ + Bu⁴。n = 3 は Z = 1 で u = v³ + Au²v + Bu³。n = 4 は W = 1 で v² = u, z² = v + Auv + Bu²。原点で必要な階数を確認する。

   これらと s ≠ 0 で全体を覆う。各開集合で次数一単元により周囲の重み付き射影空間を滑らかなアフィン開集合で表示する。s ≠ 0 では s 自身を用いる。境界での局所パラメータと ζ − p の比が単元であることを確認し、テータ切断による解析的同型と 𝒪(1)∣E ≃ N を得る。`AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus` の `TauCeti.AlgebraicGeometry.InvertibleSheaf.isEffectiveCartier_zeroIdealSheaf` を s に使う。`AlgebraicGeometry.ProjectiveSpectrum.Veronese` の `AlgebraicGeometry.Proj.veroneseIso` と `AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.{Veronese,Ample}` の `AlgebraicGeometry.Proj.pullbackVeroneseTwistingSheafIso` で全重みの最小公倍数の Veronese に移る。有限型性から mathlib の `AlgebraicGeometry.ProjectiveSpectrum.Proper` で固有性とコンパクト性を得る。変数の冪で次数一被覆を作り `AlgebraicGeometry.Proj.isAmple_twistingSheaf` を適用する。局所単元によるテンソル冪同型と `AlgebraicGeometry.LineBundle.Ample` の `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pow_iff` で豊富性を戻す。

   `AlgebraicGeometry.Modules.Differentials.Forms.Adjunction` の `AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.adjunctionLineBundle` を滑らかな周囲で使う。特異点を許す曲面では局所完全交叉の Koszul 分解の最上 Ext と遷移行列式を計算し、双対化層の次数 ∑[λ] deg F[λ] − ∑ᵢ wᵢ − 1 = −1 を得る。滑らかな境界近傍で `adjunctionLineBundleIsoDifferentialForms` に合わせる。すべての境界切断は斉次式で表せるので同じ式を曲面に制限して持ち上げる。

#### 重み付き錐の境界と全次数の座標

**証明の順序。** `weighted_boundary` は任意の斉次方程式 G とその `PoleReesPresentation` について独立に証明する。ここでは変形パラメータによる分類を使わない。s は重み 1 の斉次化変数である。

1. **次数を保つ。** `kernel_eq` は斉次式ごとの主張である。環全体の核を取るには補助変数 T を付け、s ↦ vT、xᵢ ↦ Lᵢ Tʷⁱ とする。Lᵢ は `P.lifts i` である。異なる次数の相殺が起きないので核は (G)。係数を整関数環の形式冪級数に制限すれば整域であり、(G) は素イデアルで s はその外にある。全関数環は零因子をもつためこの推論に使わない。
2. **任意の表示に移す。** `ThetaCone` は最小表示を要求しない。標準表示の結果を使うときは、正次数イデアルをその二乗で割り、極小生成元を選ぶ。余分な生成元は同じ重みの多項式との差に替えて消去する。関係式は余次元個であり、次数付き多項式環の完全交叉の正則列になる。重みの総和が関係式の次数の総和に等しいことは、標準表示の表からも、Hilbert 級数 1 + n t/(1−t)² の t ↦ 1/t による不変性からも従う。
3. **境界の軌道。** x(ζ) = (xᵢ(ζ))ᵢ とする。正の十分大きい連続した二次数の切断の比で次数一の枠を作る。各点で同時に消えない切断を選べ、安定化群は自明である。十分高い次数の射影埋め込みで軌道を分離する。原点を除く R = 0 の解は cʷ x(ζ) の形で、x(ζ′) = cʷ x(ζ) は ζ′ = ζ+ℓ、c = gℓ(ζ) と同値になる。gℓ は `Data.factor`。これで軌道と法束の両方を固定する。
4. **各 jet の逆を作る。** s = 0、y = x(z) の上で G(s,y) = 0 を解く。未知量は Z₀ = z、V₀ = 0、u₀ = 1 として s = uV、yᵢ = uʷⁱ Lᵢ(Z,V) である。次数 l を一つ上げると s の残差で Vₗ が決まる。その寄与を引いた y の残差は R の Jacobian の核に入り、x′(z) と (wᵢ xᵢ(z))ᵢ がその基底なので Zₗ, uₗ が一意に決まる。階数は前項の局所埋め込みと軌道の自由性から出す。局所的に非零な小行列式で解き、一意性で貼れば任意の開集合上で係数の正則性を保つ。逆向きは G(v,L) = 0 の代入と斉次性から従う。
5. **標識を照合する。** 逆座標は制限と可換であり、u が枠の変更、V が法座標である。Lᵢ の極付き不変性を使うと被覆生成元によって各 Lᵢ は同じ法倍率の wᵢ 乗だけ変わる。この作用を枠の変更で割ると指定の壁列 h の円筒表示を得る。有限 jet の主張から、次の貼り合わせによって解析空間の図式の同型を作る。

**変形族に使う順序。** `jacobian_cokernel` で得る双対空間の次元を用い、Jacobian の像を法とする基底を選ぶ。その斉次多項式代表 P とパラメータ t から `weightedDeformationEquations` で G を作る。各項は次数 eⱼ で、s = 0 では Rⱼ に戻る。次の二方向を区別する。

- **構成。** G の射影曲面から出発し、下記の局所解析化と壁の標準化で h = h(Zₜ) を作る。ここでは `PoleReesPresentation` を仮定しない。斉次切断の制限で Lᵢ を得る。任意の極分子の先頭項を次数 m の斉次式で実現し、差を v で割って次数 m−1 に帰納すれば `image_eq` が従う。斉次式が消える場合は s = 0 で R の関係式に落ちる。その関係を G で引いて s で割り、次数を下げて `kernel_eq` を得る。
- **識別。** 同じ G に別の壁列 h′ の表示が与えられたら、`weighted_boundary` の局所逆を両方に適用する。境界と法束を固定した同型が得られ、`marked_iso_iff` から h′ = h となる。以下の実現写像の全単射性と合わせ、`exists_weighted_deformation` の二つの同値が従う。これで初めて任意の許容列 h から B(h) で t を復元できる。

#### 射影曲面から形式近傍への写像

1. `AlgebraicGeometry.AdicThickeningSystem.{Basic,FormalCompletion,GlobalSections}` を使う。スキーム Z と境界のイデアル層 J から `AlgebraicGeometry.Scheme.formalCompletion Z J` を取る。これは `TauCeti.AlgebraicGeometry.AdicThickeningSystem` である。`AlgebraicGeometry.Scheme.formalCompletion.ker_toScheme` で第 M 段の核が Jᴹ⁺¹ であることを得る。`subschemeIsoLevelZero` で境界を合わせ、`mapIso` でイデアルを保つ同型を移す。環の逆系には `TauCeti.AlgebraicGeometry.AdicThickeningSystem.globalSectionsDiagram` を使う。
2. 極の上限 a に対して可逆層 𝒪(aE) をこの系に引き戻す。アフィン開集合 Spec R 上の有限表示層には `AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.CompletionSections` の `AlgebraicGeometry.Scheme.formalCompletion.completionFunctorSectionsTowerIso` と `completionFunctorSectionsLimEquiv` が使える。前者で各商と制限、後者で加群の adic 完備化と切断の極限を同定する。この局所結果を射影曲面全体の大域切断に直接適用しない。

3. **解析化する方程式を指定する。** 境界に会う各次数一の自明化で、次数一単元 T により v = s/T とし、非斉次化した全方程式を Fₜ と書く。分母の逆元は変数 r と式 rD − 1 で加える。第 M 段の多項式イデアルは 𝔞[M] = (Fₜ, vᴹ⁺¹) とする。`Geometry.ComplexAnalyticSpace.Affine.{Scheme,ClosedImmersion,BasicOpen,Completion}` を使い、`Ideal.toComplexAnalyticSpace` を 𝔞[M] に適用する。𝔞[M+1] ⊆ 𝔞[M] に `TauCeti.affineClosedInclusion` を適用し、`affineClosedInclusion_comp` で各段の合成を得る。根基を取ると全段が同じ曲線になってしまう。
4. **開集合で貼る。** `Ideal.basicOpenProjection` と `Ideal.isPullback_toSpecQuotient_basicOpenProjection` を分母が消えない開集合に適用する。共通の局所化で xᵢ/T^(wᵢ) と s/T を他の自明化に書き換える。分母が単元である領域でこの代入を正則写像にし、方程式イデアルの包含を確認する。逆と合成の恒等式は局所化で証明し、商の茎で座標の像を比較して冪零項も含めて確認する。1.4 の貼り合わせで解析空間の図式を得る。
5. **滑らかさと標識を証明する。** 境界で非零な Jacobian 小行列式に対応する変数を従属変数にする。`Analysis.Complex.ImplicitFunction` の `TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt` に、境界の局所座標、v、変形パラメータを独立変数として渡す。従属変数を解のグラフからの差に変える。方程式の差をその変数で一次因子に分け、係数行列の定数項が可逆なことからイデアルの一致を得る。`Ideal.toComplexAnalyticSpaceStalkEquiv` で茎を比較し、同じグラフ表示から全段で Dₘ との同型を作る。v の遷移比は T の比の逆なので I/I² は N∨ となる。随伴で得た生成元の留数を η に合わせる。
6. **切断を送る。** `Ideal.toSpecQuotient` の大域切断への作用を `Ideal.toSpecQuotient_Γ` で `Ideal.polynomialQuotientToGlobalSections` と同定する。第 a+b 段の 𝒪(aE) を局所生成元 v⁻ᵃ で書けば I⁻ᵃ/Iᵇ⁺¹ になる。斉次切断 P の像は (P/Tᵃ)v⁻ᵃ。制限・切り詰め・積を保ち、先頭係数は P∣E である。従って切断環の表示だけで全高さの (L[M]) が従う。大域切断の単射も必要な場合、全段で消える切断を境界の一点の解析的局所環で Krull の共通部分定理により消し、`Ideal.faithfullyFlat_stalkMap_toSpecQuotient` で代数的な茎に戻す。整性によりその切断は全体で零。一般の解析的切断の代数化は使わない。

#### 実現写像の全単射性

1. **重み。** 各高さ j の壁の評価は上記のパラメータ表示と壁の標準化により正則である。s の拡大を標識の拡大として追うと重み j である。原点の Taylor 級数ではその重みの有限個の単項式だけが残り、拡大で全域に移る。従って高さ m の新変数は線形にしか現れない。
2. **対角の核。** ε² = 0 として tₘ = εξ だけを動かす。重みから壁の変化は高さ m だけである。ここが零なら壁の標準化の一次変形の一意性で分裂模型との標識付き同型を得る。Cartier イデアルを引き戻し、その双対の標準切断 s を対応させる。分裂模型では 𝒪(wᵢ E) の切断の法次数 r の係数は S[wᵢ−r] に属する。ε = 0 では元の生成元に戻る同型を選び、移した xᵢ の εsᵐ 係数を gᵢ とする。wᵢ < m なら負次数の消滅で零。各関係式の同じ係数は
   P[λ,m] (ξ) + ∑ᵢ (∂ᵢF[λ]) gᵢ = 0
   となる。従って ξ は T¹[−m] で零。この計算には有限段の係数しか使わない。
3. **逆写像。** 全てのパラメータ値で持ち上げが可能なので、持ち上げ判定から対角の像は Qₘ∨ に入る。次元表と単射性により同型である。目標の許容列に対し、低い高さを合わせた後の差をこの同型で引き戻す。Qₘ = 0 の高さでは差は自動的に消える。有限段での多項式逆から評価関数の生成する代数を両側から比較する。周期変化には `UpperHalfPlane.g₂_periodPair`、`g₃_periodPair` とテータ積の正則性を使う。一定階数の行列の非零小行列式を固定して局所的に代表と逆を正則に選ぶ。

## 4. 調和標準形と正則アノマリー方程式

### 形式的な Hodge 理論と同型の延長

全質量 1 の平坦計量と N の一定曲率 Hermite 計量を使う。任意の壁列 h と切断点 μ が与える標準形に対し、境界と法束上で恒等な滑らかな形式代入 Φ∗ と bₘ ∈ ℋ(0,1)(E, N⁻ᵐ) の組が
Φ∗Ω[η] = Ω₀ + db、Ω₀ = d log v ∧ η、b = ∑[m > 0] bₘ
を満たして一意に存在することを示す。bₘ には重み m の法変数を含める。

1. **有限段の複体。** 局所正則模型の係数を滑らかな (0,q) 形式に広げる。z′ = f(z) + O(v) に対し反正則座標は conj(f(z)) に移し、冪零項には正則変数のみ Taylor 展開する。合成・制限・正則遷移と ∂̄ の可換性、局所完全性を示す。対数微分を含む外微分は切り詰め前に計算する。
2. **貼り合わせ。** 反正則微分を法として対数形式を保つ局所同一視を、先頭のずれに対応する 𝒞∞(N⁻ᵐ) 値の Hamilton 関数に分割の一を適用して補正する。台の次数付き層を法束側に移して細層性を示す。微分も移す。各有限次数の安定性から極限を構成し、コホモロジーと逆極限の無条件の交換を避ける。
3. **調和化。** 差 Δ は閉で反正則微分を因子にもち重み零が消える。L = v∂ᵥ とすると Δₘ = dBₘ、Bₘ = m⁻¹ ι[L] Δₘ。exp X[U] による変化は Bₘ ↦ Bₘ + ∂̄U。係数ごとの Hodge 分解と H⁰(N⁻ᵐ) = 0 で存在と最初の差の消滅を示す。必要なのは全滑らかな入力に対する分解と解作用素の複素線形性である。具体的には Bₘ と同じ Serre 対をもつ調和代表を計量で構成し、差の類が零であることを Dolbeault 比較と対の非退化性から示せばよい。固定した周期での壁列への依存は、各次数の有限個の単項式の係数に固定した線形操作を施して証明する。
4. **正則構造と延長。** dF ∧ (Ω₀ + db) = 0 が移した正則構造を与える。ψ∗η′ = λ₀η を満たす境界同型と束同型 Ψ[N] が一意に延長されること、Ψ[N]∗b′ = λ₀ b、および次の双対座標の一致が同値であることを示す。

```text
cₘ(f) = −2πi ∫[E] bₘ ∧ (fη)
c′ₘ(f′) = λ₀² cₘ(Ψ[N]∗f′)                                             (3)
```

十分性では (Φ∗)⁻¹ Ψ[N]∗ Φ′∗ が正則構造を移すことを示す。既に与えられた解析的同型の一意性は従うが、形式同型の収束は結論しない。

#### 標識変更を切断の線形同型にする

`Marking` は ψ(ζ) = αζ + t、格子同型 L、法座標の前向きの倍率 r である。格子生成元に限らず、すべての ℓ に対して次を使う。

```text
ψ(ζ+ℓ) = ψ(ζ)+Lℓ
r(ζ+ℓ) gℓ(ζ) = g′[Lℓ](ψ(ζ)) r(ζ)
Tₘ(f′)(ζ) = r(ζ)⁻ᵐ f′(ψ(ζ))
```

1. **切断であることを先に示す。** `TauCeti.thetaFactor_ne_zero`、`thetaFactor_def`、`Complex.exp_natCast_mul` でレベル nm の因子を gℓᵐ にする。`TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections` を Lℓ で使い、上式の二行目を m 乗すれば余分な r が消える。正則性と合わせ、`TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul` で Tₘ(f′) ∈ Sₘ を得る。引き戻すのは f′(ζ′)v′⁻ᵐ である。
2. **同型を作る。** ψ⁻¹、L⁻¹、1/(r ∘ ψ⁻¹) が逆を与える。二つの標識変更の合成では倍率が r₁ · (r₂ ∘ ψ₁)、切断の作用が T₁ ∘ T₂ となる。基底 σ と定数基底 1 でこの同型の直和をベクトル側の B に移す。`ThetaPullback` は T と B の両方をこの式で規定し、`existsUnique_thetaPullback` が任意の標識変更での存在と一意性を要求する。この B は射影比較の標準射影から調和射影への基底変換とは別である。
3. **双対評価を比較する。** `CompatibleAt` は S′ₘ 上の汎関数の等式 c′ₘ = α² cₘ ∘ Tₘ である。一つの α は対数体積の留数の変換、もう一つは Serre 対に入る η′ の変換から出る。微分したときの r′ の項が相殺するため [Tₐ f′,Tᵦ g′] = α T[a+b][f′,g′] も成立する。これで括弧の像と Qₘ の作用を比較する。
4. **持ち上げの選択を消す。** ℓ による被覆変換は α = 1、t = ℓ、r = gℓ、L = id を与える。`TauCeti.thetaFactor_add` を二通りに展開すると標識の条件が成り立ち、全 m で Tₘ = id となる。任意の持ち上げを被覆変換と合成しても (3) は変わらない。逆に境界と法束を指定した内在的同型を被覆に持ち上げるには、その境界上の枝を ψ に固定し、`Cylinder.localIso` の各局所逆で射を持ち上げる。茎の同型と枝の一致で重なりと全厚みの両立を得る。逆写像にも同じことを行い、`ExtendsIn` の Z,V と被覆上の同型を得る。
5. **射影の自然性。** P₀ は平均、Pⱼ は Φ∗F の法次数 −j の係数の正則切断への直交射影である。引き戻した一定曲率計量の比の対数は調和関数なので定数となる。正規化した測度は保存され、Gram 行列の倍率は双対基底で相殺する。よって P Ψ∗ = T P′。分子 U′ の引き戻し U は (V/v)ᵐ U ≡ U′(Z,V) mod vᵐ⁺¹ である。`harmonic_naturality` では切断への持ち上げを仮定しない。
6. **積の自然性。** 両側で高さ a+b まで持ち上がれば分子の式を全次数で使える。二つの分子を掛け、調和射影の可換性と持ち上げの一意性から `harmonic_product_naturality` の B[a+b] β′(x′,y′) = β(B[a]x′, B[b]y′) が出る。両側の持ち上げ可能性は延長同型で一方から他方へ運べる。基底を列に並べ Tₘ σ′ₘ = Wₘ σₘ と書くと、座標ベクトルへの作用は Wₘᵀ。したがって入力二つと出力の順に並べた係数の変換は

```text
c′ₘ = α² Wₘ cₘ
β′[a,b;k] = (W[a] ⊗ W[b] ⊗ (W[k]⁻¹)ᵀ) β[a,b;k]      (0 ≤ k ≤ a+b, W[0] = 1)
```

出力 0 にも式を適用する。例えば ψ = id、v′ = λv なら Wₘ = λ⁻ᵐ I であり、壁は λ⁻ᵐ 倍、積は λ⁻⁽ᵃ⁺ᵇ⁻ᵏ⁾ 倍となる。作用素に対する共役で始域と終域を逆に取ると重みの符号も逆になる。

#### 線束の差分表示と積分の比較

調和座標の分解で使う比較を、変形を入れる前に証明する。ζ = r + τs とおき、基本領域を 0 ≤ r,s ≤ 1 に取る。K は円筒上の正則なコチェイン、f は双対束の不変切断とする。

1. (1 − G₀)w = K を円筒上の滑らかな係数で解く。均等被覆の逆像で零番シートから正負両方向に漸化し、底の分割の一の引き戻しを掛けて加える。分割の重みは G₀ 不変なので等式が保たれる。∂̄w は降下し、w の変更による差は降下する完全項である。
2. 逆に滑らかな (0,1) 形式を円筒に引き戻して原始関数 w を取り、K = (1 − G₀)w とする。これは正則で、原始関数の変更は差分の像に入る。二つの往復と束の乗算への自然性を確認する。
3. ∂̄(wf) ∧ dζ を積分する。左右の辺は相殺し、下辺引く上辺が Kf の第一周期の積分、従って CT(Kf) である。K = f = 1 では w = −s として ∂̄(−s) ∧ dζ = dr ∧ ds を得る。この符号で差分表示から Dolbeault 表示への同型を固定し、持ち上げ判定の連結写像の負号とは分ける。

滑らかな代入の連鎖律と Jacobian は、底の複素化した有限 Taylor 展開と法変数の形式微分から計算する。正次数での分解の一意性には、負次数束の正則切断の消滅と、完全な調和形式が積分による双対評価をすべて消すことを使う。存在には上の比較と Gram 行列を使う。

#### 調和座標の証明手順

1. **滑らかな係数への拡張。** `TauCeti.dolbeaultSequence` の局所微分をフレームで各成分に適用する。平面の局所可解性、滑らかな分割の一、細層の高次消滅を層の計算と共有する。法次数で濾過し、次数商は滑らかな線束の複体に同定する。底移動で z̄′ は conj(f(z)) に固定し、形式的な v̄ は入れない。滑らかな関数の合成則は有限実 Taylor 展開を複素化し、反正則方向の増分を零にして得る。滑らかな自明化には Hamilton 関数の差を分割の一で解き、次数ごとの貼り合わせを作る。
2. **計量と接続。** `Analysis.Complex.ThetaLine.Basic` の `TauCeti.thetaMetric`、`thetaMetric_pos`、`thetaMetric_add_mul_norm_thetaFactor_sq` で計量を降ろす。`thetaConnectionForm_add_add_logDeriv_thetaFactor` と `conjWirtingerDeriv_apply_one_thetaConnectionForm` で接続の変換と一定曲率を確認する。二つの計量の比の対数は大域調和関数なので定数。`Analysis.Complex.RiemannSurface.ComplexTorus` の `ContMDiff.exists_apply_mk_eq_mul_add`、`ContMDiff.exists_units_smul_eq_of_injective` を使い、同型が質量一の平坦計量と定曲率条件を保つことを示す。
3. **調和代表と双対空間。** 局所表示 B dζ̄ と負の束の計量 H₋ に対し、調和条件を ∂[ζ] (H₋ B) = 0 と同値にする。conj(H₋ B) が双対束の正則切断に貼れることを確認する。この対応は反線形。∫ b ∧ fη による双対空間への写像は複素線形で、正定値 Gram 行列と η の非消滅により同型になる。周期表示では H₋B が正則切断の共役になるよう B を作り、積分で得る評価を Gram 行列で求める。
4. **すべての滑らかな形式の分解。** 任意の滑らかな ξ に対して全 f ∈ Sₘ との積分が一致する調和代表 b を前項の逆で取る。線束の Dolbeault 分解と円筒の分解を比較し、積分が CT 対に一致することを **変形のない** A = 0 の場合に先に示す。上の基本領域の積分がこの比較を与える。従って ξ − b の類は零で、ξ = b + ∂̄u。m > 0 で u は一意。二つの原始関数の差は負次数束の正則切断になり、2 節の消滅から零である。和とスカラー倍に一意性を適用し、両成分を `LinearMap` として返す。m = 0 の原始関数には同じ一意性を使わない。
5. **形式近傍の調和化。** 各段で Bₘ = bₘ + ∂̄uₘ と分け、補正には −uₘ を取る。重み m の誤差を消すと低次は変わらない。対数形式の閉性、収縮と外微分の公式を各重みで証明し、最初に異なる次数に調和分解の一意性を適用する。固定周期では壁変数に関する有限多項式が線形解法と有限積で保たれる。無限次元の解作用素について位相的な微分可能性を仮定しない。
6. **同型の延長と射影の自然性。** 両近傍の調和標準形を指定された束同型で引き戻し、一意性とくさび積の核を用いる。η の倍率は b から一つ、積分の η から一つ出る。直交射影は Gram 行列で作り、定数倍された計量で同じ連立式になることを示す。周期表示で各 σ との内積を取り、Gram 行列の逆を掛けた係数で正則切断に戻す。残差の各内積が零であり、入力が正則切断なら係数が保存されることを確認する。1.5 の展開と次数制限を交換しても同じ射影を得る。

### 補完を前提にしない射影比較

周期表示を選び η = dζ に揃える。ここでの ℋ[τ,τ̄] ∶ h ↦ c は **標準形の降下と調和標準形** から定める。T = τ − τ̄、λ = dζ̄/T、b = Aλ、λ ∧ dζ = dr ∧ ds。J = dₕℋ[τ,τ̄] は τ と計量を固定し、高さ M までの全壁係数空間でとる複素線形微分。ℰ(h)(f) = ∑[1 ≤ j ≤ M] j hⱼ(fⱼ) とする。

1. d[A] = ∂̄ − λ(LA)∇[ζ] = ∂̄ − 2πi ad[b] を代入で移した微分と同定する。∫[E] [ξ]₀ ∧ dζ は d[A] 完全項を消す。(1 − G₀)w = ΦK に対する d[A] w と標準射影のコサイクルのトレースを比較する。
2. G₀Φ = ΦG と移した微分を微分する。Φ̇ Φ⁻¹ = ad[R] に対して (1 − G₀)(−R) = ΦK、d[A] (−R) = −2πi ḃ。一方、周期生成元の類には (1 − G₀)(−s) = 1、d[A] (−s) = (1 + LA/T)λ を使う。F ∈ V[M] と対にして p₊ = Jᵀ P₊、p₀ = P₀ − ℰ(c)(P₊)/(2πiT) を得る。
3. 次数商と法変数の拡大から J が対角恒等の下三角、cₘ = hₘ + 低い高さの変数の重み m の斉次多項式、J ℰ(h) = ℰ(c)（汎関数を列として読む）を示す。これで任意の F ∈ V[M] について

```text
B(z, f) = (z + ℰ(h)(f)/(2πiT), (Jᵀ)⁻¹ f)
(P₀(F), P₊(F)) = B(p₀(F), p₊(F))                                     (4)
```

M = 0 は恒等。M = 1、p₀ = 0, p₁ = f なら P₀ = h₁(f)/(2πiT)。この段階では (L[M])、楕円錐の変形、係数の補完を使わない。

**証明手順**

1. **変形したトレース。** ∇[ζ] = ∂[ζ] − 2πi nsL とする。∇[ζ] A = 0 を使ってくさび積の条件を展開する。d[A] と Φ ∂̄ Φ⁻¹ は Φ で移した二つの正則座標を消し、ζ̄ に同じ値を取るので、滑らかな係数の連鎖律により一致する。[(LA)∇[ζ] F]₀ = ∂[ζ] [(LA)F]₀ を調和条件から示し、周期積分で完全項を消す。調和座標と同じ局所漸化と分割の一で (1 − G₀)w = ΦK を解く。d[A] と周期作用の可換性を確認し、d[A] w と ΦF の積を取る。完全項が消えるのでこの積分は H¹(ℒ[M]) に降りる。H¹(𝒪[E]) からの同型と w = −s の計算でトレースが CT に一致する。各 s で 1 周期の整関数の r 積分は Laurent 定数項に等しいことを用い、r,s の基本領域の質量を 1 として正規化を照合する。

2. **変分と射影の随伴性。** F は切り詰めのまま、ḣ は任意とする。Φ̇ Φ⁻¹ は dζ̄ を法として対数形式を保つ正次数の導分なので、壁の標準化と同じ重みごとの収縮で R を一意に取り出せる。[ad[R], d[A]] = −ad[d[A] R] を係数で計算する。調和代表との積分では直交補空間が消えるので標準射影の (1) を適用できる。零次は d[A] (−s) との積を別に取る。`LinearMap.dualMap` で転置を作り、複素共役を入れない。
3. **比較写像の決定。** 濾過商上の恒等性で J − 1 は狭義下三角。有限幾何級数で逆を構成し、拡大作用を微分して零次行を決定する。

**同型判定の系。** 両近傍で全高さの持ち上げが可能なら、指定した境界・束同型が延長されることと Qₘ ≠ 0 の全高さで (3) が成り立つことが同値。相手を指定された同型で引き戻し、η の倍率を (3) で揃えてから同じ周期表示を使う。下位まで一致したとき c′ₘ − cₘ = h′ₘ − hₘ なので、Qₘ = 0 の高さの差は持ち上げ判定で消える。有限性と具体的な高さの特定だけに Poisson 商の次元表を使う。

### 一周期の標準化から補完を導く

`harmonic_completion` は固定した τ と壁列 h について、下半平面での微分方程式と負の無限遠での極限条件を満たす H の一意存在を述べる。任意の切断点 μ で調和座標が存在し、全ての調和座標の係数が H(τ̄) に等しい。以下ではパラメータを動かす場合も扱う。

U ⊂ ℍ × ℂʳ 上でテータ成分が正則な任意の壁列 h(τ,t) を取る。y = Im τ、M[a,b] は切断の積。M[a,b]† はテンソル積計量に関する Hermite 随伴であり、(4) の複素線形双対とは異なる。目標は t を固定した正則枠で

```text
∂[τ̄] cₘ = 𝒬ₘ(c)
        = m/(32πi y²) · ∑[a+b=m, a,b>0] (c[a] ⊗ c[b]) ∘ M[a,b]†       (5)
```

補完とは U × ℍ⁻ 上の成分ごとの正則関数で、u = τ̄ で幾何的な c を与え、Im u → −∞ で U のコンパクト集合上一様に h に戻るものをいう。このクラスでの一意性まで示す。

1. **任意の入力。** T = τ − u, Y = T/(2i)、d = nm、z[m,p] = s + p/d とし、c を自由に取る。c[m,p] はテータ添字を d で還元する。
   ```text
   A[m,p] = −c[m,p]/(2πi) · q[−p²/(2d)] x⁻ᵖ vᵐ
            · √(2dY) exp(πi dT z[m,p]²)
   ```
   Re Y > 0 で分枝を固定する。A = ∑ A[m,p] と Uaux = −∑ z[m,p] A[m,p]/(2T) の各次数で微分を含む正規収束を証明する。u = τ̄ では b = Aλ。v′ = v exp(A/T) による代入を Iₛ、逆代入後の量を A′, U′ と書く。∂ₛ は ζ 固定でとり、輸送には x に正則な係数を使う。
2. **一周期。** 無理数 μ、s₀ = −μ/n, s₁ = s₀ − 1 とし、∂ₛ + 2πi ad[A′] の輸送 T[c] から 𝒢 = T[c] (s₀,s₁) G′₀ を作る。壁の標準化で 𝒢 = C G[μ] (Ξ[τ,u] (c)) C⁻¹ とする。u = τ̄ では Iₛ T[c] (s,s₀) C の周期、断面上の形式、核方向、境界と法束上の恒等性から Ξ[τ,τ̄] (c) = h を示す。
3. **三角逆写像。** 線形項の平行移動した積分区間は実軸を一度覆う。複素幅での Gaussian 質量 1 により Ξₘ = cₘ + 低次の重み m の多項式。各有限高さで正則な三角逆写像 ℋ[τ,u] = Ξ[τ,u]⁻¹ を作り、実際の点で射影比較と一致させる。
4. **曲率。** R = 1 + LA/T として、固定する法変数を明記し
   ```text
   R Iₛ(∂ᵤ A′ − ∂ₛ U′ + 2πi {U′,A′})
     = A(∂ᵤ c,u) − A LA/(2T²)
   ```
   を示す。順序付き和で L の因子は平均 m/2。dⱼ = 1/√(2njy) とすると随伴成分は dₘ conj(M[(a,i),(b,j) → (m,k)])/(d[a] d[b])。実際の点で積を計算してから、y ↦ Y、conj(M(τ)) ↦ conj(M(ū)) と正則延長する。a = b も同じ規約を使う。
5. **一点の変分。** その点だけで ∂ᵤ c = 𝒬[τ,u] (c) を指定する。曲率が消え輸送の変分は端点の共役となる。壁の標準化の共役不変性から ∂ᵤ Ξ + d[c] Ξ 𝒬[τ,u] = 0。逆写像を微分して (5) を得る。既に方程式を解いた経路の平坦性を入力にしない。

6. **正則極限。** 一周期から得た ℋ を固定周期の補完と同定し、鉛直積分の評価で族に対する極限と微分の収束を得る。

#### 係数の補完の証明手順

1. **核の正則性と質量。** 有限高さで (τ,t,u,c) を有限次元複素空間の変数に束ねる。各点の周りで閉包が領域に含まれる有界な開多重円板を取り、閉包上で核と必要な導関数を C(1 + ∣p∣)ᵏ exp(−ε p² + C′∣p∣) で抑え、`TauCeti.analyticOnNhd_tsum_of_summable_norm` を適用する。`ContinuousOn.analyticOnNhd_of_differentiableAt_update` を用いる場合は先に同時連続性を示す。`Analysis.Complex.Sqrt` の `Complex.sqrt_inv_mul_sqrt`、`Complex.sqrt_ofReal_mul` と mathlib の `integrable_cexp_neg_mul_sq`、`integral_gaussian_complex` に幅 2π dY を渡す。中心の和を剰余類ごとに実軸の積分へ移して質量を 1 とする。
2. **輸送を有限次元の微分方程式に移す。** Iₛ の法変数の逆には `TauCeti.FormalCoordinate.ofStrictCoeffs` と `jetSubstAlgEquiv` を使う。固定した ζ で (∂[ζ]ʳ Fⱼ)[j+r ≤ M] を並べる。作用素は法次数を少なくとも一つ上げ、入力の微分を高々一つ増やすので、この配列だけで閉じる。∂ₛ F = −2πi {A′,F} の行列を作り、三角帰納で実際の係数を微分した配列との一致を示す。極付きなら下端を −a として添字をずらす。
3. **輸送のパラメータ正則性。** `Analysis.ODE.Propagator.{Holomorphic.FiniteDimensional,Dyson,Derivative}` の `TauCeti.analyticOnNhd_propagator`、`hasSum_propagatorDysonTerm`、`norm_propagatorDysonTerm_le_of_norm_le`、`hasDerivAt_propagator` にこの行列を渡す。実区間上の可積分性、ほとんど全時刻でのパラメータ正則性、各コンパクト集合で共通の可積分優関数を前二項から供給する。一変数微分は複素直線上で取る。狭義三角性で Dyson 展開が止まること、初期値、合成、逆、周期移動、積と括弧の保存を示す。各積分の同時正則性には `Analysis.Complex.ParametricIntegralHolomorphy` の `TauCeti.analyticOnNhd_integral_of_dominated` も使える。
4. **一周期の作用と逆写像。** 引数を終点・始点の順に固定し、G′₀ は v′ 座標での周期作用とする。実際の点で Iₛ T[c] (s,s₀) C が調和座標の一意な同一視の条件を満たすことを示す。Ξₘ − cₘ が下位のみの多項式であることを重みと質量計算で証明し、cₘ = hₘ − (Ξₘ − cₘ) の右辺に既決の下位を代入する。制限と逆写像の可換性を示し、無限列の正則性は各成分で述べる。
5. **曲率とアノマリー方程式。** 自由な入力 c に対して、法変数 v を固定した微分と v′ を固定した微分を連鎖律で比較し、上の曲率恒等式を計算する。一点の接ベクトル (1,𝒬) に代入して曲率を消し、有限次元の輸送方程式を微分して端点での共役を得る。端点項は周期移動で互いに移る。共役不変性で消してから Ξ(ℋ(h)) = h を微分する。`AnalyticAt.star_star` で共役した積係数を正則に扱う。実際の点の等式を延長するには `Analysis.Analytic.Complexification.Basic` の `AnalyticAt.eventuallyEq_of_eventually_real` を ((τ+u)/2, (τ−u)/(2i)) に適用し、t を固定して一致の定理を使う。

6. **固定周期で境界値を同定する。** τ と任意の h を固定する。右辺が低い高さだけに依存するので (5) を高さ順に積分する。下半平面の単連結性から各成分の原始関数を取り、次項の Gaussian 評価によりその導関数を深さ a 以上で C a⁻³ᐟ² で抑える。深さ a 以上の任意の二点をともに 3a だけ下げると、二つの縦線分の寄与は合計 6C/√a 以下であり、次の比較の深さは 4a になる。二点間の距離を新しい深さが上回るまで反復し、最後を直線分で結ぶ。幾何級数の和で半平面全体の一様な Cauchy 評価を得るので、加法定数を Im u → −∞ で hₘ になるように選べる。これで各高さに一意な Hₘ が得られる。

   - Ξ[τ,u] (H(u)) は一点の変分の式により u に関して定数。Re u を固定して Im u → −∞ とし、その値を一周期の輸送から決定する。切断点を無理数に取り、各有限高さで区間内にある有限個の Gaussian 中心の周りに互いに素な小区間を取る。残りの中心の尾和を Gaussian 評価で消す。中心ごとの質量は 1 であり、同じ中心に来る導分は同傾きなので可換である。有限 Dyson 積分を中心の区間で分けると、異なる中心は傾き順に合成され、同じ中心からは指数の 1/j! が出る。各有限高さと閉円環で A/T の係数と必要な ζ 微分は O(∣T∣⁻¹ᐟ²) になる。有限代入の連鎖律と核の L¹ 有界性から、Iₛ による補正が Dyson 積分に与える誤差は零に収束し、端点の代入も恒等に収束する。これにより輸送の極限が G[μ] (h) であることを示す。壁の標準化の有限高さでのコンパクト一様連続性から Ξ[τ,u] (H(u)) → h。従って ℋ[τ,u] (h) = H(u) が下半平面全体で成り立つ。
   - 共役対角 u = τ̄ では周期輸送から得た座標と調和射影で得た座標を照合する。高さ m の計量を吸収した σ の Gram 行列が dₘ 倍の単位行列になることを、第一周期で Fourier 添字を揃え、第二周期の和を実軸の Gaussian 積分に移して示す。双対テータ関数はこの行列で規格化する。係数 −1/(2πi) と (3) の積分により、テータ表示から得る b = Aλ の座標が H(τ̄) に等しくなる。

7. **族の一様な極限。** 固定した τ,h での極限からコンパクト一様性を直接結論しない。Hₘ(u) を各成分とし、鉛直線分で微積分の基本定理を使って、下端を無限遠に送る。

   ```text
   Hₘ(u) = hₘ + i ∫[0,∞) 𝒬ₘ[τ,u−ir] (H(u−ir)) dr.
   ```

   高さ 1 は定数。高さ m 未満でコンパクト集合上の一様有界性を十分深い半平面で仮定する。テータ基底の積を Fourier 展開し、平方根の因子を含む分母を分離する。残る分子を、d[a] = na, d[b] = nb, p + q = k での次の恒等式で評価する。

   ```text
   p²/d[a] + q²/d[b] − k²/(d[a]+d[b]) = (d[b]p − d[a]q)²/(d[a] d[b] (d[a]+d[b]))
   ```

   Im(u−ir) ≤ −1 では、合同条件を固定した和を共通の Gaussian 級数で抑えられる。残る分母の絶対値から被積分関数の上界 C(y − Im u + r)⁻³ᐟ² を得る。積分後は 2C/√(y − Im u) なので絶対収束と帰納段階の一様有界性が同時に従う。有限高さで入力を有界集合に動かしても同じ評価になる。三角逆写像の再帰から Ξ も恒等に収束する。極限を共有する解の差は低次から順に定数となり、従って零である。
8. **壁変数に関する微分。** 有限高さの重み付き三角多項式を壁変数で微分し、成分 m の係数を高さに従って整理する。各壁変数の指数に高さから上限を付け、各軸で上限より一つ多い相異なる点を選ぶ。`Matrix.det_vandermonde_ne_zero_iff` で評価行列を軸ごとに逆にする。有限個の値の一様収束から多項式の係数、次いで dₕℋ の収束を得る。極限と微分の交換を仮定しない。

### 関連結果　定数を含む積の補完

正則な壁の族に (L[a+b]) と標準積 α の成分の正則性を加える。(4) の T, J を τ − u, dₕℋ[τ,u] にした行列を B、高さ j までの制限を Bⱼ とする。ℛ は正の高さの間では (d[c] 𝒬)ᵀ、Sₘ → S₀ では m cₘ/(8πi y²)、S₀ 上は零。一般の u では正則延長を用いる。

```text
α̂ = B[a+b] ∘ α ∘ (B[a]⁻¹ ⊗ B[b]⁻¹)
∂[τ̄] α̂ = α̂ ∘ (ℛ ⊗ 1 + 1 ⊗ ℛ) − ℛ ∘ α̂                                (6)
```

∂ᵤ J = (d[c] 𝒬)J、零次行の ∂ᵤ(1/(2πiT)) = −1/(8πi Y²) と重みの恒等式から ∂ᵤ B = −ℛ B を示す。B → 1 により正則極限は α。二解の差の出力に B⁻¹、入力に B を作用させれば u によらず極限が零なので一致する。定数との積も含めてから高さの減少量で成分を取り、各成分の方程式を得る。

**証明手順**

1. **基底変換の微分。** S[≤M] は有限直和を有限積に移して扱い、`LinearEquiv.dualMap` と各次数の評価で正の高さの行を計算する。係数の補完の多項式の係数を微分して dₕ と ∂ᵤ の交換を証明する。零次行は ℰ(c)(Jᵀ)⁻¹ = ℰ(h) を行表示で使う。従って ∂ᵤB の零次行の正次数部分は −ℰ(h)/(8πiY²) であり、−ℛ B の同じ行と一致する。
2. **積の輸送。** `TensorProduct.map` で二つの入力に逆写像を作用させる。`TensorProduct.ext` で純テンソルに帰着し、出力と各入力の三つの微分項を別々に示す。a = 0 または b = 0 では単位とスカラー倍に戻る。u = τ̄ で射影比較の式を実際の持ち上げの積に適用し、調和積との一致を得る。
3. **積の補完の一意性。** 係数の補完の一意延長を方程式の両辺に適用する。上の共役で微分が零となった各係数に下半平面の連結性を使う。三角逆行列の有限和と微分の収束から極限を取り、解の差を消す。

## 5. 公開定理と検査

### 証明をつなぐ検査

- **局所模型から降下まで。** v² = 0 で底を動かす写像と恒等写像は点写像が一致しても異なる。両方を解析空間の射に戻し、正則関数への作用で区別する。さらに v³ = 0 まで上げ、単純極への作用がこの文書の第 2 節の式に一致することを確かめる。
- **二つの入力経路。** 解析曲面からは 1.5 を通り、任意の壁列からは標準形を降下させる。どちらでも有限商と標識を保つことを示す。後者の入力は標識付き境界と壁係数列である。
- **切り詰めと持ち上げ。** V[M] 上で p、P と Π を構成した後、(L[M]) の下で両射影の逆を形式関数へ移す。楕円錐の変形の具体的な族では斉次切断を送る写像をこの経路に通し、先頭係数と積の一致まで確認する。
- **補完。** 調和座標と射影比較は調和分解と周期上の比較から証明する。下半平面の微分方程式を高さ順に解き、境界値と一意性を確かめる。積の補完で使う J は全壁空間で微分してから、持ち上げ可能な列の族に制限する。

### 定理の仮定と検証

- 標準射影、障害対の交代性、調和座標と射影の比較、および係数の補完は、全ての極部分が持ち上がることを要求しない。`first_wall_difference` では高さ m−1 までの持ち上げを両側に仮定する。
- `extension_criterion` で比較を Poisson 商が非零の高さに限るときには、両側で全高さの持ち上げを使う。実際の標準積と調和積を比べるには高さ a+b までで足りる。任意の正則双線形写像を輸送する `existsUnique_productCompletion` の仮定とは区別する。
- [低次の検査](../Checks/SmallCases.lean) では底座標の移動、零の壁や定数との積を、[壁の順序の検査](../Checks/WallOrder.lean) では可換性と交換子を確かめる。

4 定理の宣言と依存公理の検査については、[証明の構成と検証](../docs/MODULES.md#検証) を参照。
