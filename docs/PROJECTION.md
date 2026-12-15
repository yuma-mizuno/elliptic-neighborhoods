# 近傍の幾何と二つの射影の比較

[全体の作業順](ROADMAP.md) · [幾何](GEOMETRY.md) · [輸送](TRANSPORT.md) · [独立仕様](../Challenge.lean)

証明側の型は [Comparison](../EllipticNeighborhoods/Geometry/Comparison.lean)、[HarmonicCoordinates](../EllipticNeighborhoods/HarmonicCoordinates.lean)、[Projection](../EllipticNeighborhoods/Projection.lean) で確認する。以下は数学的な手順で、補題名には当初案を含む。最終宣言は [harmonicProjection_full](../EllipticNeighborhoods/ProjectionComparisonTheorem.lean) と、出題側の [Challenge.harmonicProjection_full](../Solution.lean#L430)。

## C1–C4　局所表示を使うための証明

### C1　芽と法束

最初の目標は任意の `Surface d` に対する `GermComparison S`。`BoundaryGerm` の存在を前提にすると入力条件が強すぎる場合に検出できない。

1. G1a の `patch_cover` を `Surface` だけで示す。埋め込みの直線化と格子商の局所逆を合成する。各片を必要なら縮め、$t=0$ が実際に境界全体との交わりになるようにする。
2. `mark_in_frame` で $e_i^{-1}$ の第 2 軸の微分を法空間に落としたベクトルを $n_i$ と置く。$dt_i(n_i)=1$、$n_i\ne0$ から $c_i=1/b(n_i)$。指定同型をこの関数で測る `HolMark` と `differential` の双方向を示す。逆数の正則性を得た後に `TauCeti.holomorphicGerms.ofFun` を使う。
3. `glues_iff_onNeighborhood`。有限個の境界片を取り、境界上で閉包が元の片に含まれるよう縮める。二片の一致の開集合は閉包の共通境界を含む。有限個の悪い交わりの閉包を避けて近傍を取る。そこで得た形式と各々の指定代表の一致域に残りの片を制限すれば `OnNeighborhood` の全重なりで一致する。逆は重なりの座標変換を使い分母を払う。留数の正規化は G1c で別に示す。

### C2　完備化

[Limit.lean](../EllipticNeighborhoods/Geometry/Limit.lean) の `completionLimit` を使う。`QuotientSection` は曲面の構造層の切断の芽を $I_x^m$ で割った局所代表で定義される。`liftAt_iff_quotientSection` で実際の開集合上の切断と関数代表の対応を Tau Ceti の `toFilterGerm_germ`、`toFilterGerm_nhds_injective` で示す。`factor_cut` は $n\ge m$ の遷移との可換性、`adic_family` は茎ごとの両立族の一意な復元。最後に各 $m$ の局所持ち上げを戻す。全段に共通な収束近傍は使わない。

この証明は各開集合の全単射を構成する。制限との可換性は `restrict` の点ごとの評価で確認する。圏論的な `IsLimit` まで使う場合は有限段の制限と演算を点ごとに入れ、任意の錐からの写像をこの一意存在で作り、自然性と代数演算の保存を各段への射影で検出する。完備層の茎と完備化した茎を交換する議論は避ける。

### C3　被覆と標準座標

`CoverComparison` の第 1 成分は `Nonempty (CylinderCover g.S)`。これを供給してから任意の被覆について比較する。

1. `cylinder_exists`。境界への連続レトラクションを持つ連結開近傍 $V$ を取り、$\mathbb C/\mathbb Z\to E_\tau$ を引き戻す。局所自明化から `IsCoveringMap` を得る。境界上の逆像は連結で一つのファイバー全体を含む。$V$ の道を持ち上げると全点がこの逆像に結ばれる。デッキ変換は $+\tau$。レトラクションの存在が必要なら有限個の滑らかな局所逆と 1 の分割で楕円曲線の実トーラス埋め込みの各円座標を延長し、零点を除いて各成分を絶対値で割る。正則レトラクションは要求しない。
2. `local_to_global`。G1b の座標代入を各有限段で使う。`LocalStandard` の $b=0$ で $\exp(2\pi i Z_i)$ と $tR_i$ が全整数移動で貼り合う。C2 の構成で `CoverSection` を作る。`Reads` の多項式がその第 $m$ 段を与えることを示す。$b=1$ を指数関数に適用して `GlobalStandard` の二式を得る。
3. `global_to_local`。同じリフトにある二片で大域切断の局所式を比較する。指数の定数項を除き $1+O(t)$ に形式対数を適用し、$Z$ の差の定数項を整数移動から決める。デッキ 1 回は `GlobalStandard` の二式を同様に対数化する。$b$ 回に帰納し同じ切り詰めの壁リストを用いる。G3 の座標の一意性から `SameCharts`。全域延長した級数の開集合外の値は比較しない。
4. 出力は全 $\mu,h,B$ での同値。特定の座標が一つ構成できるだけでは逆方向が残る。

### C4　近傍の縮小

`Shrinking.j` の局所正則逆から茎の同型を作り、境界イデアルを両方向に保つことを示す。C2 を各段に用いて全開集合に自然な `R` を作る。G1c の一意性で正規化形式を同定する。G3 の局所座標の制限と元の片への再展開で `Presents` の同値を示す。G5 を移送後の調和対に適用し $A$ と $\Phi^*$ の整合を得る。G5 は局所的な一意性だけを使うので C4 を仮定しない。

## P0–P6　標準射影と調和射影

$\kappa=2\pi i$、$T=\tau-u$。Lean の `p : Candidate g` は調和対、`q` が標準射影 $p$、`P` が調和射影。`Sections d` は定数とテータ係数の有限台直和。正次数の高さ 0 スロットは `Fin 0` 上の関数なので成分を持たない。`pair` は正次数だけを評価する。

### P0　実際の極と形式展開（G1a、G1b）

`Off` は $V\setminus E$ 上の関数の芽。`poles` が極位数の上限を課す。`numerator_unique` では二代表の一致を穿孔近傍に制限し、$t^m$ を掛けて連続性で $t=0$ まで延ばす。`poles_mono` は分子に $t$ を掛ける。`leading_kernel` は分子の境界値が零なら $t$ で正則に割れることから示す。$dt_i=c_i\,dv$ なので最高次係数は $u_i(z,0)/c_i(z)^m$。全 Taylor 係数が零なら解析性から芽が零。最高次係数の任意の指定が実現できるという仮定はここで使わない。

### P1　標準射影（P0、G3、C3）

`standard_expansion_unique` を任意の $\mu$ で示す。$F=v^mf$ の正則係数を $\mathbb C^\times$ 上で求め、$x=0$ で零延長する。標準座標の逆代入と整数周期による降下を使う。分子 $u=t^mf$ に対して $B^*F=R^m u$。有限段で逆代入し、次数ごとの一意性で貼る。

`standard_linear` は $F$ の第 $m$ 係数の定数項を $\mu=0$ で、第 $m-k$ 係数の $x^j$ 係数を $\mu=j/k$ で取る。後者に $q^{-j^2/(2nk)}$ を掛ける。`TauCeti.circleLaurentCoeff` の半径は 1。$W_{\mu+n,\mu}$ と不変性から $j+nk$ でも同じ値になると示す。上限を上げると $F$ が $v$ 倍されるので `Coherent`。最高成分は最高次係数と一致する。

### P2　調和射影（P0、G4、A1）

`harmonic_expansion_unique` は $\Phi^*t=vR$ の $R_0=c_i\ne0$ を使い、$R^mF=\Phi^*u$ を解く。全片で同じ $v^m\Phi^*f$ を得る。$v^{-k}$ の係数から単位枠への変換は `frame d k z` を掛ける。$r$ の一周期積分で Fourier 指数を一致させ、$s$ の積分と整数和を実直線のガウス積分に直し、ノルム二乗 $(2nky)^{-1/2}$ を得る。`sigma` の規格化と Tau Ceti の基底性から `Orthogonal` と `eta` による係数式を両方示す。高さ 0 は平均。積分可能性はコンパクトな単位正方形上の連続性から示す。`harmonic_linear` と `Coherent` を得る。

### P3　補完の微分と B（A2、P1・P2 と並行可）

A2 の全初期値の一意解を選び $H(h,u)$ とする。高さごとの帰納で $H_m-h_m$ は高さ $<m$ の有限個の変数の重み $m$ の多項式。原始関数は係数ごとに取る。$h+t\xi$ を代入して複素微分し、`HasDerivAt` から $J\xi$ の線形性を得る。各有限高さで下単三角、対角は恒等なので、転置の逆は上単三角で高さの増大と両立する。直和上で逆を含めて線形同型にまとめる。

$$
(Bs)_0=s_0+\frac{\mathcal E(h)(s_+)}{\kappa T},
\qquad (J\xi)((Bs)_+)=\xi(s_+).
$$

全 $\xi$ で正次数が分離されるため一意。$h_m\mapsto t^m h_m$ を $t=1$ で微分し $J\mathcal E(h)=\mathcal E(H(h,u))$ を示す。高さ 1 で $J=1$ でも右上成分が消えるとは限らない。

### P4　正次数の変分（P1–P3、H1、H3）

1. `wall_variation_ct`。壁積の変分公式を極位数 $m$ で切り詰める。左の部分積を $B_s$ として $K=\sum_s B_s H_s(\xi)$。同傾きが可換なことと定数項の不変性から $\operatorname{CT}(Kf)=\xi(p_+(f))$。$h$ に依存する共役で生じる余分な項は $Gf=f$ と定数項の不変性で相殺する。
2. `transport_variation`。$u=\bar\tau$ で固定した $v'$ に関して輸送を変分し、$K=-\kappa\int_{s_0-1}^{s_0}T_u(s_0,s)(\partial_\xi A')\,ds$。各有限段の輸送を有限の反復積分に直して微分する。輸送が定数項を保つことから被積分関数の定数項を $\operatorname{CT}((\partial_\xi A')F_s)$ に戻す。
3. `residue_substitution`。$v'$ を固定した微分で生じる分母 $1+LA/T$ は法変数の対数微分のヤコビアンで相殺される。単項式 $v'^j$ の $j=0$ と $j\ne0$ を分けて形式留数の置換を証明する。$r$ 積分を Laurent 定数項に、$s$ 積分を一周期の平均にする。
4. P2 の係数積分から $\xi(p_+(f))=-\kappa\Pi_0((\partial_\xi A)\Phi^*f)=(J\xi)(P_+(f))$。ここで $P$ の定義に $B$ を使うと循環する。

### P5　高さ零（P4）

同じ置換を変分なしで適用するとヤコビアンの項が残る。
$$
p_0(f)=P_0(f)+\frac{\Pi_0((LA)\Phi^*f)}{T}
=P_0(f)-\frac{\mathcal E(\widehat h)(P_+(f))}{\kappa T}.
$$
P3 の重みの恒等式と P4 を代入し、$P_0(f)=p_0(f)+\mathcal E(h)(p_+(f))/(\kappa T)$。右上成分に入るのは補完前の $h$。全成分の外延性で $P=Bp$ を閉じる。

### P6　単射・全射と最終結合（P0–P5、Z）

[Result.lean](../EllipticNeighborhoods/Projection/Result.lean) の `harmonicProjection_injective` は調和射影の最高成分から極位数を下げ、最後に $\mathcal A_0=\mathbb C$ を使う。異なる上限は最大値に移し、`harmonicProjection_raise` で戻す。`harmonicProjection_range` では `LeadingOnto` によって目標の最高成分を持ち上げ、差に対して低い高さへ帰納する。$m=0$ は仮定なしで定数。

`harmonicProjection_full : ProjectionComparisonTheorem` の第 1 成分は Z。第 2 成分には P3 の $H$、全下半平面の $B$ の一意性、Z の同じ $\Omega,p,h$ を使う。`HarmonicCoordinatesTheorem.formula` に $H(h,-)$ を適用し、P1–P6 で `ProjectionResult` を閉じる。`ProjectionResult.injective` と `ProjectionComparisonTheorem.projections` は条件付きの取り出し用。最終検査では両定理の証明に未供給の引数がないことを確認する。
