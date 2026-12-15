# 補完から標準形のモノドロミーまで

[作業順](ROADMAP.md) · [既存 API](LIBRARIES.md) · [幾何と形式代数](GEOMETRY.md)

ここが明示公式の証明の中心である。$\kappa=2\pi i$、$y=\operatorname{Im}\tau$、$u\in\mathbb H^-$、$T=\tau-u$、$Y=T/(2i)$。$q^a=\exp(\kappa\tau a)$。$\tau$ を固定する。**補完は下半平面全体で定め、輸送の比較には $u_\beta=\operatorname{Re}\tau-i\beta,\ \beta\ge y$ だけを使う。** $u_y=\bar\tau$。これで必要な経路独立性は実二変数の長方形に限られる。

## A0. 添字、Gauss 核、収束

$m>0$、$d=nm$、$p\in\mathbb Z$、$z=s+p/d$ とし、
$$
\rho_d(z,u)=\sqrt{2d}\sqrt Y\exp(\pi i dTz^2),\qquad
C_{m,p}=q^{-p^2/(2d)}x^{-p}\rho_d(z,u).
$$
$\operatorname{Re}Y>0$ なので $\sqrt Y$ は右半平面の正則分枝。実の正根と複素根の積を明示し、複素数の平方根を無条件に乗法的に扱わない。`mode d m p s u x` は $v^m$ を含めない。$x$ は $\mathbb C^\times$、$s$ は独立な実変数。$\partial_s$ は $x$ 固定である。

1. `rho_deriv`。$\partial_s\rho=\kappa dTz\rho$、$\partial_u\rho=\partial_s(-z\rho/(2T))$。$\partial_u\sqrt Y=-\sqrt Y/(2T)$ を先に証明する。$X=x\partial_x$ として $X^k C_{m,p}=(-p)^k C_{m,p}$。
2. `summable_modes`。$|\log |x||\le R$、$|s|\le S$、$u$ を下半平面のコンパクト集合に制限。$\log|C_{m,p}|$ の二次項は $\pi\operatorname{Im}(u)p^2/d$。任意の固定階微分について $C(1+|p|)^k\exp(-c p^2+C'|p|)$ に抑える。十分大きい $|p|$ で幾何級数に比較する補題を一度作る。局所開球で項別微分し、滑らかさ、正則性、和の並べ替えを別々に得る。
3. `rho_mass`。$u=u_\beta$ なら $b=d(y+\beta)$ とおいて $\rho=\sqrt b\,e^{-\pi b z^2}$。全実線積分は 1。中心からの距離が $\delta>0$ 以上の積分は $\sqrt2\exp(-\pi b\delta^2/2)$ 以下。核を指数の半分で二つに分け、片方を定数で抑え、残りを全実線積分にする。したがって中心を内部に含む固定区間で質量は 1 に収束する。
4. `rho_offCenter`。有界閉区間 $J$ と高さ上限 $M$ を固定する。$|p|\ge 2d(\sup_J|s|+1)$ なら $|z|\ge |p|/(2d)$。$q$ の逆べきの増大 $\exp(\pi y p^2/d)$ を吸収するため、例えば $\beta\ge 8y+1$ として指数を $-\pi\beta p^2/(8d)+R|p|$ 以下にする。さらに $\beta$ を上げれば任意の固定多項式因子と $\sqrt{y+\beta}$ を吸収できる。残る有限項で中心が $J$ にないものは最小距離を取る。結果は $X^k$ を取った後でも $O(e^{-c\beta})$。$J$ が一点の場合も使う。

## A1. 積行列と双対枠

`modeSum m j` を $p\bmod d=j$ の $C_{m,p}$ の和とする。実装は全整数の和に指示関数を掛けるか、$p=j+d\ell$ と置く。`sigma` は $q^{p^2/(2d)}x^p$ の同じ和。$a+b=m$ で
$$
M^{m,k}_{a,i;b,j}(\tau)=
\sum_{\substack{p\equiv i\ (na),\,k-p\equiv j\ (nb)}}
\exp\!\left(\kappa\tau\frac{(mp-ak)^2}{2nabm}\right).
$$
`sigma_hasSum` で `TauCeti.thetaSectionsBasis_apply`、`TauCeti.hasSum_characteristicTheta` を特性 $(0,0)$ で使う。$d=nm$、$p=j+dr$ として指数を展開すると $p^2/(2d)=dr^2/2+jr+j^2/(2d)$。最後の項が `sigma` の規格化因子。整数 $r$ を剰余類 $j$ の部分型に移し、`thetaTerm` の級数を得る。

`productFormula` の目標は `ProductFormula d`。`productCoeff` は二つの規格化済み切断の積の `repr` を出力側の規格化因子で割った値。`TauCeti.thetaSectionsBasis_repr_apply` で Fourier 係数に戻し、絶対収束で積を展開して $p+(k-p)=k$ に制限する。出力の $q^{k^2/(2nm)}$ を除いて平方完成し、周期 $\bar u$ での等式を複素共役して `starTerm` の `HasSum` を示す。チャレンジの `anomaly` は切断の積を直接用いるので、この計算式を仮定しない。

`matrix_periodic` は $k\mapsto k+nm,p\mapsto p+na$。入れ替え対称性は $p\mapsto k-p$。$M^*(u)=\overline{M(\bar u)}$ の指数は $-\kappa u$ 倍。下半平面で正則、$-\operatorname{Im}u\ge1$ で一様有界。

**`mode_product` の直接証明。** $p+r=k$、$D_0=(bp-ar)^2/(2nabm)$ と書くと
$$
\frac{p^2}{2na}+\frac{r^2}{2nb}=\frac{k^2}{2nm}+D_0,\qquad
na(s+p/(na))^2+nb(s+r/(nb))^2=nm(s+k/(nm))^2+2D_0 .
$$
従って $C_{a,p} C_{b,r}=\sqrt{2nab/m}\sqrt Y\,e^{-\kappa uD_0}C_{m,k}$。分母の非零性を先に与えて `field_simp` と `ring` で二式を証明する。絶対収束後、$(p,r)\leftrightarrow(k,p)$ で和を移し、$k\bmod nm$ で分ける。これが原稿の正則延長に相当し、複素多変数の一致定理を経由しない。

**`mode_at_conj`。** $x=e^{\kappa(r+s\tau)}$ に戻して、各項で平方完成する。
$$
\sum_{p\equiv j} C_{m,p}(s,\bar\tau,x)
=e^{\pi i d\tau s^2}\eta_{m,j},\qquad
\eta_{m,j}=\sqrt{2dy}\ \overline{e^{\pi i d\tau s^2}\sigma_{m,j}(\tau,x)} .
$$
左は $v$ 枠の係数、右の指数は $w^m/v^m$。直交積分を仮定せず定義式だけで比較できる。`mode_deck` は $G_0(C_{m,p}(s+1)v^m)=C_{m,p+d}(s)v^m$ を示す。

## A2. 補完の一意存在

$h$ は任意。`IsCompletion h H` のフィールドは `outside`（下半平面外を零延長）、`equation`（各成分の `HasDerivAt`）、`initial`（$-\operatorname{Im}u\to+\infty$ に関する `Tendsto`）の三つ。積行列の級数の収束と `productCoeff` との一致は、A1 の `ProductFormula d` を証明して使う。領域内の一致を `Set.EqOn` で証明し、領域外の規約と合わせて関数の等号を得る。
$$
Q_{m,k}(u,H)=\frac{\sqrt{2n}}{32\pi i\,Y\sqrt Y}
 \sum_{a+b=m;\ a,b>0}\sqrt{mab}
 \sum_{i,j} M^{*\,m,k}_{a,i;b,j}(u)\,H_{a,i}(u)H_{b,j}(u).
$$
`anomaly` の総和は `a : Fin m` の順序付き和。$a=0$ は `i : Fin (d.n * 0)` が空なので消える。$0<a<m$ では $b=m-a$ も $0<b<m$。`Nat.add_sub_of_le a.isLt.le` で `k : Fin (d.n*m)` を `Fin (d.n*(a.val+b))` に移し、`ProductFormula` の同じ添字に揃える。ここで `anomaly_congr_below` を示す。高さ $m$ 未満で二列が一致すれば、右辺の $m$ 成分も一致する。

**無限遠で零になる原始関数。** 正則な $f$ が $-\operatorname{Im}u\ge B_0$ で $\|f(u)\|\le C(-\operatorname{Im}u)^{-3/2}$ を満たすとする。
$$
P(u)=i\int_0^\infty f(u-it)\,dt .
$$
有限部分は局所コンパクト性、尾部は上の可積分優関数で処理する。`analyticOnNhd_integral_of_dominated` を使うか、有限積分の広義一様極限を示す。$a>0$ に対して $P(u)-P(u-ia)=i\int_0^a f(u-it)\,dt$。差商から $P'=f$ を得る。別法は `DifferentiableOn.isExactOn_of_isSimplyConnected` で原始関数を取り、有限垂直積分をその差に書き換えて局所一様極限の導関数を取る。$\|P(u)\|\le 2C(-\operatorname{Im}u)^{-1/2}$ が境界条件を与える。二解の差は連結な下半平面上で定数。

`completion_step`。高さ 1 で $H_1=h_1$。既知の低次項は無限遠で有界、$M^*$ も有界、$|Y|\ge(y-\operatorname{Im}u)/2$。従って $f=Q_{m,k}$ に上の補題が適用でき $H_{m,k}=h_{m,k}+P$。高さ $<m$ の解をそれ以上で零延長し、右辺の $m$ 成分で原始関数を作る。`anomaly_congr_below` で既存の方程式は保たれる。各成分はその高さを初めて加えた段から読み出す。唯一性も高さ帰納で同じ補題を使い、差が定数になった後に `initial` を適用する。高さ 0 は空の添字型。`HasFormula` が使う補完値は $H(\bar\tau)$。`vertical_deriv` は $dH(u_\beta)/d\beta=-iQ(u_\beta,H)$。垂直線上の ODE だけを補完の定義にしない。

## A3. 三つの場の等式

$A_{m,p}=-H_{m,[p]}C_{m,p}v^m/\kappa$、$A=\sum A_{m,p}$、$U=\sum -z A_{m,p}/(2T)$。$t=1/T,\ c=\kappa ns,\ B=A/(2T^2)$、$a=LA,\ b=LU$。$Z=\kappa X$。微分はすべて $x,v$ 固定のパラメータ微分、または表示した導分とする。

$$
ZA+t A_s=ca,\quad ZU+t U_s=cb-B,\quad A_u-U_s=Ba.
$$

最初の二式は A0 を項ごとに使う。最後は核の微分が消えた後の $-\kappa^{-1}Q$ に A1 を適用する。既存の `twice_coeff_mul_euler` によって $[A\,LA]_m=m[A^2]_m/2$。各順序付き積のスカラー比較は
$$
-\frac{\sqrt{2n}\sqrt{mab}}{\kappa\,32\pi i\,Y\sqrt Y}
=\frac{m\sqrt{2nab/m}\sqrt Y}{4T^2\kappa^2}.
$$
この式の $a,b$ は正整数の高さ。正根の等式を実数で示してから複素数に移す。$A,U$ のデッキ同変性は `mode_deck`。最初の等式を $u=\bar\tau$ に制限すると `nabla_thetaPotential` が得られる。

**制限の連鎖律。** $f=f(s,x)$ が $s$ で滑らか、$x$ で正則なら、$f^\Delta(\zeta)=f(\operatorname{Im}\zeta/y,e^{\kappa\zeta})$ について
$$
D(f^\Delta)=(\partial_s f)^\Delta,\qquad
\partial_\zeta(f^\Delta)=(Zf+T^{-1}\partial_s f)^\Delta\quad(u=\bar\tau).
$$
`restrict_D` と `restrict_Z` は $Ds=1,\ \partial_\zeta s=1/T,\ Dx=0,\ \partial_\zeta x=\kappa x$ から示す。G4 で $s$ を独立変数から実座標に戻すのはこの補題を適用するときである。

## H0. 置換と曲率

係数環は固定した $s,u$ では $\mathcal O(\mathbb C^\times)$、微分時はパラメータ付き正則関数の環。$I$ は $v'\mapsto v\exp(tA)$、$A'=I^{-1}A$、$U'=I^{-1}U$。$J=1+ta$ は定数項 1 の単元。`FormalCoordinate.substAlgEquiv` を使い、$I$ の向きは $I(v')$ でテストする。

1. `subst_parameter`。$F=I F'$ とする。$L F=J I(L'F')$、$\delta F=I(\delta F')+\delta(tA)\,I(L'F')$ を $\delta=Z,\partial_s,\partial_u$ で示す。有限次数ごとの単項式、線形性、切り詰めで十分。$I^{-1}$ の係数がパラメータで微分可能なことは逆置換の逐次構成で先に示す。
2. $P=I(\partial_u A')$、$Q=I(\partial_s U')$、$K=I(L'A'\,ZU'-ZA'\,L'U')$ と置く。$t_u=t^2$ より
$$
JP=A_u-2Ba,\quad JQ=J U_s-tb A_s,\quad JK=aZU-(ZA)b .
$$
3. [既存の `primed_curvature`](../EllipticNeighborhoods/Formal/Flatness.lean) に A3 と上の式、`IsUnit J` を渡す。$I$ の単射性から $\partial_u A'-\partial_s U'-\kappa\{A',U'\}=0$。従って $\partial_s+\kappa\operatorname{ad}_{A'}$、$\partial_\beta-i\kappa\operatorname{ad}_{U'}$ は可換。$u$ 微分を $\beta$ 微分に替える時は括弧側にも $-i$ が掛かる。

## H1. 実長方形の輸送

正次数 Hamilton 関数 $B(t)$ を使い、$\partial_t F=\{B,F\}$ とする。水平は $B_s=-\kappa A'$、垂直は $B_\beta=i\kappa U'$。下付き文字は方向を表す。初期値 $F^0$ に対し
$$
F_m(t)=F^0_m+\int_{t_0}^{t}\sum_{a=1}^m
\big(a B_a X F_{m-a}-(m-a)(X B_a)F_{m-a}\big)\,dr .
$$
積分中は $r$ で評価。次数 0 は一定。係数の $x$ 正則性とパラメータ微分にはコンパクト区間の積分微分交換を使う。解の一意性を同じ強帰納法で示す。積、括弧、合成、逆写像の公式は両辺の初期値と方程式を比較して証明する。

$T_\beta(b,a)$ を $a$ から $b$ への水平輸送、$V_s(\beta_2,\beta_1)$ を垂直輸送とする。まず垂直に初期値を運び、それを水平に解く。垂直方程式の残差は可換性により同じ水平方程式を満たし、開始位置で零。これが `rectangle`。$G'_0$ で $s+1$ の方程式が $s$ の方程式に移ることは $I$ の同変性と括弧保存から示す。

$\mu$ は無理数、$s_0=-\mu/n$、$s_-=s_0-1$。$\mathcal G_\beta=T_\beta(s_0,s_-)G'_0$、$V_\beta=V_{s_0}(y,\beta)$。長方形と周期性から
$$
\mathcal G_y V_\beta=V_\beta\mathcal G_\beta .
$$
極限前はこの形を保つ。逆写像の極限を先に取る必要がない。

## H2. 極限のための評価

**先に証明する評価。** $K_R=\{e^{-R}\le|x|\le e^R\}$、$R>0$ とし、
$$
|f|_{R,k}=\sum_{j=0}^k\sup_{K_R}|X^j f|,\qquad
N_{M,k}(B)=\sum_{a=1}^M\int_J |B_a(r)|_{R,k}\,dr .
$$
$R$ は記号から省いた。最初は具体的な有限上界で作業してもよい。$X$ は一回で微分階数を一つ消費する。$|fg|_{R,k}\le 2^k|f|_{R,k}|g|_{R,k}$、$|Xf|_{R,k}\le |f|_{R,k+1}$ を使う。

- `transport_bound`。H1 の再帰で出力 $m$ 次の $k$ 階に必要なのは初期値と Hamilton 関数の高々 $k+m$ 階。次数ごとに非負係数多項式で上界を返す。$N_{M,k+M}\le C$ の族で、各部分区間を含めて定数を共通に取る。
- `transport_stability`。二解の差の右辺を $\{B,F-\widetilde F\}+\{B-\widetilde B,\widetilde F\}$ に分ける。上の有界性の下で出力差は初期値差と $N_{M,k+M}(B-\widetilde B)$ に初期値の上界を掛けたものの和の定数倍。全ての $R,M,k$ で適用すれば動く入力の合成にも使える。$G_0$ は $R$ を $R+|\log|q||$ に広げ、単項式因子の有限階微分を定数に含める。
- `vertical_limit`。$s_0$ はどの中心とも一致しない。A0 と逆置換の有限多項式性から $U'(s_0,u_\beta)$ は各次数、各固定階で指数減衰する。$\beta_2\ge\beta_1$ の差を区間 $[\beta_1,\beta_2]$ の輸送と恒等との差に帰着し、可積分な尾部の評価を適用する。広義一様 Cauchy 極限は正則、導関数の極限とも一致。定数対角が恒等なので極限 $\mathcal T=\lim V_\beta\iota$ は次数ごとの逆を持つ。積・括弧の保存も極限に移す。$\iota$ は $v$ を $v'$ に替えるだけ。

## H3. 壁極限と共役

1. **置換誤差。** $I^{-1}v=v'\exp(-tA')$ より $A'=\sum_{j\ge1}A_j(v')^j\exp(-jtA')$。高さ $m$ の $A'-\iota A$ の項は $1\le\ell\le m-1$ に対して $t^\ell\prod_{\nu=0}^\ell A_{j_\nu}$ の定数倍、$\sum j_\nu=m$。この形を帰納法で証明する。A0 より各 $A_j$ は $s$ で $L^1=O(1)$、$L^\infty=O(\sqrt\beta)$、固定階の $X$ 微分にも同じ評価。積の一因子を $L^1$ とすると $O(\beta^{-\ell/2})$。H2 により水平輸送中の $A'$ を $\iota A$ に交換できる。
2. **中心の有限化。** $J=[s_-,s_0]$ に含まれる中心 $-p/(nm)$、$1\le m\le M$ は有限個。端点は無理数で中心にならない。外の項は A0 で一様に消える。$H_{m,j}(u_\beta)$ を $h_{m,j}$ に取り替える $L^1$ 誤差は有限個の係数差と質量 1 で制御する。中心は `ℚ` で等号判定し、異なる中心間と端点への距離の半分より小さい共通半径を取る。空集合なら恒等輸送として処理する。
3. **一中心。** 各小区間で他の中心を捨て、隙間では全項を捨てる。端点で不連続な関数の ODE を作らず、区間ごとに比較して合成する。同中心では $p/m$ が等しく括弧は零。異なる幅の核でも $B_s$ の値が互いに可換なので、$\exp(\operatorname{ad}_{\int B_s\,ds})$ を有限次数で微分すれば厳密な輸送を得る。質量の極限で $\int B_s\,ds\to\iota H_{p/m}(h)$。符号は $(-\kappa)(-1/\kappa)=1$。
4. **順序。** $s$ の増加で傾きは降順、先に作用する写像は合成の右端。従って $\mu<r_1<\cdots<r_k\le\mu+n$ のとき、極限は $E_{H_{r_1}}\circ\cdots\circ E_{H_{r_k}}\circ G_0$。例えば $n=1,\ 0<\mu<1/2$ 無理、$M=2$ では先に傾き 1 の高さ 1,2 を一緒に通り、次に $1/2$ を通る。合成は $E_{1/2}E_1G_0$。非可換性の検査は高さ 3 以上まで見る。
5. **結合。** 全 $R,M,k$ で $\mathcal G_\beta\iota F\to\iota G_\mu(h)F$。H1 の等式に $\iota F$ を代入し、H2 の動く入力に対する評価を右辺に適用すると $\mathcal G_y\mathcal T=\mathcal T G_\mu(h)$。これが G4 の入力。固定した $F$ ごとの収束だけから作用素の積の収束を推論しない。

### 最初の検算

単一モード $B_s=h q^{-p^2/(2d)}x^{-p}v^m\rho_d$ に対して、相対次数 $m$ の補正は $x$ で $m x\int B_s ds$、$v$ で $p v\int B_s ds$。[FirstWall.lean](../EllipticNeighborhoods/Hamilton/FirstWall.lean) の `firstWall_x`、`firstWall_v` は有限幅の質量因子を明示し、中心を含む区間で両者が壁の指数写像の先頭補正に収束することを示す。$p$ の符号、$v$ の次数のずれ、原稿の $\kappa$ の規約をここで確定できる。

[Checks/Roadmap.lean](../Checks/Roadmap.lean) では $n=1$、$0<\mu<1/2$、$M=2$ の傾きの列を求め、傾き $1$ と $1/2$ の単項式の交換子を高さ $3$ で検算する。
