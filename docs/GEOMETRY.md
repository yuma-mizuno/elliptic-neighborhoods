# 解析的な芽、標準形、調和座標の層

[作業順](ROADMAP.md) · [既存 API](LIBRARIES.md) · [輸送](TRANSPORT.md)

以後 $\kappa=2\pi i$、$T=\tau-\bar\tau$、$\zeta=r+\tau s$、$s=\operatorname{Im}\zeta/y$。正則枠 $v$ で証明し、$w=\exp(\pi i n\tau s^2)v$ への変換は公式の比較に集める。

## G0. 被覆上の係数と消滅

**切断の型。** $U\subset E_\tau$ に対して $\pi^{-1}U\subset\mathbb C$ 上の滑らかな複素関数 $f$ を使う。$f v^m$ が不変なら
$$
f(\zeta+1)=f(\zeta),\qquad f(\zeta+\tau)=q^{nm/2} x^{nm} f(\zeta).
$$
`smoothLaw d m` は各 $x\in U$ と各リフト $z$ での値を持たせ、格子変換則と、被覆の任意の開集合上で `TauCeti.smoothSheafModule` の切断で表されることを課す。`coeffSheaf` はこの局所条件で得る型の層。`SmoothSeries d U` はその切断の直積。`existsUnique_readGlobal_iff` は大域切断と、全係数が滑らかで `deckPull` 不変な級数との一対一対応を証明済み。証明は `sectionsEquiv` で関数と切断を往復する。

次に任意の開集合について `readSection` が単射で、像が $\pi^{-1}U$ 上の同じ条件の級数に一致することを示す。`readLocal` の零延長は開集合の内部でだけ微分する。`Compatible` の制限条件から各点近傍での演算が貼り合うことを導く。

**微分。** $d_m=nm$ と置く。係数 $f$ に作用する三作用素は
$$
Lf=mf,\quad Df=-T\partial_{\bar\zeta}f,\quad
\nabla_m f=\partial_\zeta f-\kappa d_m s f.
$$
`normalD` を使い、$\partial_\zeta f$ は `TauCeti.wirtingerDeriv f ζ 1`。$D=\partial_s-\tau\partial_r$、$\partial_\zeta=(\partial_s-\bar\tau\partial_r)/T$ は $(r,s)$ 上での式。$\tau$ 平行移動で乗数の正則微分が生む $\kappa d_m$ と $s+1$ の項が相殺する。積では $d_{a+b}=d_a+d_b$ を使う。局所 $v$ そのものには $Dv=0$、$\nabla v=-\kappa ns v$。$\omega=d\log v+\kappa ns\,d\zeta$、$\lambda=d\bar\zeta/T$ で $df=(Lf)\omega+(\nabla f)d\zeta-(Df)\lambda$ を各係数で確認する。

**`normalD_global_zero`。** $m>0$ とし $Dp=0$。`normalD_eq_zero_iff` から $p$ は整関数。$H_m=\exp(2\pi d_m y s^2)$ は $v$ 枠での係数の二乗ノルムの重みで、$H_m|p|^2$ は二重周期的。実部と虚部を $(r,s)$ に戻しそれぞれ床関数を引けば、閉基本平行四辺形上の上界 $C$ が全平面で使える。$H_m\ge1$ より Liouville で定数。$s\to+\infty$ に沿い $H_m\to\infty$ なので定数は零。$m=0$ では定数まで。重みの正符号をテストする。

**`harmonic_exact_zero`。** $m>0$ を固定し、$p,B$ は同じ次数の大域係数で $Dp=-mB$、$\nabla_m B=0$ とする。$g=H_m p\overline B$ は周期的で
$$
Dg=H_m(Dp)\overline B-T H_m p\,\overline{\nabla_m B}.
$$
実際 $D H_m=4\pi d_m y sH_m$。$D=\partial_s-\tau\partial_r$ を使い、単位正方形上で二つの積分をそれぞれ端点の差にする。Fubini は連続性から適用する。従って $m\int H_m |B|^2=0$。連続な非負関数の積分が零なので内部で零、閉包と周期性で全平面で零。`normalD_global_zero` から $p=0$。この二補題で一意性に必要な解析は足りる。

## F1–F2. 形式座標と Poisson 代数

**局所代入。** 小円板 $V$ 上で $Z=\zeta+P$、$V_1=vR$、$P\in F^1$、$R_0$ は可逆。正則係数 $f_j$ を持つ級数に対して
$$
\phi\Big(\sum_j f_j v^j\Big)=
\sum_{j,k\ge0}\frac{\partial_\zeta^k f_j}{k!}\,P^k(vR)^j .
$$
高さ $M$ には $j+k\le M$ だけ残る。零次の基底写像が $b(\zeta)$ なら導関数をそこで評価する。`pull_mul` は Leibniz と二項定理、`pull_comp` は有限 Taylor 式をもう一度適用し、余りが $F^{M+1}$ に入ることから得る。滑らかな標的係数を正則関数として再展開しない。必要な合成は正則座標変更の後の引き戻し、または固定した基底での法変数置換である。

**G1b で使う局所計算。** F1 の段階では、境界で評価写像を誘導する濾過代数射を正則係数級数上で考える。点 $z_0$ で標的の各係数を評価し、法次数 $M$ で切る。$(\zeta-z_0,v)$ の像は $(v)$ に入るのでその $M+1$ 乗は消える。正則関数を点で有限 Taylor 展開し剰余を因数分解する。これで各点の値が座標像だけで決まり、開集合で一致する。代数射の解析位相に関する連続性を追加仮定しない。

**対数形式。** `PreservesForm` に合わせて、局所 1 形式を $(\omega,d\zeta,\lambda)$ に関する 3 成分で、2 形式を順序対 $(01,02,12)$ の小行列式で実装する。$d\log(vR)=d\log v+R^{-1}dR$ を用い、法変数を逆にする操作を避ける。`pull_form_comp` は連鎖律。$Z$ の基底移動を含む場合に `FormalCoordinate` 一つでは不足する。

**括弧。** $X=x\partial_x=\partial_\zeta/\kappa$ とし $\{f,g\}=Lf\,Xg-Xf\,Lg$。$\{x^{-p}v^a,x^{-r}v^b\}=(pb-ar)x^{-(p+r)}v^{a+b}$。$L,X$ の可換性から Jacobi を展開して示す。$H\in F^1$ で $\operatorname{ad}_H(F^k)\subset F^{k+1}$。高さ $M$ では $\exp(\operatorname{ad}_H)$ を $0\le j\le M$ の和で計算する。反復 Leibniz から積と括弧の保存を、負号を入れて逆と両立性を示す。`flow_add_of_commute` は同傾きの壁をまとめるために使う。$\zeta$ は $\mathbb C^\times$ 上の大域関数ではないので $X$ はそこで直接定義する。

## G1a. 完備化とチャートの切断

最初に `EllipticNeighborhoods/Geometry/Completion.lean` で以下の二つの `example` を `theorem formal_ext_cut`、`theorem cut_restrict` として公開する。型と証明は現行の import で検査した。最初の補題は点ごとの両立族を使って**既に切断である二元**を比較する。切断の存在は別途 `completeLaw` で示す。

```lean
import EllipticNeighborhoods.Geometry.Harmonic

namespace EllipticNeighborhoods
open TopologicalSpace

variable {d : Data} {S : Surface d} {U V : Opens d.E}

example {F G : Formal S U}
    (h : ∀ (x : U) (m : ℕ), cut S x m (F.val x) = cut S x m (G.val x)) : F = G := by
  apply Subtype.ext
  funext x
  exact AdicCompletion.ext_evalₐ (h x)

example (h : U ≤ V) (F : Formal S V) (x : U) (m : ℕ) :
    cut S x m ((restrict h F).val x) =
      cut S x m (F.val ⟨x.val, h x.property⟩) := by
  rfl

end EllipticNeighborhoods
```

以下で $i$ をパッチ、$U_i=i.U$、$W_i=\pi(U_i)$ とする。順に各段の局所表示とその逆を用意する。

1. `Surface.ι` は Tau Ceti の解析的埋め込み。`Data.proj_shift`、`change_axis`、`change_analytic` は証明済み。次は `patch_cover`。埋め込みの局所標準形と格子商の局所逆を合成し、境界座標を $\zeta$ に取る。法変数の調整は不要。`differential` は法空間の同型を通して $dt_i=c_i\,dv$ と読む。逆座標の法方向の微分を入れて $c_i\ne0$ を導く。標準座標の法方向の先頭係数は $1/c_i$、層射による $t_i$ の像の先頭係数は $c_i$。
2. `patch_image_open` と `represents_unique`。$\pi$ が局所微分同相なので $W_i$ は開。$U_i$ 上で射影した二点が等しければ `i.axis` の第一成分で元の二点が一致する。よって $U_i\to W_i$ は開埋め込みで全射。$f=z,t,\operatorname{rep}(\Omega_i)$ の各々に対し、$f\circ i.e$ が境界の各点の近傍で正則であることを示す。`TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_nhds_eq_iff` で茎の元を取り、`AdicCompletion.of` で両立族に送る。同じ $f\circ i.e$ と `AdicCompletion.evalₐ_of` が各 `liftAt` の証人になる。`toFilterGerm_nhds_injective` と全射性で `Represents` の証人の一意性を示す。G4 の `OnChart` と G5 の局所比較で同じ三切断を使う。
3. $R_x=\mathcal O_{\mathcal U,\iota(x)}$、$I_x=\ker(R_x\to\mathcal O_{E,x})$。`Stalk` と `boundaryIdeal` は `TauCeti.holomorphicStructureSheaf` と `stalkPrecomp` で定義済み。`Tower S x` は $\varprojlim_m R_x/I_x^m$。`completeLaw` の量化順序は
   $$
   \forall m,\ \forall x\in W,\ \exists W'\subset W\text{ 開},\ x\in W',\
   \exists f,\ \forall y\in W',\quad F_y\bmod I_y^m=[f]_{\iota(y)}\bmod I_y^m .
   $$
   `underlying` との等式で同じ $f$ が各 $\iota(y)$ で正則な芽を持つことを要求する。各点で正則代表と一致する近傍の和を取れば、その和で $f$ は正則。逆向きには局所代表を外で零延長する。この条件が $m$ 段の商層の切断であることを直接表す。全 $m$ で共通の近傍を取らない。点ごとの逆極限だけでは切断にならず、完備化と茎を取る操作の交換も使わない。
4. `boundaryIdeal_chart`。$x=\pi z$ で曲面側の茎を $i.e$ で、楕円曲線側を局所逆でそれぞれ平面上の茎に移す。写像は正則代表の合成、逆性は近傍での一致と `toFilterGerm_nhds_injective` を使う。`toFilterGerm_stalkPrecomp` と `i.axis` から制限写像が `restrictHyperplane z 0` に対応する。`ker_restrictHyperplane` により $I_x=(t_i)$。`hyperplaneQuotientEquiv` と `hyperplaneQuotientEquiv_mk` で定数項を読む。法方向の除算の一意性には $t_i\ne0$ と茎の整域性を使う。
5. `chartJetEquiv`。$m$ 段の切断は各 $x\in W_i$ に $R_x/I_x^m$ の元を与え、`liftAt` と同じ局所可表性を持つ族として扱う。$m=0$ では自明環、$m=1$ では境界上の正則関数。$m+1$ 段の局所代表から定数項を $t_i$ 方向に定数延長して引き、$t_i$ で割る。差が $(t_i^{m+1})$ に属すれば商の差は $(t_i^m)$ に属す。帰納法で次数 $0,\ldots,m-1$ の係数が代表に依存しないことを示し、開集合上で貼る。逆は有限多項式。積、制限、切り詰めが可換なことを示す。
6. `completedChartEquiv`。$U_i$ 上の正則係数の級数へ写すとき、係数 $j$ は `cut S x (j+1)` から取る。逆は各点で次数 $<m$ の部分和の芽を $I_x^m$ で割る。この族を `Tower` にまとめ、各 $m$ の有限和が正則なので `completeLaw` を満たす。両側の逆性は `formal_ext_cut` と係数の外延性。`cut S x m` の全点での消滅と $m$ 未満の係数の消滅が同値になる。`Series` で計算する際は `sameOn i.U` を使う。全域延長した代表の等号を結論にしない。

## G1b. 変換と任意の層射

- `chart_transition`。同じ切断を二つの片で展開し、$\pi z=\pi z'$ なら $z'=z+a+b\tau$ と書く。各 $m$ 段で有限多項式を選び、`change i j` の両成分の `Series.jet` を代入する。`change_axis` と `change_analytic` により零次項と Taylor 展開が使える。F1 の合成則と切り詰め両立性から `alongTransition` による等式を得る。
- `pull_ext`。`Compatible` で一点の周りへ制限し、`completedChartEquiv` を介して F1 の局所計算を適用する。`IsLocalIso.boundary` が零次での評価を、`filtered` が有限段での計算を保証する。`OnChart` の $Z,T$ の像が一致すればすべての切断で一致する。ここでは候補に Taylor 代入の表示を仮定しない。
- `leading_image`。$F=\sum_{j\ge m} f_j t_i^j$ なら $[\phi F]_m=f_m c_i^m$。$m=0,1$ で境界と余法束、$m=2$ で $t_i^2$ の像を検査する。$c_i$ の逆数が現れるのは標準座標の向きである。

## G1c. 対数形式の正規化

`Glues` の等式で法変数の一次係数を取る。境界の Jacobian は法方向の乗数なので、非零の乗数を消去すれば留数が貼り合う。周期性と Liouville により留数は非零定数倍の $d\zeta$。`trivial` から自明化を取り、この定数で割る。二つの正規化の比から 1 を引いた形式関数の最初の非零係数は $N^{-m}$ の正則大域切断なので G0 で消える。各点で Taylor 展開の単射性を使い、元の正則芽として一意性を示す。

## G2. 被覆上の形式的適合座標

$\mathbb C^\times\to E_\tau$ に境界の形式近傍を引き戻す。十分小さい開集合で被覆の局所逆があり、デッキ変換は $x\mapsto qx$。引き戻された余法束は $\bar v$ で自明。**曲面全体の Stein 近傍を作る工程を省ける**。

- $x$ は法次数 0、$v_0$ は法次数 1 から始める。$k-1$ 次まで貼り合う持ち上げを $k$ 次まで各片で任意に延長し、差を $\bar v^k$ で割る。商は $\mathbb C^\times$ の開被覆上の正則関数 $c_{ij}$。同じ切断の差なので三重和が零。既存の `split_lift_error` で得た $b_i$ を使って $b_i\bar v^k$ を引く。$k=1$ で $v_0$ の指定を変えない。`assemble` で両立族を取る。
- $x,v_0$ での局所展開は対角が可逆なため逐次逆がある。$\Omega=(1+\sum_{j>0}u_jv_0^j)d\log v_0\wedge d\zeta$ を $v=v_0\exp(\sum_{j>0}u_jv_0^j/j)$ により補正する。$d\zeta=dx/(\kappa x)$。$L$ で微分し先頭項と形式を検査する。
- `deck_logJac` で、得られた $G$ は $x\mapsto qx+O(v)$、$v\mapsto q^{-n/2}x^{-n}v+O(v^2)$、括弧を保存することを示す。被覆上の座標表示と元の層の降下データが一致することを記録する。この議論が与える座標は形式的であり、原稿の正則な適合座標の収束は主張しない。

## G3. $G$ から列 $h$ を計算する

**差分の分解。** $m>0,d=nm$、$u_j=q^{-j^2/(2d)}x^{-j}v^m$ に対して $G_0u_j=u_{j+d}$。$R=\sum r_jx^{-j}v^m$ なら $\tilde r_j=q^{j^2/(2d)}r_j$。`summable_laurent_all_radii` の添字を $-j$ として使う。各剰余類の $h_{m,i}=\sum_{j\equiv i}\tilde r_j$ は絶対収束する。$\mu<j/m\le\mu+n$ は各類を一回ずつ含むので、対応する壁の和 $W_m$ から $R$ を引いた $g$ は各類の正規化した和が零。

$$
(1-G_0)K=g,\qquad
\tilde k_j=\sum_{\ell\ge0}\tilde g_{j-\ell d}=-\sum_{\ell>0}\tilde g_{j+\ell d}.
$$

$j<0$ なら左、$j\ge0$ なら右の和で、元の係数に戻したときの因子は $|q|^{(r^2-j^2)/(2d)}\le1$。任意 $B>1$ に対して $\sum |g_r|(2B)^{|r|}<\infty$ から $|k_j|\le C(2B)^{-|j|}$ を得る。よって $\sum|k_j|B^{|j|}<\infty$ で正則な $K$ に戻せる。差分で検算し、同次解の正規化係数は周期的かつ両端で零に収束するので一意。`split_degree` は $(h_m,K)$ の一意存在を返す。

**テータ双対との照合。** `wallCoeff_eq_CT` では $\operatorname{CT}_{x,v}(R\,\sigma_{m,i}v^{-m})=\sum_{j\equiv i}\tilde r_j$ を半径 1 上の絶対収束と積の定数項で証明する。列を $S_m^\vee$ の元と同一視する際は、正則切断の Laurent 係数に $a_{r+d}=q^{r+d/2}a_r$ を適用し、$q^{-r^2/(2d)}a_r$ が剰余類で一定になることを示す。各 $\sigma_{m,i}$ の支持は互いに素で係数は非零なので一次独立。この比較は A1 の `sigma_hasSum` を示した後に独立に行える。

**先頭次数での帰納。** $G^{<m}$ は低次壁から作った順序積に $G_0$ を右から合成したもの。$\Psi=G(G^{<m})^{-1}$ が相対次数 $m$ 未満で恒等なら、最初の差は積と括弧を保つ関係を一次化した導分。具体的には $\Psi x/x=1+p_m+\cdots,\ \Psi v/v=1+l_m+\cdots$ で、両補正項は次数 $m$。`pull_ext` と Taylor で導分 $p_m X+l_m L$ を得る。括弧保存から $Xp_m+m l_m=0$、ゆえに $R=p_m/m$ の Hamilton 導分。ここでは自己同型全体の対数は不要。

$E_K G E_{-K}$ の誤差は $R+(1-G_0)K$。`split_degree` を適用して $W_m$ に一致させる。$K$ による座標変更の無限合成は各次数で安定する。二つの標準表示の間の座標変更にも同じ先頭次数の議論を適用し、一意性を示す。切断点を移すときは $G_0H_s=H_{s+n}$ と区間分割で `prop:ordered-product` の共役を示す。原稿で選んだ $h$ と同じ列であることをここで確定する。

## G4. 輸送を層の射にする

[H3](TRANSPORT.md) で得た $\mathcal T$ を使い、$S_s=T_{\bar\tau}(s,s_0)\mathcal T$、$\phi_s=I_{s,\bar\tau}S_s$ とする。$G'_0S_{s+1}=S_sG_\mu$、$G_0I_{s+1}=I_sG'_0$ なので $G_0\phi_{s+1}=\phi_sG_\mu$。$\phi_s x,\phi_s v$ を $\zeta=r+s\tau$ に制限する。$\phi_s x/x$ は定数項 1 なので、局所基底座標の像は $\zeta+\kappa^{-1}\log(\phi_s x/x)$。これと法変数の像で F1 の代入を作る。$1$ 周期と $\tau$ 周期の両方を検査し、重なりでは `pull_ext` を使う。ここで得た写像は標準座標の関数に作用する。元の曲面上の切断への作用は次の順で作る。

1. **大域切断 $A$。** `NormalWalls g Ω h` から一つの無理数 $\mu$ における `Presents` の証人 $B$ を取る。A2 の同じ解 $H$ で $F=\mathrm{thetaPotential}(H(\bar\tau))$ を作る。A0、A1、A3 により全係数の実滑らかさ、任意の格子移動に関する `deckPull` 不変性、$\nabla F=0$ を示す。`(existsUnique_readGlobal_iff d F).mpr` で $A$ と `readGlobal A = F` を得る。`coeff_zero_thetaPotential` が `positive` を与える。
2. **局所代入の向き。** `(B i).act` は標準関数を元の $(z_i,t_i)$ に引き戻す。$W_i$ 上で元の切断 $f$ を `completedChartEquiv` で展開し、`(B i).act` の局所逆で標準座標へ戻し、最後に輸送した二つの像を代入する。逆は $Z_0=z_i$、$R_0=1/c_i$ を使って相対次数ごとに作る。$t_i$ の像の一次係数が $c_i$ になることを検算する。輸送した滑らかな係数を正則関数として再展開しない。
3. **重なりと全開集合。** `Presents` の二座標の式と H3 の共役を、整数移動と $\tau$ 移動に分けて使う。負の移動は二片を入れ替え、逆写像で戻す。切り詰め $M$ ごとに等式を示した後、G1b で任意の正則切断に広げる。$W\subset E_\tau$ に対して $W\cap W_i$ に制限し、各リフト上で値を定める。選んだ片によらず滑らかで変換則を満たすことを示し、G0 の `mem_range_readSection_iff` で `InKernel` の第一条件を得る。積・和・スカラー保存を各片で確認して `p.φ W` を束ねる。$U\subset W$ 上で同じ片を使えば `Compatible` が従う。
4. **`OnChart` の証人。** G1a の $W_i,Z,T,u$ を使う。$T$ はここでは局所方程式の完備化。$R=\phi(T)/v$ として外積の三成分を `PreservesForm` の順で照合する。$\rho_i$ の像には必ず $\phi(u)$ を使う。

**形式と核。** $s$ 固定で $S_s$ は $d\log v'\wedge d\zeta$ を保存する。$\partial_s+\kappa\operatorname{ad}_{A'}$ による収縮が零なので、$ds$ を含む成分は $ds\wedge dA'$ に決まる。代入後は
$$
d\log(v\exp(A/T))\wedge d\zeta+ds\wedge dA
=\omega\wedge d\zeta+dA\wedge\lambda
=\omega\wedge(d\zeta+(LA)\lambda).
$$
ここでは $u=\bar\tau$ を固定し、$ds=d\zeta/T-\lambda$ を使用する。最後の等号は $\nabla A=0$。$K_A$ は $\omega$ と $d\zeta+(LA)\lambda$ の両方で零になる。像の二座標の微分は独立で、上の外積への収縮が零ならそれぞれの収縮も零。先頭小行列式が単元であることを明示して示す。`pull_mul` と連鎖律で像の全体が核に入る。

**全単射。** 局所式で $\phi$ は次数 $m$ の先頭係数を $c_i^m$ 倍するので単射。局所的に $K_A F=0$、$F\in F^m$ なら $[F]_m$ は $D$ で消える。`normalD_eq_zero_iff` で正則なので、その係数を $c_i^m$ で割った先頭項を持つ正則局所級数の像を引いて $F^{m+1}$ に進む。固定した座標円板で全次数を処理し、`assemble` を使う。局所逆は単射性で貼り合い、濾過も保つ。`IsLocalIso.image` の逆包含では、局所逆で得た原像を `completedSheaf` の貼り合わせで $W$ 全体に戻す。`filtered` は G1a の切り詰めと `leading_image` の非零性を使う。`boundary` は任意の代表 $a$ について、`cut` の $m=1$ で同じ像を持つ二代表の差が `boundaryIdeal` に入ることと境界での評価を使う。任意の開集合の正則関数を曲面に大域延長できるとは仮定しない。

## G5. すべての候補の一意性

$\Delta=\phi_1-\phi_2$ とし、$m=1$ では境界・余法束の条件から次の帰納不変量を得る。
$$
A_1-A_2\in F^m,\quad \Delta(\widehat{\mathcal O})\subset F^m,\quad
\Delta(\mathcal I)\subset F^{m+1}.
$$
1. 基底リフトの差は重なりで定数と $\mathcal I$ の和。従って $p=[\Delta\zeta]_m$ は $N^{-m}$ の大域係数になる。二つの核方程式を引くと、$\nabla\phi_i\zeta$ の定数項が 1 なので $Dp=-m[A_1-A_2]_m$。右辺の係数は $\nabla_m$ で消える。G0 で双方零。
2. G1b の `pull_ext` と法座標での一致次数から $\Delta(\widehat{\mathcal O})\subset F^{m+1}$ に進む。特に正則単元の像は次数 $m$ まで一致する。法座標の像を $vR_i$ と書き、$R_1/R_2=1+bv^m+\cdots$ を取る。法座標を単元倍しても $b$ が変わらないのでこれも大域係数。$K_{A_i}(vR_i)=0$ の差を次数 $m+1$ で取る。$A_1-A_2\in F^{m+1}$、$\nabla(vR_i)\in F^1$ なので $Db=0$。共通の先頭係数が 1 でない枠ではその正則単元を割る。G0 で $b=0$。
3. 局所生成元と積の差の公式から $\Delta(\mathcal I)\subset F^{m+2}$。全次数での一致を級数の外延性と射の自然性から組の等号にする。最後は `readGlobal_injective` と各開集合での代数準同型の外延性を使う。`OnChart` から使うのは局所座標の存在と余法束の条件で、二形式の恒等式を帰納ステップに使う必要はない。
