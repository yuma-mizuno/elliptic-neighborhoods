# Harmonic Coordinates and Projections on Formal Neighborhoods of Elliptic Curves

Let $E=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ with $\operatorname{Im}\tau>0$ be a smooth divisor in a complex surface $X$. Identify the normal bundle $N$ with the degree-$n$ theta line bundle of zero characteristic, where $n>0$. Assume that $K_X(E)$ is trivial near $E$.

## Completion and harmonic coordinates

There is a unique germ of a logarithmic volume form with residue $dz$ along $E$. For this form, the formal neighborhood of $E$ admits a unique [harmonic coordinate system](Challenge.lean#L345-L351) $(A,\phi)$. The potential $A$ has positive order and

$$
\nabla_z A=0,\qquad
\phi\colon\widehat{\mathcal O}_{X,E}
\xrightarrow{\sim}\ker\bigl(D+(LA)\nabla_z\bigr)
\subseteq\prod_{\ell\ge0}\mathcal C^\infty(N^{-\ell}).
$$

Here $\nabla$ is the Chern connection of the theta metric, $D=-(\tau-\bar\tau)\nabla_{\bar z}$, and $L$ multiplies each coefficient by its degree. The isomorphism respects the filtration and the marking and satisfies the [logarithmic form identity](Challenge.lean#L319-L343).

The wall coefficients $h$ of the standard form are independent of the cut. Let $H(h,u)$ be the unique solution of the [holomorphic anomaly equation](Challenge.lean#L455-L478) with limit $h$ as $\operatorname{Im}u\to-\infty$. In the [unitary frame](Challenge.lean#L480-L491) with fiber coordinate $w$ and dual theta coefficients $\eta_{m,j}$,

$$
A=-\frac{1}{2\pi i}\sum_{m\ge1}w^m\sum_{j=0}^{nm-1}H(h,\bar\tau)_{m,j}\,\eta_{m,j}.
$$

[Statement](Challenge.lean#L771-L784) · [Lean proof](Solution.lean#L282)

## Standard and harmonic projections

Let $\mathcal A_m$ be the space of meromorphic function germs with poles of order at most $m$ along $E$, and put $S_{\le m}=\bigoplus_{k=0}^m H^0(E,N^{\otimes k})$. The [standard projection](Challenge.lean#L703) $p$ extracts Laurent coefficients in standard coordinates. The [harmonic projection](Challenge.lean#L734) $P$ projects the polar coefficients orthogonally onto holomorphic sections and takes the mean in degree zero.

For every $m$, the maps $p,P\colon\mathcal A_m\to S_{\le m}$ satisfy $P=B\circ p$ for the same filtration-preserving [change of basis](Challenge.lean#L750-L758) $B$. For $s=(s_0,\ldots,s_m)$, write $s_+$ for its positive-degree part and set $J=d_h H(h,\bar\tau)$ through degree $m$. Then

$$
(Bs)_+=(J^{\mathsf T})^{-1}s_+,\qquad
(Bs)_0=s_0+\frac{\sum_{k=1}^m k\,h_k(s_k)}{2\pi i(\tau-\bar\tau)}.
$$

The map $P$ is injective. It is an isomorphism onto $S_{\le m}$ if the [leading coefficient map](Challenge.lean#L674) $\mathcal A_k\to H^0(E,N^{\otimes k})$ is surjective for every $1\le k\le m$.

[Statement](Challenge.lean#L786-L794) · [Lean proof](Solution.lean#L430)
