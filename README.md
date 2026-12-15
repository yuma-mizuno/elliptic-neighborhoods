# Harmonic Coordinates and Projections on Formal Neighborhoods of Elliptic Curves

Let $E = \mathbb C/(\mathbb Z+\tau\mathbb Z)$ with $\operatorname{Im}\tau>0$ be a smooth divisor in a complex surface $X$. Fix an identification of its normal bundle $N$ with the degree-$n$ theta line bundle of zero characteristic, where $n>0$. Assume that $K_X(E)$ is trivial near $E$.

## Theorem 4.3. Harmonic coordinates

There is a unique germ of a logarithmic volume form with residue $dz$ along $E$. For this form, the formal neighborhood of $E$ admits a unique [harmonic coordinate system](Challenge.lean#L346) $(A,\phi)$. The potential $A$ has positive order. The map $\phi$ identifies the completed structure sheaf with the [kernel](Challenge.lean#L271-L291) of the differential operator determined by $A$, preserving the filtration, the marking and the logarithmic form.

The wall coefficients $h$ of the standard form are independent of the cut. The potential $A$ is the [theta series](Challenge.lean#L489) of $H(h,\bar\tau)$, where $H(h,u)$ is the unique solution of the [holomorphic anomaly equation](Challenge.lean#L473) with limit $h$ as $\operatorname{Im}u\to-\infty$.

[Statement](Challenge.lean#L771-L784) · [Lean proof](Solution.lean#L282)

## Theorem 4.4. Comparison of projections

Let $\mathcal A_m$ be the space of meromorphic function germs with poles of order at most $m$ along $E$, and put $S_{\le m}=\bigoplus_{k=0}^m H^0(E,N^{\otimes k})$. The [standard projection](Challenge.lean#L703) $p$ and the [harmonic projection](Challenge.lean#L733) $P$ from $\mathcal A_m$ to $S_{\le m}$ satisfy

$$
P = B \circ p, \qquad B_{++} = (J^{\mathsf T})^{-1},
\qquad J = d_h H(h,\bar\tau).
$$

The [change of basis](Challenge.lean#L750-L758) $B$ preserves the filtration by degree. Here $B_{++}$ denotes its positive-degree block and $J$ is the derivative with respect to the initial data through degree $m$. For $s=(s_0,\ldots,s_m)$, the constant term is

$$
(Bs)_0=s_0+\frac{\sum_{k=1}^m k\,h_k(s_k)}{2\pi i(\tau-\bar\tau)},
$$

where $h_k$ acts on the theta coefficients of $s_k$.

The map $P$ is injective. It is an isomorphism onto $S_{\le m}$ if the [leading coefficient map](Challenge.lean#L674) $\mathcal A_k\to H^0(E,N^{\otimes k})$ is surjective for every $1\le k\le m$.

[Statement](Challenge.lean#L786-L794) · [Lean proof](Solution.lean#L430)
