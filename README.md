# Harmonic Coordinates and Projections on Formal Neighborhoods of Elliptic Curves

Let E = ℂ/(ℤ + τℤ), with Im τ > 0, be a smooth divisor in a complex surface X. Fix an identification of its normal bundle N with the degree-n theta line bundle of zero characteristic, where n > 0. Assume that K<sub>X</sub>(E) is trivial near E.

## Completion and harmonic coordinates

There is a unique germ of a logarithmic volume form with residue dz along E. For this form, the formal neighborhood of E admits a unique [harmonic coordinate system](Challenge.lean#L345-L351) (A, φ).

The potential A has positive order and satisfies ∇<sub>z</sub>A = 0. Let ℱ be the completed structure sheaf of X along E. The map φ gives an isomorphism

<p align="center">
φ : ℱ ≅ ker(D + (LA)∇<sub>z</sub>) ⊆ ∏<sub>ℓ ≥ 0</sub> 𝒞<sup>∞</sup>(N<sup>−ℓ</sup>).
</p>

Here ∇ is the Chern connection of the theta metric, D = −(τ − τ̄)∇<sub>z̄</sub>, and L multiplies each coefficient by its degree. The isomorphism respects the filtration and the marking and satisfies the [logarithmic form identity](Challenge.lean#L319-L343).

The wall coefficients h of the standard form are independent of the cut. Let H(h, u) be the unique solution of the [holomorphic anomaly equation](Challenge.lean#L456-L478) with limit h as Im u → −∞. In the [unitary frame](Challenge.lean#L480-L491), let A<sub>m</sub> be the coefficient of w<sup>m</sup> in A and let η<sub>m,j</sub> denote the dual theta coefficients. For every m ≥ 1,

<p align="center">
2πi A<sub>m</sub> = −∑<sub>j = 0</sub><sup>nm − 1</sup> H(h, τ̄)<sub>m,j</sub> η<sub>m,j</sub>.
</p>

[Statement](Challenge.lean#L771-L784) · [Lean proof](Solution.lean#L282)

## Standard and harmonic projections

Let 𝒜<sub>m</sub> be the space of meromorphic function germs with poles of order at most m along E. Write S<sub>k</sub> = H⁰(E, N<sup>⊗k</sup>) and S<sub>≤m</sub> = S<sub>0</sub> ⊕ ⋯ ⊕ S<sub>m</sub>.

The [standard projection](Challenge.lean#L703) p extracts Laurent coefficients in standard coordinates. The [harmonic projection](Challenge.lean#L734) P projects the polar coefficients orthogonally onto holomorphic sections and takes the mean in degree zero.

For every m, the two maps from 𝒜<sub>m</sub> to S<sub>≤m</sub> satisfy **P = B ∘ p** for the same filtration-preserving [change of basis](Challenge.lean#L750-L758) B. Let J be the derivative of H(h, τ̄) with respect to h through degree m. For s = (s<sub>0</sub>, …, s<sub>m</sub>), write s<sub>+</sub> for its positive-degree part. Then

<p align="center">
(Bs)<sub>+</sub> = (Jᵀ)⁻¹ s<sub>+</sub>,<br>
(Bs)<sub>0</sub> = s<sub>0</sub> + (∑<sub>k = 1</sub><sup>m</sup> k h<sub>k</sub>(s<sub>k</sub>)) / (2πi (τ − τ̄)).
</p>

The map P is injective. It is an isomorphism onto S<sub>≤m</sub> if the [leading coefficient map](Challenge.lean#L674) from 𝒜<sub>k</sub> to S<sub>k</sub> is surjective for every 1 ≤ k ≤ m.

[Statement](Challenge.lean#L786-L794) · [Lean proof](Solution.lean#L430)
