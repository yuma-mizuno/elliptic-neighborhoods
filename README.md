# Formal neighborhoods of elliptic curves and mock modularity

This Lean 4 project classifies marked formal neighborhoods of elliptic
curves and studies when meromorphic functions on them can be reconstructed
from polar parts. It applies the lifting and completion results to the
mock modularity of q-series associated with smooth plane cubics.

| Topic | Statements | Proofs | Roadmap (Japanese) |
|---|---|---|---|
| Formal neighborhoods | [Challenge](Challenge/FormalNeighborhoods.lean) | [Solution](Solution/FormalNeighborhoods.lean) | [Roadmap](Roadmap/FormalNeighborhoods.md) |
| Mock modularity | [Challenge](Challenge/MockModularity.lean) | [Solution](Solution/MockModularity.lean) | [Roadmap](Roadmap/MockModularity.md) |

## Formal neighborhoods

Let E = ℂ/(ℤ + τℤ), where Im τ > 0, and let N be the degree-n theta
line bundle, n > 0. A [marked neighborhood](Challenge/FormalNeighborhoods.lean#L260)
is a smooth tower of complex analytic thickenings of E with normal line
identified with N. We require a compatible cylinder presentation admitting
an invariant logarithmic volume form.

1. [Classification](Challenge/FormalNeighborhoods.lean#L293).
   Marked isomorphism classes are in bijection with ∏_{m > 0} H⁰(E,Nᵐ)∨.
   Each functional gives a row of nm coefficients in the normalized theta
   basis. Every sequence has a standard model at every cut. An isomorphism
   preserving the boundary and the normal marking is unique when it exists.
   The [marking condition](Challenge/FormalNeighborhoods.lean#L270) tests
   only the boundary and the first thickening.
2. [Lifting](Challenge/FormalNeighborhoods.lean#L328).
   A polar part including its constant term extends to a formal meromorphic
   function exactly when its obstruction pairing vanishes against all
   polar parts. There is also a criterion at each finite order.
3. [Rigidity](Challenge/FormalNeighborhoods.lean#L346).
   For n ≥ 5, if all leading theta sections lift, the first row determines
   the entire sequence.
4. [Harmonic completion](Challenge/FormalNeighborhoods.lean#L459).
   For fixed τ the holomorphic anomaly equation in the lower half-plane
   has a unique solution with the given coefficients as Im u → −∞.
   Its value at u = τ̄ gives the harmonic coordinates.

## Mock modularity for plane cubics

A smooth plane cubic has normal bundle of degree 9. The
[plane cubic construction](Challenge/MockModularity.lean#L360) gives lifts
of all leading theta sections and the normalized first row
W₁ = (1,0,0,1,0,0,1,0,0). The [reconstruction equations](Challenge/MockModularity.lean#L364)
determine all higher rows Wₘ uniquely.
Their entries depend holomorphically on τ.

For m ≥ 1 and 0 ≤ k < m, set gₘ,ₖ(τ) = Wₘ,₃ₖ(τ). We prove that the
completions of these functions at u = τ̄ satisfy the
[S and T transformation laws](Challenge/MockModularity.lean#L552) of
weight 3(m−1)/2. The [antiholomorphic derivative](Challenge/MockModularity.lean#L533)
is a sum of products of lower-height completions and conjugate unary
theta series. The resulting differential depth is at most m−1.

The [plane model](FormalNeighborhoods/DegreeNine/Plane/Unseeded.lean)
uses the normalization step of the classification proof. The lifting
criterion gives the reconstruction equations. For each of S and T, the
[proof](FormalNeighborhoods/DegreeNine/Modular/FullTransform.lean)
checks the first row and applies the
[general result on changes of marking](FormalNeighborhoods/Naturality/Criterion.lean).
It uses harmonic completion to pull back the coordinates and rigidity to
identify the resulting wall sequence from its first row.

The [Fourier series](FormalNeighborhoods/DegreeNine/Fourier/Rationality.lean)
of each gₘ,ₖ has rational coefficients and converges on the upper half-plane.
For heights 2 through 5, we compute the leading exponent and the first seven
coefficients of each of the ten independent components. At height 2, with
qʳ = exp(2πirτ), the [two expansions](Challenge/MockModularity.lean#L601) are

~~~text
g₂,₀(τ) = −1/4 + (3/2)q + 3q² + 4q³ + (9/2)q⁴ + 6q⁵ + 6q⁶ + ⋯
g₂,₁(τ) = q^(3/4) (1 + 3q + 3q² + 6q³ + 3q⁴ + 9q⁵ + 4q⁶ + ⋯)
~~~

The comparison with log Gromov–Witten series assumes the height-one
normalization and the pole-lifting property. The enumerative derivation
of these assumptions is outside the scope of this formalization.

## Lean files

Import `Solution.FormalNeighborhoods` or `Solution.MockModularity` for one
solution, or `FormalNeighborhoods` for both. The [proof library](FormalNeighborhoods/)
uses Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti).

The [theorem index](docs/THEOREMS.md) links each statement to its proof.
The [module guide](docs/MODULES.md) describes the dependencies and the
finite Fourier computations in Japanese.

## Verification

Run the following commands at the repository root.

```sh
lake build Challenge Solution FormalNeighborhoods
lake env lean Checks/Statements.lean
lake env lean Checks/Dependencies.lean
lake env lean Checks/Analysis.lean
lake env lean Checks/DegreeNine.lean
lake env lean Checks/SmallCases.lean
lake env lean Checks/WallOrder.lean
```

The challenge files contain intentional `sorry` placeholders. The solutions
do not import them. [Checks/Statements.lean](Checks/Statements.lean) compares
the definitions and theorem types in the compiled modules and checks that
the 4 general theorems and 32 application theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`.

[Checks/Dependencies.lean](Checks/Dependencies.lean) lists the general results
used in the proofs of uniqueness and the S and T transformation laws. It follows
references in the compiled proofs, including private lemmas.

The Lean kernel checks the finite Fourier computations using exact rational
arithmetic. The first build can take several minutes. To regenerate the
candidate coefficients in memory and compare them with the Lean data, run
`python -B Checks/generate_degree_nine_candidates.py --check`.

## Palomar

| Result | Comparator | Metadata |
|---|---|---|
| Formal neighborhoods | [comparator.json](Palomar/FormalNeighborhoods/comparator.json) | [formalization.yaml](Palomar/FormalNeighborhoods/formalization.yaml) |
| Mock modularity | [comparator.json](Palomar/MockModularity/comparator.json) | [formalization.yaml](Palomar/MockModularity/formalization.yaml) |

## Authorship and license

Yuma Mizuno supplied the mathematics. AI agents wrote the Lean statements
and proofs. The project is distributed under the [Apache License 2.0](LICENSE).
