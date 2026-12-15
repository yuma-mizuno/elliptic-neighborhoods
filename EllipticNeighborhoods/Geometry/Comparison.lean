module

public import Mathlib.Topology.Covering.Basic
public import EllipticNeighborhoods.Walls.Standard

/-!
Local charts encode the marked germ and its formal sections. The comparison conditions
relate these data to neighborhoods, finite jets and the deck action on a cylinder cover.
-/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

open Series

/-! ## Comparing local descriptions with geometric data on a neighborhood -/

/-- A trivialization of the log canonical bundle on a neighborhood covered by chart domains.
The forms agree on all overlaps and have neither zeros nor poles off the curve. -/
def OnNeighborhood (S : Surface d) (ρ : Volume S) : Prop :=
  ∃ V : Patch S → Opens Plane,
    (∀ i, axis i.U ⊆ V i ∧ (V i : Set Plane) ⊆ i.e.target ∧
      AnalyticOnNhd ℂ (rep (ρ i).val) (V i) ∧
      ∀ p ∈ V i, rep (ρ i).val p ≠ 0 ∧
        (p.2 = 0 ↔ i.e.symm p ∈ Set.range S.ι)) ∧
    (∀ x, ∃ i : Patch S, S.ι x ∈ i.e.source ∧ i.e (S.ι x) ∈ V i) ∧
    ∀ (i j : Patch S) p, p ∈ V i → i.e.symm p ∈ j.e.source → change i j p ∈ V j →
      p.2 * rep (ρ j).val (change i j p) * jac (change i j) p =
        (change i j p).2 * rep (ρ i).val p

/-- Linear identifications of the normal fibers with `ℂ` for each choice of lift. -/
abbrev Marking (S : Surface d) :=
  ∀ (x : d.E) (z : ℂ), d.proj z = x → S.Normal x ≃ₗ[ℂ] ℂ

/-- The marking is lattice-equivariant and holomorphic in every local normal frame. -/
def HolMark (S : Surface d) (b : Marking S) : Prop :=
  (∀ x z l hz hw v, b x (d.shift l z) hw v = d.factor l z * b x z hz v) ∧
  ∀ i : Patch S, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f i.U ∧ ∀ z ∈ i.U,
    ∀ h : i.e.symm (z, 0) = S.ι (d.proj z),
      f z = b (d.proj z) z rfl (S.ι.isImmersion.normalClass _ (by simp)
        (h ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e.symm (z, 0) (0, 1) :
          TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z))))

/-- Charts cover E, and the local marking and volume conditions characterize boundary germs. -/
def GermComparison (S : Surface d) : Prop :=
  (∀ z : ℂ, ∃ i : Patch S, z ∈ i.U) ∧
  (∀ ρ, Glues S ρ ↔ OnNeighborhood S ρ) ∧
  ∀ b : Marking S, (HolMark S b ∧ ∃ ρ, OnNeighborhood S ρ) ↔
    ∃ g : BoundaryGerm d, ∃ e : g.S = S, e ▸ g.mark = b

/-- The holomorphic stalk modulo the `m`-th power of the boundary ideal. -/
abbrev JetAt (S : Surface d) (x : d.E) (m : ℕ) :=
  Stalk S x ⧸ (boundaryIdeal S x ^ m)

/-- A section of ι⁻¹(𝒪/𝓘^m) locally represented by holomorphic sections on the surface. -/
def QuotientSection (S : Surface d) (W : Opens d.E) (m : ℕ)
    (a : ∀ x : W, JetAt S x m) : Prop :=
  let OX := (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Plane) S.M).presheaf
  ∀ x : W, ∃ U : Opens S.M, S.ι x ∈ U ∧ ∃ f : OX.obj (Opposite.op U),
    ∀ (y : W) (hy : S.ι y ∈ U),
      a y = Ideal.Quotient.mk _ (CategoryTheory.ConcreteCategory.hom (OX.germ U _ hy) f)

/-- On each open set the completed sections are the inverse limit of the finite jet sections. -/
def CompletionLimit (S : Surface d) : Prop :=
  ∀ W : Opens d.E,
    (∀ (F : Formal S W) m, QuotientSection S W m fun x ↦ cut S x m (F.val x)) ∧
    (∀ (F : Formal S W) m n (h : m ≤ n) (x : W),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := boundaryIdeal S x) h)
        (cut S x n (F.val x)) = cut S x m (F.val x)) ∧
    ∀ a : ∀ m, ∀ x : W, JetAt S x m, (∀ m, QuotientSection S W m (a m)) →
      (∀ m n (h : m ≤ n) (x : W),
        Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := boundaryIdeal S x) h) (a n x) = a m x) →
      ∃! F : Formal S W, ∀ m (x : W), cut S x m (F.val x) = a m x

/-- A connected cover of a neighborhood of E with lifted boundary ℂ/ℤ and deck shift by τ. -/
structure CylinderCover (S : Surface d) where
  V : Opens S.M
  Y : Type
  [top : TopologicalSpace Y]
  [connected : ConnectedSpace Y]
  π : Y → V
  covering : IsCoveringMap π
  lift : ℂ → Y
  continuous : Continuous lift
  over : ∀ z, (π (lift z)).val = S.ι (d.proj z)
  fiber : ∀ z w, lift z = lift w ↔ ∃ a : ℤ, w = z + a
  full : ∀ y, (π y).val ∈ Set.range S.ι → ∃ z, lift z = y
  deck : Y ≃ₜ Y
  over_id : ∀ y, π (deck y) = π y
  shift : ∀ z, deck (lift z) = lift (z + d.τ)

attribute [instance] CylinderCover.top CylinderCover.connected

/-- A formal section on the cover given by compatible jets in the stalks downstairs. -/
def CoverSection {S : Surface d} (Cyl : CylinderCover S)
    (F : ∀ z, Tower S (d.proj z)) : Prop :=
  (∀ z w, Cyl.lift z = Cyl.lift w → HEq (F z) (F w)) ∧
  ∀ m z, ∃ f : S.M → ℂ, ∀ᶠ w in 𝓝 z, ∃ a : Stalk S (d.proj w),
    underlying S _ a = (f : Germ (𝓝 (S.ι (d.proj w))) ℂ) ∧
      cut S _ m (F w) = Ideal.Quotient.mk _ a

/-- The truncations of the chart series L agree with F modulo every power of the boundary ideal. -/
def Reads {S : Surface d} (i : Patch S) (F : ∀ z, Tower S (d.proj z)) (L : Series) : Prop :=
  ∀ z ∈ i.U, ∀ m, ∃ a : Stalk S (d.proj z),
    underlying S _ a =
      ((fun y ↦ ∑ k ∈ Finset.range m, coeff k L (i.e y).1 * (i.e y).2 ^ k) :
        Germ (𝓝 (S.ι (d.proj z))) ℂ) ∧ cut S _ m (F z) = Ideal.Quotient.mk _ a

/-- The cylinder coordinate `x = exp(2πiz)` as a series constant in the normal variable. -/
def expBase : Series := C (fun z ↦ Complex.exp (kappa * z))

/-- Global formal coordinates `x` and `v` on the cover realize the deck action at each order. -/
def GlobalStandard (g : BoundaryGerm d) (Ω : Volume g.S) (Cyl : CylinderCover g.S)
    (h : Walls d) (μ : ℝ) (B : g.Chart → ChartMap) : Prop :=
  Adapted g Ω B ∧ ∃ x v : ∀ z, Tower g.S (d.proj z),
    CoverSection Cyl x ∧ CoverSection Cyl v ∧
    (∀ i, Reads i x ((B i).act expBase) ∧ Reads i v (X * (B i).R)) ∧
    ∀ M : ℕ, ∃ ss : List ℚ, IsSlopeList d μ M ss ∧
      ∀ (i j : g.Chart) z w, z ∈ i.U → Cyl.lift w = Cyl.deck (Cyl.lift z) →
        w ∈ j.U →
        ∀ F ∈ ({expBase, X} : Set Series),
          agreesThrough M z (alongTransition (change i j) ((B j).act F))
            ((B i).act (standardStep h ss F))

/-- Both coordinate series agree coefficientwise on the domain of every patch. -/
def SameCharts (g : BoundaryGerm d) (B B' : g.Chart → ChartMap) : Prop :=
  ∀ i, sameOn i.U (B i).Z (B' i).Z ∧ sameOn i.U (B i).R (B' i).R

/-- A cover exists. On each cover the two descriptions agree, with unique charts for fixed `h, μ`. -/
def CoverComparison (g : BoundaryGerm d) (Ω : Volume g.S) : Prop :=
  Nonempty (CylinderCover g.S) ∧
  ∀ (Cyl : CylinderCover g.S) (μ : ℝ) (h : Walls d),
    (∀ B, LocalStandard g Ω h μ B ↔ GlobalStandard g Ω Cyl h μ B) ∧
    ∀ B B', GlobalStandard g Ω Cyl h μ B → GlobalStandard g Ω Cyl h μ B' → SameCharts g B B'

/-- An analytic open embedding preserving the curve and its normal marking. -/
structure Shrinking (r g : BoundaryGerm d) where
  j : r.S.M → g.S.M
  embedding : Topology.IsOpenEmbedding j
  analytic : ContMDiff 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω j
  fixes : ∀ x, j (r.S.ι x) = g.S.ι x
  marked : ∀ x z hz v, r.mark x z hz (r.S.ι.isImmersion.normalClass x (by simp) v) =
    g.mark x z hz (g.S.ι.isImmersion.normalClass x (by simp)
      (fixes x ▸ mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) j (r.S.ι x) v :
        TangentSpace 𝓘(ℂ, Plane) (g.S.ι x)))

/-- Restriction identifies the completions, standard presentations and harmonic pairs. -/
def ShrinkInvariant (r g : BoundaryGerm d) (j : Shrinking r g) : Prop :=
  ∃ R : ∀ W, Formal g.S W ≃ₐ[ℂ] Formal r.S W,
    (∀ U V (i : U ≤ V) F, R U (restrict i F) = restrict i (R V F)) ∧
    (∀ W (F : Formal g.S W) (x : W) m (a : Stalk g.S x) (f : g.S.M → ℂ),
      underlying g.S x a = (f : Germ (𝓝 (g.S.ι x)) ℂ) →
      cut g.S x m (F.val x) = Ideal.Quotient.mk _ a →
      ∃ b : Stalk r.S x, underlying r.S x b = ((f ∘ j.j) : Germ (𝓝 (r.S.ι x)) ℂ) ∧
        cut r.S x m ((R W F).val x) = Ideal.Quotient.mk _ b) ∧
    ∀ Ω Ω', Normalized g Ω → Normalized r Ω' →
      (∀ h μ, Presents g Ω h μ ↔ Presents r Ω' h μ) ∧
      ∀ p p', IsHarmonic g Ω p → IsHarmonic r Ω' p' →
        p.A = p'.A ∧ ∀ W F, p.φ W F = p'.φ W (R W F)

end EllipticNeighborhoods
