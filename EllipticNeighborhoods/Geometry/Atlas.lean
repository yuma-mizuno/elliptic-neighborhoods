module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import EllipticNeighborhoods.Analysis.NormalFrame
public import EllipticNeighborhoods.Formal.Euler
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.Analysis.Complex.Germ.Algebra
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.ContMDiff.Analytic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.Sheaf.Smooth.Basic
public import TauCeti.Analysis.Complex.ThetaLine.Basic

/-!
A marking identifies the normal bundle of an embedded elliptic curve with a theta bundle.
The completed structure sheaf and smooth series are the source and ambient target of harmonic coordinates.
-/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

/-! ## The elliptic curve, its marked normal bundle and logarithmic forms -/

/-- The period `τ` in the upper half-plane and the positive degree `n` of the normal bundle. -/
structure Data where
  n : ℕ
  hn : 0 < n
  τ : ℂ
  hτ : 0 < τ.im

/-- The constant `2πi` in the change of variables `x = exp(2πiz)`. -/
def kappa : ℂ := 2 * Real.pi * Complex.I

/-- Translation of a lift `z` by the period `a + bτ` for `l = (a, b)`. -/
def Data.shift (d : Data) (l : ℤ × ℤ) (z : ℂ) : ℂ :=
  z + l.1 + l.2 * d.τ

/-- The multiplier on `N` for translation by `a + bτ`, including negative `b`. -/
def Data.factor (d : Data) (l : ℤ × ℤ) (z : ℂ) : ℂ :=
  TauCeti.thetaFactor d.n d.τ 0 0 l.1 l.2 z

/-- The real coordinate `s` in the decomposition `z = r + sτ` with `r, s ∈ ℝ`. -/
def Data.s (d : Data) (z : ℂ) : ℝ := z.im / d.τ.im

/-- The period lattice `ℤ + ℤτ` of the boundary curve. -/
abbrev Data.lattice (d : Data) := (UpperHalfPlane.periodPair ⟨d.τ, d.hτ⟩).lattice

/-- The elliptic curve obtained by dividing `ℂ` by the period lattice. -/
abbrev Data.E (d : Data) := AddAction.orbitRel.Quotient d.lattice ℂ

/-- The quotient map sending a lift to its point on the elliptic curve. -/
def Data.proj (d : Data) : ℂ → d.E := Quotient.mk (AddAction.orbitRel d.lattice ℂ)

/-- The local model `ℂ²` with tangential and normal coordinates `(z, t)`. -/
abbrev Plane := ℂ × ℂ

/-- A Hausdorff complex surface with an analytic embedding `ι` of the elliptic curve. -/
structure Surface (d : Data) where
  M : Type
  [top : TopologicalSpace M]
  [haus : T2Space M]
  [atlas : ChartedSpace Plane M]
  [analytic : IsManifold 𝓘(ℂ, Plane) ω M]
  ι : TauCeti.SmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Plane) ω d.E M

attribute [instance] Surface.top Surface.haus Surface.atlas Surface.analytic

variable {d : Data}

/-- A chart in the maximal analytic atlas taking the lifted curve to z ↦ (z, 0). -/
structure Patch (S : Surface d) where
  U : Opens ℂ
  e : OpenPartialHomeomorph S.M Plane
  chart : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Plane) ω S.M
  src : ∀ z ∈ U, S.ι (d.proj z) ∈ e.source
  axis : ∀ z ∈ U, e (S.ι (d.proj z)) = (z, 0)

/-- The coordinate change from patch `i` to patch `j` on their overlap. -/
def change {S : Surface d} (i j : Patch S) : Plane → Plane :=
  𝓘(ℂ, Plane).extendCoordChange i.e j.e

/-- The tangent space at `ι(x)` modulo the tangent line to the embedded curve. -/
abbrev Surface.Normal (S : Surface d) (x : d.E) :=
  S.ι.isImmersion.NormalSpace x (by simp)

/-- The part `U × {0}` of the coordinate axis representing the boundary. -/
def axis (U : Opens ℂ) : Set Plane := {p | p.1 ∈ U ∧ p.2 = 0}

/-- The ring of holomorphic germs along `U × {0}`. -/
abbrev O (U : Opens ℂ) := ↥(TauCeti.holomorphicGerms (axis U))

/-- A representative holomorphic near the axis, used for Taylor coefficients and germ identities. -/
def rep {U : Opens ℂ} (f : O U) : Plane → ℂ :=
  (TauCeti.holomorphicGerms.exists_ofFun_eq f).choose

/-- The coefficient of `dz` in the residue of `f dlog t ∧ dz`, given by `f(z, 0)`. -/
def residue {U : Opens ℂ} (f : O U) (z : ℂ) (hz : z ∈ U) : ℂ :=
  TauCeti.holomorphicGerms.eval (z, 0) (show (z, 0) ∈ axis U from ⟨hz, rfl⟩) f

/-- The complex Jacobian determinant used to transform a local two-form. -/
def jac (F : Plane → Plane) (p : Plane) : ℂ :=
  let u := fderiv ℂ F p (1, 0)
  let v := fderiv ℂ F p (0, 1)
  u.1 * v.2 - u.2 * v.1

/-- Unit coefficients `ρᵢ` of local forms `ρᵢ dlog tᵢ ∧ dzᵢ`, before imposing compatibility. -/
abbrev Volume (S : Surface d) := (i : Patch S) → (O i.U)ˣ

/-- The local logarithmic forms agree as germs on overlaps after clearing denominators. -/
def Glues (S : Surface d) (ρ : Volume S) : Prop :=
  ∀ (i j : Patch S) (l : ℤ × ℤ) (z : ℂ), z ∈ i.U → d.shift l z ∈ j.U →
    ∀ᶠ p in 𝓝 (z, (0 : ℂ)), p.2 * rep (ρ j).val (change i j p) * jac (change i j) p =
      (change i j p).2 * rep (ρ i).val p

/-- A surface germ along `E` with normal bundle identified with the degree-`n` theta bundle `N`.
For a local equation `tᵢ` and fiber coordinate `v` on `N`, the marking gives `dtᵢ = cᵢ dv` on `E`.
The log canonical bundle is trivial, with no choice of normalized residue. -/
structure BoundaryGerm (d : Data) where
  S : Surface d
  mark : ∀ (x : d.E) (z : ℂ), d.proj z = x → S.Normal x ≃ₗ[ℂ] ℂ
  equivariant : ∀ x z l hz hw v,
    mark x (d.shift l z) hw v = d.factor l z * mark x z hz v
  c : ∀ i : Patch S, ↥(TauCeti.holomorphicGerms (i.U : Set ℂ))
  differential : ∀ (i : Patch S) z (hz : z ∈ i.U) (v : TangentSpace 𝓘(ℂ, Plane) (S.ι (d.proj z))),
    (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S.ι (d.proj z)) v).2 =
      TauCeti.holomorphicGerms.eval z hz (c i) *
        mark (d.proj z) z rfl (S.ι.isImmersion.normalClass (d.proj z) (by simp) v)
  trivial : ∃ ρ : Volume S, Glues S ρ

/-- A boundary chart of the surface underlying the marked germ. -/
abbrev BoundaryGerm.Chart (g : BoundaryGerm d) := Patch g.S

/-- The local logarithmic forms glue and their residue on the curve is `dz`. -/
def Normalized (g : BoundaryGerm d) (Ω : Volume g.S) : Prop :=
  Glues g.S Ω ∧ ∀ (i : g.Chart) z (hz : z ∈ i.U), residue (Ω i).val z hz = 1

/-! ## Smooth sections and completion along the boundary ideal -/

/-- A section of N⁻ᵐ assigns values to all lifts with the prescribed lattice transformation
law. On each open set of lifts these values must form a smooth function. -/
def smoothLaw (d : Data) (m : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of d.E) (fun x ↦ ∀ z : ℂ, d.proj z = x → ℂ) where
  pred {W} f :=
    (∀ (x : W) z l hz hw, d.factor l z ^ m * f x (d.shift l z) hw = f x z hz) ∧
    ∀ (V : Opens ℂ) (h : Set.MapsTo d.proj (V : Set ℂ) (W : Set d.E)),
      ∃ a : (TauCeti.smoothSheafModule 𝓘(ℝ, ℂ) ℂ ℂ ℂ).obj.obj (Opposite.op V),
        ∀ z : V, (TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V a).val z =
          f ⟨d.proj z, h z.property⟩ z rfl
  res i _ hf := ⟨fun x ↦ hf.1 ⟨x.val, i.le x.property⟩, fun V h ↦ hf.2 V (fun _ hz ↦ i.le (h hz))⟩

/-- The sheaf of smooth sections of `N⁻ᵐ`, with restriction and gluing defined locally on lifts. -/
def coeffSheaf (d : Data) (m : ℕ) : TopCat.Sheaf (Type) (TopCat.of d.E) :=
  TopCat.subsheafToTypes (smoothLaw d m).sheafify

/-- Formal series over `W` whose coefficient of degree `m` is a smooth section of `N⁻ᵐ`. -/
abbrev SmoothSeries (d : Data) (W : Opens d.E) :=
  (m : ℕ) → (coeffSheaf d m).obj.obj (Opposite.op W)

/-- Smooth formal series defined over the entire elliptic curve. -/
abbrev Global (d : Data) := SmoothSeries d ⊤

/-- The stalk of the holomorphic structure sheaf of the surface at ι(x). -/
abbrev Stalk (S : Surface d) (x : d.E) :=
  ↥((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Plane) S.M).presheaf.stalk (S.ι x))

/-- The ideal of holomorphic germs at `ι(x)` that vanish along the curve. -/
def boundaryIdeal (S : Surface d) (x : d.E) : Ideal (Stalk S x) :=
  RingHom.ker (TauCeti.holomorphicStructureSheaf.stalkPrecomp 𝓘(ℂ) d.E S.ι S.ι.contMDiff x)

/-- The completion of the stalk at `ι(x)` in the boundary ideal, encoding compatible jets. -/
abbrev Tower (S : Surface d) (x : d.E) := AdicCompletion (boundaryIdeal S x) (Stalk S x)

/-- Reduction of a completed germ modulo the `m`-th power of the boundary ideal. -/
def cut (S : Surface d) (x : d.E) (m : ℕ) := AdicCompletion.evalₐ (boundaryIdeal S x) m

/-- The function germ underlying a holomorphic germ at `ι(x)`. -/
def underlying (S : Surface d) (x : d.E) :=
  TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Plane) S.M (S.ι x) (𝓝 (S.ι x)) le_rfl

/-- One function `f` represents the family modulo the `m`-th power of the boundary ideal. -/
def liftAt (S : Surface d) (m : ℕ) :
    TopCat.PrelocalPredicate (X := TopCat.of d.E) (Tower S) where
  pred {W} F := ∃ f : S.M → ℂ, ∀ x : W, ∃ a : Stalk S x,
    underlying S x a = (f : Germ (𝓝 (S.ι x)) ℂ) ∧
    cut S x m (F x) = Ideal.Quotient.mk _ a
  res i _ h := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun x ↦ hf ⟨x.val, i.le x.property⟩⟩

/-- Each order m admits local holomorphic lifts on neighborhoods that may depend on m.
The fibers store compatible jets pointwise, without any convergence assumption. -/
def completeLaw (S : Surface d) :
    TopCat.LocalPredicate (X := TopCat.of d.E) (Tower S) where
  pred F := ∀ m, (liftAt S m).sheafify.pred F
  res i _ h m := (liftAt S m).sheafify.res i _ (h m)
  locality F h m := (liftAt S m).sheafify.locality F fun x ↦ by
    obtain ⟨V, hx, i, hi⟩ := h x
    exact ⟨V, hx, i, hi m⟩

/-- The completed structure sheaf on `E`, modeled by locally liftable compatible jets. -/
def completedSheaf (S : Surface d) : TopCat.Sheaf (Type) (TopCat.of d.E) :=
  TopCat.subsheafToTypes (completeLaw S)

/-- The complex algebra of completed sections with pointwise operations. -/
def sections (S : Surface d) (W : Opens d.E) : Subalgebra ℂ (∀ x : W, Tower S x) where
  carrier := { F | (completeLaw S).pred F }
  algebraMap_mem' c m := by
    apply TopCat.PrelocalPredicate.sheafifyOf
    refine ⟨fun _ ↦ c, fun x ↦ ⟨algebraMap ℂ _ c, ?_, ?_⟩⟩
    · exact TauCeti.holomorphicStructureSheaf.toFilterGerm_algebraMap_stalk le_rfl c
    · exact AdicCompletion.evalₐ_of _ _ _
  add_mem' {F G} hF hG m := by
    refine TopCat.PrelocalPredicate.sheafify_inductionOn₂' (liftAt S m) (liftAt S m)
      (liftAt S m) (fun u v ↦ u + v) ?_ (hF m) (hG m)
    rintro U V a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, fun x ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf ⟨x, x.property.1⟩
    obtain ⟨v, hv, ev⟩ := hg ⟨x, x.property.2⟩
    exact ⟨u + v, (map_add _ _ _).trans (congrArg₂ (· + ·) hu hv),
      (map_add _ _ _).trans ((congrArg₂ (· + ·) eu ev).trans (map_add _ _ _).symm)⟩
  mul_mem' {F G} hF hG m := by
    refine TopCat.PrelocalPredicate.sheafify_inductionOn₂' (liftAt S m) (liftAt S m)
      (liftAt S m) (fun u v ↦ u * v) ?_ (hF m) (hG m)
    rintro U V a b ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f * g, fun x ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf ⟨x, x.property.1⟩
    obtain ⟨v, hv, ev⟩ := hg ⟨x, x.property.2⟩
    exact ⟨u * v, (map_mul _ _ _).trans (congrArg₂ (· * ·) hu hv),
      (map_mul _ _ _).trans ((congrArg₂ (· * ·) eu ev).trans (map_mul _ _ _).symm)⟩

/-- The complex algebra of sections of the completed structure sheaf over `W`. -/
abbrev Formal (S : Surface d) (W : Opens d.E) := ↥(sections S W)

/-- Restriction of a formal section from `V` to the smaller open set `U`. -/
def restrict {S : Surface d} {U V : Opens d.E} (h : U ≤ V) (F : Formal S V) : Formal S U :=
  (completedSheaf S).obj.map (CategoryTheory.homOfLE h).op F

/-! ## Harmonic coordinates and differentiation in the holomorphic frame -/

/-- Formal power series with coefficients on `ℂ`. Local identities are tested on the given set. -/
abbrev Series := PowerSeries (ℂ → ℂ)

/-- The coefficient functions on `ℂ` of a global smooth series in the holomorphic frame. -/
def readGlobal (A : Global d) : Series :=
  PowerSeries.mk fun m z ↦ (A m).val ⟨d.proj z, trivial⟩ z rfl

namespace Series

/-- Equality of all coefficients at the point `z`. -/
def sameAt (z : ℂ) (F G : Series) : Prop := ∀ m, coeff m F z = coeff m G z

/-- Equality of all coefficients on `U`, with no conditions outside `U`. -/
def sameOn (U : Set ℂ) (F G : Series) : Prop := ∀ z ∈ U, sameAt z F G

/-- Each coefficient is complex differentiable on the set `U`. -/
def hol (U : Set ℂ) (F : Series) : Prop :=
  ∀ m, DifferentiableOn ℂ (coeff m F) U

/-- The formal Taylor series in the second variable about `t = 0`. -/
def jet (f : Plane → ℂ) : Series :=
  PowerSeries.mk fun m z ↦ iteratedDeriv m (fun v ↦ f (z, v)) 0 / m.factorial

/-- The coordinate `z` as a series constant in the normal variable. -/
def base : Series := C (R := ℂ → ℂ) id

/-- The Taylor expansion of F(Z, V) in the normal variable when V has zero constant term.
Only terms with j + k ≤ m contribute to the coefficient of degree m. -/
def pull (Z V F : Series) : Series :=
  let z₀ := coeff 0 Z
  PowerSeries.mk fun m z ↦
    ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (m+1-j),
      iteratedDeriv k (coeff j F) (z₀ z) / k.factorial *
        coeff m ((Z - C z₀)^k * V^j) z

/-- The operator `normalD` applied to each coefficient in the holomorphic frame. -/
def D (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m ↦ normalD d.τ (coeff m F)

/-- The `(1,0)` covariant derivative for the theta connection on each `N⁻ᵐ`. -/
def nabla (d : Data) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ TauCeti.wirtingerDeriv (coeff m F) z 1 -
    TauCeti.thetaConnectionForm d.n d.τ z * m * coeff m F z

end Series

end EllipticNeighborhoods
