module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Data.DFinsupp.Module
public import TauCeti.Analysis.Complex.Laurent.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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
public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections

/-!
# Harmonic coordinates and projections on formal neighborhoods of elliptic curves

For an embedded elliptic curve with marked normal bundle, harmonic coordinates identify
the completed structure sheaf with a differential kernel. Completing the wall data gives
the potential. The derivative of this completion relates two projections of meromorphic germs.
-/

@[expose] public section
noncomputable section

namespace Challenge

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
/-- The Euler operator `L = X ∂/∂X`, which multiplies each coefficient by its degree. -/
def euler {R : Type*} [CommSemiring R] (f : R⟦X⟧) : R⟦X⟧ := X * d⁄dX f
/-- The scaled antiholomorphic derivative `−(τ − τ̄) ∂/∂z̄` on the additive cover. -/
def normalD (τ : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(τ - conj τ) * TauCeti.conjWirtingerDeriv f z 1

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

open Series
/-- The operator `F ↦ D F + (L A) ∇F` whose kernel models formal holomorphic sections. -/
def kernelOp (d : Data) (A F : Series) : Series :=
  D d F + euler A * nabla d F

/-- The full preimage of W under the quotient map ℂ → E. -/
def lifts (d : Data) (W : Opens d.E) : Opens ℂ :=
  ⟨d.proj ⁻¹' (W : Set d.E), W.isOpen.preimage (show Continuous d.proj from continuous_quotient_mk')⟩
/-- Series of functions on the full preimage of `W`, without a transformation law. -/
abbrev Local (d : Data) (W : Opens d.E) := PowerSeries (lifts d W → ℂ)
/-- The lifted coefficients of a smooth section in the holomorphic frame. -/
def readSection {W : Opens d.E} (a : SmoothSeries d W) : Local d W :=
  PowerSeries.mk fun m z ↦ (a m).val ⟨d.proj z, z.property⟩ z rfl

/-- The lifted coefficient functions, extended by zero off the open set for differentiation. -/
def readLocal {W : Opens d.E} (F : Local d W) : Series := by
  classical
  exact PowerSeries.mk fun m z ↦ if h : z ∈ lifts d W then coeff m F ⟨z, h⟩ else 0
/-- The series comes from a smooth section over `W` and is annihilated there by `kernelOp`. -/
def InKernel (A : Global d) {W : Opens d.E} (F : Local d W) : Prop :=
  (∃ a : SmoothSeries d W, readSection a = F) ∧
  sameOn (lifts d W) (kernelOp d (readGlobal A) (readLocal F)) 0
/-- A potential and a family of algebra maps to be tested against the harmonic conditions. -/
structure Candidate (g : BoundaryGerm d) where
  A : Global d
  φ : ∀ W : Opens d.E, Formal g.S W →ₐ[ℂ] Local d W

/-- The candidate maps `φ` commute with restriction to smaller open sets. -/
def Compatible (g : BoundaryGerm d) (p : Candidate g) : Prop :=
  ∀ (U V : Opens d.E) (h : U ≤ V) (F : Formal g.S V),
    sameOn (lifts d U) (readLocal (p.φ U (restrict h F))) (readLocal (p.φ V F))

/-- A filtered isomorphism onto the kernel inducing the identity on the boundary. -/
structure IsLocalIso (g : BoundaryGerm d) (p : Candidate g) (W : Opens d.E) : Prop where
  inj : Function.Injective (p.φ W)
  image : Set.range (p.φ W) = {F | InKernel p.A F}
  filtered : ∀ m (F : Formal g.S W),
    (∀ x : W, cut g.S x m (F.val x) = 0) ↔ ∀ k < m, coeff k (p.φ W F) = 0
  boundary : ∀ (F : Formal g.S W) (z : lifts d W) (a : Stalk g.S (d.proj z)),
    cut g.S (d.proj z) 1 (F.val ⟨d.proj z, z.property⟩) = Ideal.Quotient.mk _ a →
      coeff 0 (p.φ W F) z = TauCeti.holomorphicStructureSheaf.eval 𝓘(ℂ, Plane) g.S.M (g.S.ι (d.proj z)) a

/-- On the given patch, `F` is the completion of the germ represented by `f` in local coordinates. -/
def Represents {S : Surface d} (i : Patch S) {W : Opens d.E}
    (h : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)) (f : Plane → ℂ) (F : Formal S W) : Prop :=
  ∀ z (hz : z ∈ i.U), ∃ a : Stalk S (d.proj z),
    underlying S (d.proj z) a = ((f ∘ i.e : S.M → ℂ) : Germ (𝓝 (S.ι (d.proj z))) ℂ) ∧
    F.val ⟨d.proj z, h hz⟩ = AdicCompletion.of _ _ a

/-- The identity `u dlog(vR) ∧ dZ = ω ∧ dζ + dA ∧ λ` in the coframe `(ω, dζ, λ)`.
Multiplying by `R` clears the denominator and gives components `R(1, LA, ∇A)` on the right. -/
def PreservesForm (d : Data) (A Z R u : Series) (U : Set ℂ) : Prop :=
  let l := R + euler R
  let z := nabla d R - C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w) * R
  let b := -D d R
  let LZ := euler Z
  let Zz := nabla d Z
  let Zb := -D d Z
  sameOn U (u * (l * Zz - z * LZ)) R ∧
  sameOn U (u * (l * Zb - b * LZ)) (R * euler A) ∧
  sameOn U (u * (z * Zb - b * Zz)) (R * nabla d A)

/-- The images of the coordinates and the volume coefficient satisfy `PreservesForm`.
The linear coefficient of the image of `t` must equal the conormal factor `cᵢ`. -/
def OnChart (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g) (i : g.Chart) : Prop :=
  ∃ (W : Opens d.E) (h : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
    (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
    ∃ Z T u : Formal g.S W, Represents i h Prod.fst Z ∧ Represents i h Prod.snd T ∧
      Represents i h (rep (Ω i).val) u ∧
      let F := readLocal (p.φ W T)
      let R : Series := PowerSeries.mk fun m ↦ coeff (m+1) F
      (∀ z (hz : z ∈ i.U), coeff 1 F z = TauCeti.holomorphicGerms.eval z hz (g.c i)) ∧
      PreservesForm d (readGlobal p.A) (readLocal (p.φ W Z)) R (readLocal (p.φ W u)) i.U

/-- A potential `A` of positive order with `∇A = 0` and a marked kernel isomorphism preserving `Ω`. -/
structure IsHarmonic (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g) : Prop where
  positive : coeff 0 (readGlobal p.A) = 0
  harmonic : nabla d (readGlobal p.A) = 0
  compatible : Compatible g p
  iso : ∀ W, IsLocalIso g p W
  form : ∀ i, OnChart g Ω p i

/-! ## Standard coordinates and ordered products of wall transformations -/

/-- A pair of formal series representing the coordinate change (z, t) ↦ (Z, tR). -/
structure ChartMap where
  Z : Series
  R : Series
/-- Pullback by the formal substitution `(z, t) ↦ (Z, tR)`. -/
def ChartMap.act (p : ChartMap) : Series → Series := Series.pull p.Z (X * p.R)

/-- Pull back a local holomorphic section G along the analytic transition F. -/
def alongTransition (F : Plane → Plane) (G : Series) : Series :=
  pull (jet (fun w ↦ (F w).1)) (jet (fun w ↦ (F w).2)) G

/-- Wall coefficients indexed in degree m by residues modulo nm. Degree zero has no indices. -/
abbrev Walls (d : Data) := (m : ℕ) → Fin (d.n * m) → ℂ
/-- The coefficient at `p` modulo `nm` in degree `m`, taken to be zero in degree zero. -/
def Walls.entry (h : Walls d) (m : ℕ) (p : ℤ) : ℂ :=
  if e : (p % (↑(d.n * m) : ℤ)).toNat < d.n * m then
    h m ⟨_, e⟩
  else 0
/-- The complex derivative in the base variable, taken coefficientwise. -/
def dz (F : Series) : Series := PowerSeries.mk fun m ↦ deriv (coeff m F)

/-- The Poisson bracket in log coordinates, with x ∂ₓ = (2πi)⁻¹ ∂ζ for x = exp(2πiζ). -/
def bracket (H F : Series) : Series :=
  C (fun _ ↦ kappa⁻¹) * (euler H * dz F - dz H * euler F)
/-- The Hamiltonian collecting the modes of positive degree `m` with slope `p/m = s`. -/
def wall (h : Walls d) (s : ℚ) : Series :=
  PowerSeries.mk fun m z ↦
    let p : ℤ := ⌊s * m⌋
    if 0 < m ∧ (p : ℚ) = s * m then
      h.entry m p * Complex.exp (-kappa *
        (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z))
    else 0

/-- The exponential of the wall derivation, a finite sum in each degree. -/
def wallFlow (h : Walls d) (s : ℚ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ ∑ k ∈ Finset.range (m+1),
    coeff m ((bracket (wall h s))^[k] F) z / k.factorial
/-- The increasing list of slopes in `(μ, μ + n]` with denominator at most `M`. -/
def IsSlopeList (d : Data) (μ : ℝ) (M : ℕ) (ss : List ℚ) : Prop :=
  ss.Pairwise (· < ·) ∧ ∀ s : ℚ, s ∈ ss ↔
    μ < (s : ℝ) ∧ (s : ℝ) ≤ μ + d.n ∧
      ∃ m : ℕ, 0 < m ∧ m ≤ M ∧ ∃ p : ℤ, s * m = (p : ℚ)

/-- The linear deck pullback followed by the wall flows, with the least slope outermost. -/
def standardStep (h : Walls d) (ss : List ℚ) (F : Series) : Series :=
  ss.foldr (wallFlow h) (PowerSeries.mk fun m z ↦
    d.factor (0, 1) z ^ m * coeff m F (z + d.τ))

/-- The charts preserve Ω and the marking. The latter requires R₀ cᵢ = 1 along E. -/
def Adapted (g : BoundaryGerm d) (Ω : Volume g.S) (B : g.Chart → ChartMap) : Prop :=
  ∀ i, let p := B i
       let U := i.U
       hol U p.Z ∧ hol U p.R ∧
         (∀ z (hz : z ∈ i.U), coeff 0 p.Z z = z ∧
           coeff 0 p.R z * TauCeti.holomorphicGerms.eval z hz (g.c i) = 1) ∧
         sameOn U ((p.R + euler p.R) * dz p.Z - dz p.R * euler p.Z)
           (p.R * jet (rep (Ω i).val))
/-- The coefficients agree at the given point through degree `M`, inclusive. -/
def agreesThrough (M : ℕ) (z : ℂ) (F G : Series) : Prop :=
  ∀ m ≤ M, coeff m F z = coeff m G z

/-- At every order the same charts must realize translation by τ as the ordered wall product
with the linear deck pullback. Interchanging charts accounts for the reverse translations. -/
def LocalStandard (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ)
    (B : g.Chart → ChartMap) : Prop :=
  Adapted g Ω B ∧
    ∀ M : ℕ, ∃ ss : List ℚ, IsSlopeList d μ M ss ∧
      ∀ (i j : g.Chart) (a : ℤ) (b : ℕ) (z : ℂ),
        z ∈ i.U → d.shift (a, b) z ∈ j.U →
        let F := change i j
        let step := (standardStep h ss)^[b]
        agreesThrough M z (alongTransition F (B j).Z)
          ((B i).act (step (base + C (fun _ ↦ (a : ℂ))))) ∧
        agreesThrough M z (alongTransition F (X * (B j).R))
          ((B i).act (step X))
/-- Standard charts with wall data `h` exist at the cut `μ`. -/
def Presents (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ) : Prop :=
  ∃ B, LocalStandard g Ω h μ B

/-- The same wall data `h` give the unique wall coefficients at every cut. -/
def NormalWalls (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) : Prop :=
  ∀ μ : ℝ, Presents g Ω h μ ∧ ∀ h', Presents g Ω h' μ → h' = h

/-! ## Completion and theta coefficients -/

/-- The basis section of `Nᵐ` with `j`-th Fourier coefficient `exp(2πiτ j²/(2nm))`. -/
def sigma (d : Data) (m : ℕ) (j : Fin (d.n*m)) : TauCeti.thetaSections (d.n*m) d.τ 0 0 :=
  Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * m)) •
    TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt j.isLt) d.hτ 0 0 j

/-- The coefficient of `σₖ` in the product of two normalized theta basis sections. -/
def productCoeff (d : Data) (a b : ℕ) (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (k : Fin (d.n*(a+b))) : ℂ :=
  let f := sigma d a i
  let g := sigma d b j
  let fg : TauCeti.thetaSections (d.n*(a+b)) d.τ 0 0 :=
    ⟨fun z ↦ f.val z * g.val z, by
      simpa only [Nat.mul_add, add_zero] using TauCeti.mul_mem_thetaSections f.property g.property⟩
  let B := TauCeti.thetaSectionsBasis (Nat.zero_lt_of_lt k.isLt) d.hτ 0 0
  B.repr fg k / Complex.exp (kappa * d.τ * (k.val : ℂ)^2 / (2 * d.n * ((a : ℂ) + b)))

/-- The quadratic term of the completion equation uses the conjugate product matrix at `conj u`. -/
def anomaly (d : Data) (u : ℂ) (ξ : Walls d) (m : ℕ) (k : Fin (d.n*m)) : ℂ :=
  if hu : u.im < 0 then
    let e : Data := ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩
    let Y := (d.τ - u) / (2 * Complex.I)
    let rootY := Complex.exp (Complex.log Y / 2)
    (Real.sqrt (2 * d.n) : ℂ) / (32 * Real.pi * Complex.I * Y * rootY) *
      ∑ a : Fin m,
        let b := m-a.val
        let r : Fin (d.n*(a.val+b)) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) *
          ∑ i : Fin (d.n*a.val), ∑ j : Fin (d.n*b),
            conj (productCoeff e a.val b i j r) * ξ a.val i * ξ b j
  else 0

/-- The equation `H′(u) = anomaly d u (H u)` for `Im u < 0`, with limit `h` as `Im u → −∞`.
The solution is extended by zero to the closed upper half-plane. -/
structure IsCompletion (h : Walls d) (H : ℂ → Walls d) : Prop where
  outside : ∀ u, 0 ≤ u.im → H u = 0
  equation : ∀ m k u, u.im < 0 →
    HasDerivAt (fun w ↦ H w m k) (anomaly d u (H u) m k) u
  initial : ∀ m k, Tendsto (fun u ↦ H u m k)
    (comap (fun u : ℂ ↦ u.im) atBot) (𝓝 (h m k))

/-- Conversion to the unitary fiber coordinate `w` via `w^m = frame d m z * v^m`. -/
def frame (d : Data) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (kappa / 2 * d.n * m * d.τ * (d.s z : ℂ)^2)
/-- The dual theta function in the unitary frame, normalized for the torus mean. -/
def eta (d : Data) (m : ℕ) (j : Fin (d.n*m)) (z : ℂ) : ℂ :=
  (Real.sqrt (2 * d.n * m * d.τ.im) : ℂ) *
    conj (frame d m z * (sigma d m j).val z)

/-- The potential of `ξ` as a sum of dual theta functions converted to the holomorphic frame. -/
def thetaPotential (ξ : Walls d) : Series :=
  PowerSeries.mk fun m z ↦ -kappa⁻¹ * frame d m z *
    ∑ j : Fin (d.n*m), ξ m j * eta d m j z
/-- The unique completion of `h` gives `A` via `thetaPotential` at the conjugate period. -/
def HasFormula (A : Series) (h : Walls d) : Prop :=
  ∃ H : ℂ → Walls d, IsCompletion h H ∧
    (∀ H', IsCompletion h H' → H' = H) ∧ A = thetaPotential (H (conj d.τ))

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

/-! ## Meromorphic germs and leading coefficients -/

/-- Germs along E of functions on punctured neighborhoods of E. -/
abbrev Off (S : Surface d) :=
  Germ (𝓝ˢ (Set.range S.ι) ⊓ 𝓟 (Set.range S.ι)ᶜ) ℂ
/-- The function `u` extends `t^m f` holomorphically across the axis in chart `i`. -/
def Clears {S : Surface d} (i : Patch S) (m : ℕ) (f : S.M → ℂ) (u : Plane → ℂ) : Prop :=
  AnalyticOnNhd ℂ u (axis i.U) ∧ ∀ z ∈ i.U, ∀ᶠ p in 𝓝 (z, (0 : ℂ)),
    p.2 ≠ 0 → p.2 ^ m * f (i.e.symm p) = u p

/-- Meromorphic germs `f` for which `t^m f` extends holomorphically in every boundary chart. -/
def poles (S : Surface d) (m : ℕ) : Submodule ℂ (Off S) where
  carrier := {a | ∃ f : S.M → ℂ, (f : Off S) = a ∧ ∀ i : Patch S, ∃ u, Clears i m f u}
  zero_mem' := by
    refine ⟨0, rfl, fun i ↦ ⟨0, analyticOnNhd_const, fun z _ ↦ ?_⟩⟩
    exact Eventually.of_forall fun p _ ↦ mul_zero _
  add_mem' := by
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, rfl, fun i ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf i
    obtain ⟨v, hv, ev⟩ := hg i
    refine ⟨u + v, hu.add hv, fun z hz ↦ ?_⟩
    filter_upwards [eu z hz, ev z hz] with p h₁ h₂ t
    simp only [Pi.add_apply, mul_add, h₁ t, h₂ t]
  smul_mem' := by
    rintro c _ ⟨f, rfl, hf⟩
    refine ⟨c • f, rfl, fun i ↦ ?_⟩
    obtain ⟨u, hu, eu⟩ := hf i
    refine ⟨fun p ↦ c • u p, analyticOnNhd_const.smul hu, fun z hz ↦ ?_⟩
    filter_upwards [eu z hz] with p h t
    simp only [Pi.smul_apply, smul_eq_mul, ← h t, mul_left_comm]
/-- The complex vector space of meromorphic germs with pole order at most `m` along `E`. -/
abbrev Am (S : Surface d) (m : ℕ) := ↥(poles S m)
/-- The local numerator `u` represents the germ `a` after clearing a pole of order at most `m`. -/
def Numerator {S : Surface d} (i : Patch S) {m : ℕ} (a : Am S m) (u : Plane → ℂ) : Prop :=
  ∃ f : S.M → ℂ, (f : Off S) = a.val ∧ Clears i m f u

/-- Every theta section occurs as a leading coefficient `(t^k f)|_E / cᵢ^k` in degree `k`. -/
def LeadingOnto (g : BoundaryGerm d) (k : ℕ) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0, ∃ a : Am g.S k, ∀ i : g.Chart,
    ∃ u, Numerator i a u ∧ ∀ z (hz : z ∈ i.U),
      u (z, 0) = (TauCeti.holomorphicGerms.eval z hz (g.c i)) ^ k * σ.val z

/-- The graded direct sum in theta coordinates, with constants in degree zero. -/
abbrev Sections (d : Data) := ℂ × (Π₀ m : ℕ, Fin (d.n*m) → ℂ)
/-- The graded sections whose components in degrees above `m` vanish. -/
def Height (d : Data) (m : ℕ) : Set (Sections d) := {s | ∀ k > m, s.2 k = 0}

/-- The pairing of wall coefficients with positive degrees. Finite support makes the sum finite. -/
def pair (ξ : Walls d) (s : Sections d) : ℂ := by
  classical
  exact s.2.sum fun m a ↦ ∑ j, ξ m j * a j

/-! ## Standard and harmonic projections of meromorphic germs -/
/-- Pullback of each coefficient from the cylinder by `z ↦ exp(2πiz)`. -/
def onLog (F : Series) : Series :=
  PowerSeries.mk fun k z ↦ coeff k F (Complex.exp (kappa * z))

/-- The standard expansion `F` of `v^m f` on `ℂˣ` at cut `μ`. For `t^m f = u` and `v = tR`,
the relation is `B^*F = R^m u`. The coefficients vanish at `x = 0` by convention. -/
def StandardExpansion (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d) (μ : ℝ)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  hol {0}ᶜ F ∧ (∀ k, coeff k F 0 = 0) ∧
  ∃ B, LocalStandard g Ω h μ B ∧ ∀ i, ∃ u, Numerator i a u ∧
    sameOn i.U ((B i).act (onLog F)) ((B i).R ^ m * jet u)

/-- The constant term at cut `0` and normalized coefficients of `x^j v^(−k)` at cut `j/k`. -/
def StandardProjection (g : BoundaryGerm d) (Ω : Volume g.S) (h : Walls d)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ ∀ μ : ℝ, (∃! F, StandardExpansion g Ω h μ a F) ∧
    ∀ F, StandardExpansion g Ω h μ a F →
      (μ = 0 → s.1 = TauCeti.circleLaurentCoeff (coeff m F) 0 1 0) ∧
      ∀ k, 0 < k → k ≤ m → ∀ j : Fin (d.n*k), μ = (j.val : ℝ) / k →
        s.2 k j = Complex.exp (-kappa * d.τ * (j.val : ℂ)^2 / (2 * d.n * k)) *
          TauCeti.circleLaurentCoeff (coeff (m-k) F) 0 1 j.val

/-- The expansion `F = v^m Φ^*f` satisfies `R^m F = Φ^*(t^m f)` when `Φ^*t = vR`. -/
def HarmonicExpansion (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (F : Series) : Prop :=
  (∀ k, ContDiff ℝ ⊤ (coeff k F)) ∧ ∀ i : g.Chart,
    ∃ (W : Opens d.E) (hw : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)),
      (W : Set d.E) = d.proj '' (i.U : Set ℂ) ∧
      ∃ (u : Plane → ℂ) (T U : Formal g.S W),
        Numerator i a u ∧ Represents i hw Prod.snd T ∧ Represents i hw u U ∧
        let R : Series := PowerSeries.mk fun k ↦ coeff (k+1) (readLocal (p.φ W T))
        sameOn i.U (R ^ m * F) (readLocal (p.φ W U))
/-- The average over the period parallelogram parametrized by `z = r + sτ`. -/
def torusMean (d : Data) (f : ℂ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (r + s * d.τ)

/-- The residual is orthogonal to all sections of `Nᵏ` for the unitary inner product. -/
def Orthogonal (d : Data) (k : ℕ) (f : ℂ → ℂ) (s : Sections d) : Prop :=
  ∀ σ : TauCeti.thetaSections (d.n*k) d.τ 0 0,
    (torusMean d fun z ↦
      frame d k z * (f z - ∑ j, s.2 k j * (sigma d k j).val z) *
        conj (frame d k z * σ.val z)) = 0

/-- The mean in degree zero and orthogonal projections of polar coefficients in the unitary frame. -/
def HarmonicProjection (g : BoundaryGerm d) (p : Candidate g)
    {m : ℕ} (a : Am g.S m) (s : Sections d) : Prop :=
  s ∈ Height d m ∧ (∃! F, HarmonicExpansion g p a F) ∧ ∀ F, HarmonicExpansion g p a F →
    s.1 = torusMean d (coeff m F) ∧
    ∀ k, 0 < k → k ≤ m → Orthogonal d k (coeff (m-k) F) s ∧
      ∀ j : Fin (d.n*k), s.2 k j = torusMean d fun z ↦
        frame d k z * coeff (m-k) F z * eta d k j z

/-- A family of linear maps on germs of bounded pole order, one for each bound. -/
abbrev Projection (S : Surface d) := ∀ m, Am S m →ₗ[ℂ] Sections d
/-- The image of a germ is independent of the chosen bound on its pole order. -/
def Coherent {S : Surface d} (P : Projection S) : Prop :=
  ∀ m n (a : Am S m) (b : Am S n), a.val = b.val → P m a = P n b

/-! ## The derivative of completion and the change of basis -/

/-- The map `J` records the directional derivatives of completion at `h` for fixed `u`.
In positive degrees `Jᵀ (Bσ)₊ = σ₊`. The constant term uses the original wall data `h`. -/
def ChangeOfBasis (h : Walls d) (H : Walls d → ℂ → Walls d) (u : ℂ)
    (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  (∀ m, B '' Height d m = Height d m) ∧
  ∃ J : Walls d →ₗ[ℂ] Walls d,
    (∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ H (h + t • ξ) u m k) (J ξ m k) 0) ∧
    ∀ s, (B s).1 = s.1 + pair (fun m j ↦ (m : ℂ) * h m j) s / (kappa * (d.τ - u)) ∧
      ∀ ξ, pair (J ξ) (B s) = pair ξ s
/-- `P = B ∘ q` and `P` separates germs. Leading coefficient lifts imply surjectivity up to the bound. -/
def ProjectionResult (g : BoundaryGerm d) (Ω : Volume g.S) (p : Candidate g)
    (h : Walls d) (B : Sections d ≃ₗ[ℂ] Sections d) : Prop :=
  ∃ q P : Projection g.S, Coherent q ∧ Coherent P ∧
    (∀ m a, StandardProjection g Ω h a (q m a) ∧ HarmonicProjection g p a (P m a)) ∧
    (∀ m a, P m a = B (q m a)) ∧
    (∀ m n (a : Am g.S m) (b : Am g.S n), P m a = P n b → a.val = b.val) ∧
    ∀ m, (∀ k, 1 ≤ k → k ≤ m → LeadingOnto g k) →
      Function.Injective (P m) ∧ Set.range (P m) = Height d m

/-! ## Harmonic coordinates and the comparison of projections -/

/-- Chart coverage, unique normalized form and harmonic pair, and the formula for the potential. -/
def CoordinateExistenceUniqueness : Prop :=
  ∀ (d : Data) (g : BoundaryGerm d),
    (∀ z : ℂ, ∃ i : g.Chart, z ∈ i.U) ∧
    ∃ Ω : Volume g.S, Normalized g Ω ∧ (∀ Ω', Normalized g Ω' → Ω' = Ω) ∧
    ∃ p : Candidate g, IsHarmonic g Ω p ∧ (∀ r, IsHarmonic g Ω r → r = p) ∧
    ∃ h : Walls d, NormalWalls g Ω h ∧ HasFormula (readGlobal p.A) h
/-- Agreement of the germ, finite jet and cylinder descriptions and invariance under shrinking. -/
def NeighborhoodComparison : Prop :=
  (∀ (d : Data) (S : Surface d), GermComparison S ∧ CompletionLimit S) ∧
  (∀ (d : Data) (g : BoundaryGerm d) Ω, Normalized g Ω → CoverComparison g Ω) ∧
  ∀ (d : Data) (r g : BoundaryGerm d) (j : Shrinking r g), ShrinkInvariant r g j
/-- The geometric comparisons together with existence, uniqueness and the theta formula. -/
def HarmonicCoordinatesTheorem : Prop := NeighborhoodComparison ∧ CoordinateExistenceUniqueness

/-- The coordinate theorem, unique completion for every `h`, and comparison at all pole bounds. -/
def ProjectionComparisonTheorem : Prop :=
  HarmonicCoordinatesTheorem ∧ ∀ d : Data, ∃ H : Walls d → ℂ → Walls d,
    (∀ h, IsCompletion h (H h) ∧ ∀ F, IsCompletion h F → F = H h) ∧
    (∀ h (u : ℂ), u.im < 0 → ∃! B, ChangeOfBasis h H u B) ∧
    ∀ g : BoundaryGerm d, ∃ Ω p h B,
      Normalized g Ω ∧ IsHarmonic g Ω p ∧ NormalWalls g Ω h ∧
      readGlobal p.A = thetaPotential (H h (conj d.τ)) ∧
      ChangeOfBasis h H (conj d.τ) B ∧ ProjectionResult g Ω p h B

/-! ## Palomar statements -/

/-- Each marked germ admits a unique normalized logarithmic form and a unique harmonic pair.
The potential is the theta series of the completed wall data at the conjugate period.
The description is compatible with restriction to smaller neighborhoods. -/
theorem harmonicCoordinates_full : HarmonicCoordinatesTheorem := by
  sorry

/-- At every pole bound, `P = B ∘ q` for the harmonic and standard projections `P` and `q`.
In positive degrees `B` is the inverse transpose of the derivative of completion.
`P` is injective and is onto through degree `m` if leading coefficients lift through `m`. -/
theorem harmonicProjection_full : ProjectionComparisonTheorem := by
  sorry

end Challenge
