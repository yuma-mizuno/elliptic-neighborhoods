module

public import EllipticNeighborhoods.Geometry.Atlas

/-!
Harmonic coordinates identify formal sections with the kernel of a differential operator.
The chart conditions fix the normal marking and the logarithmic volume form.
-/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter PowerSeries TopologicalSpace
open scoped Topology ContDiff ComplexConjugate Manifold

variable {d : Data}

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

/-- Pullback of a series by a lattice shift with the induced action on the normal fiber. -/
def deckPull (d : Data) (l : ℤ × ℤ) (F : Series) : Series :=
  PowerSeries.mk fun m z ↦ d.factor l z ^ m * coeff m F (d.shift l z)

theorem Data.proj_shift (d : Data) (l : ℤ × ℤ) (z : ℂ) :
    d.proj (d.shift l z) = d.proj z := by
  apply Quotient.sound
  have hm : (l.2 : ℂ) * d.τ + l.1 ∈ d.lattice := by
    exact UpperHalfPlane.intCast_mul_add_intCast_mem_lattice_periodPair ⟨d.τ, d.hτ⟩ l.2 l.1
  refine ⟨⟨_, hm⟩, ?_⟩
  change (l.2 : ℂ) * d.τ + l.1 + z = z + l.1 + (l.2 : ℂ) * d.τ
  ac_rfl

theorem deckPull_readGlobal (A : Global d) (l : ℤ × ℤ) :
    deckPull d l (readGlobal A) = readGlobal A := by
  ext m z
  simp only [deckPull, readGlobal, coeff_mk]
  obtain ⟨V, hz, i, hf⟩ := (A m).property ⟨d.proj z, trivial⟩
  have atLift (w : ℂ) (x : d.E) (h : d.proj w = x) :
      (A m).val ⟨d.proj w, trivial⟩ w rfl = (A m).val ⟨x, trivial⟩ w h := by
    subst x
    rfl
  rw [atLift _ _ (d.proj_shift l z)]
  exact hf.1 ⟨d.proj z, hz⟩ z l rfl (d.proj_shift l z)

theorem change_analytic {S : Surface d} (i j : Patch S) (l : ℤ × ℤ)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    AnalyticAt ℂ (change i j) (z, 0) := by
  have hj' := j.src _ hj
  rw [d.proj_shift] at hj'
  have ha := (𝓘(ℂ, Plane)).analyticAt_extendCoordChange i.chart j.chart (i.src z hi) hj'
  rw [i.axis z hi] at ha
  exact ha

theorem change_axis {S : Surface d} (i j : Patch S) (l : ℤ × ℤ)
    (z : ℂ) (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) :
    change i j (z, 0) = (d.shift l z, 0) := by
  have hj' := j.axis _ hj
  rw [d.proj_shift] at hj'
  change j.e (i.e.symm (z, 0)) = _
  rw [← i.axis z hi, i.e.left_inv (i.src z hi)]
  exact hj'

theorem smooth_readGlobal (A : Global d) (m : ℕ) :
    ContDiff ℝ ∞ (coeff m (readGlobal A)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨W, hz, i, hf⟩ := (A m).property ⟨d.proj z, trivial⟩
  have hc : Continuous d.proj := continuous_quotient_mk'
  let V : Opens ℂ := ⟨d.proj ⁻¹' (W : Set d.E), W.isOpen.preimage hc⟩
  obtain ⟨a, ha⟩ := hf.2 V (fun _ hw ↦ hw)
  let b := TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V a
  have hb : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.val := TauCeti.mem_smoothSections_iff.mp b.property
  have he : b.val = fun w : V ↦ coeff m (readGlobal A) w := by
    funext w
    simp only [readGlobal, coeff_mk]
    exact ha w
  rw [he] at hb
  exact contMDiffAt_iff_contDiffAt.mp
    (contMDiffAt_subtype_iff.mp (hb ⟨z, hz⟩))

theorem readGlobal_injective : Function.Injective (readGlobal (d := d)) := by
  intro A B he
  funext m
  apply Subtype.ext
  funext x z hz
  obtain ⟨x, hx⟩ := x
  change d.proj z = x at hz
  subst x
  have h := congrFun (congrArg (coeff m) he) z
  simp only [readGlobal, coeff_mk] at h
  exact h

/-- Exactly the smooth series satisfying the inverse-power transformation law
come from global sections of the product of the coefficient sheaves. -/
theorem existsUnique_readGlobal_iff (d : Data) (F : Series) :
    (∃! A : Global d, readGlobal A = F) ↔
      (∀ m, ContDiff ℝ ∞ (coeff m F)) ∧ ∀ l, deckPull d l F = F := by
  constructor
  · rintro ⟨A, rfl, _⟩
    exact ⟨smooth_readGlobal A, deckPull_readGlobal A⟩
  rintro ⟨hs, hd⟩
  have sectionLaw (m : ℕ) :
      (smoothLaw d m).sheafify.pred (U := ⊤) (fun _ z _ ↦ coeff m F z) := by
    apply TopCat.PrelocalPredicate.sheafifyOf
    constructor
    · intro x z l hz hw
      have h := congrFun (congrArg (coeff m) (hd l)) z
      simpa only [deckPull, coeff_mk] using h
    · intro V _
      let e := TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V
      have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (coeff m F) :=
        contMDiff_iff_contDiff.mpr (hs m)
      let b : ↥(TauCeti.smoothSections 𝓘(ℝ, ℂ) ℂ ℂ V) :=
        ⟨fun z ↦ coeff m F z, TauCeti.mem_smoothSections_iff.mpr (hc.comp contMDiff_subtypeVal)⟩
      refine ⟨e.symm b, fun z ↦ ?_⟩
      change (e (e.symm b)).val z = b.val z
      rw [e.apply_symm_apply]
  let A : Global d := fun m ↦ ⟨fun _ z _ ↦ coeff m F z, sectionLaw m⟩
  have ha : readGlobal A = F := by
    ext m z
    simp only [readGlobal, coeff_mk]
    rfl
  exact ⟨A, ha, fun _ h ↦ readGlobal_injective (h.trans ha.symm)⟩

/-- For the specified volume form there is exactly one harmonic pair. -/
def HarmonicCoordinates (g : BoundaryGerm d) (Ω : Volume g.S) : Prop :=
  ∃! p : Candidate g, IsHarmonic g Ω p

end EllipticNeighborhoods
