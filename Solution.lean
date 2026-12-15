module

public import Statements
public import EllipticNeighborhoods.HarmonicCoordinatesTheorem
public import EllipticNeighborhoods.ProjectionComparisonTheorem
public import EllipticNeighborhoods.Walls.NormalWalls
public import EllipticNeighborhoods.Geometry.ShrinkInvariant
public import EllipticNeighborhoods.Geometry.Cylinder
public import EllipticNeighborhoods.Geometry.Uniqueness
public import EllipticNeighborhoods.Projection.Change
public import EllipticNeighborhoods.Projection
public import EllipticNeighborhoods.Theta.Dual
public import EllipticNeighborhoods.Geometry.VolumeUniqueness
public import EllipticNeighborhoods.Geometry.Limit

/-! Proofs for the independent statements in Challenge. -/

@[expose] public section
noncomputable section

namespace Challenge

open scoped Manifold ContDiff ComplexConjugate

def Data.model (d : Data) : EllipticNeighborhoods.Data := ⟨d.n, d.hn, d.τ, d.hτ⟩

variable {d : Data}

def Surface.model (S : Surface d) : EllipticNeighborhoods.Surface d.model where
  M := S.M
  ι := S.ι

theorem patch_cover (S : Surface d) (z : ℂ) : ∃ i : Patch S, z ∈ i.U := by
  obtain ⟨i, hi⟩ := EllipticNeighborhoods.patch_cover S.model z
  exact ⟨⟨i.U, i.e, i.chart, i.src, i.axis⟩, hi⟩

theorem completionLimit (S : Surface d) : CompletionLimit S :=
  EllipticNeighborhoods.completionLimit S.model

def completion (h : Walls d) : ℂ → Walls d :=
  EllipticNeighborhoods.completion (d := d.model) h

theorem isCompletion_iff {h : Walls d} {H : ℂ → Walls d} :
    IsCompletion h H ↔ EllipticNeighborhoods.IsCompletion (d := d.model) h H :=
  ⟨fun p ↦ ⟨p.outside, p.equation, p.initial⟩, fun p ↦ ⟨p.outside, p.equation, p.initial⟩⟩

theorem completion_spec (h : Walls d) :
    IsCompletion h (completion h) ∧ ∀ F, IsCompletion h F → F = completion h := by
  have H := EllipticNeighborhoods.completion_spec (d := d.model) h
  exact ⟨isCompletion_iff.mpr H, fun F hF ↦ (isCompletion_iff.mp hF).unique H⟩

theorem existsUnique_solution (h : Walls d) : ∃! H, IsCompletion h H :=
  ⟨completion h, completion_spec h⟩

theorem hasFormula_iff (A : Series) (h : Walls d) :
    HasFormula A h ↔ A = thetaPotential (completion h (conj d.τ)) := by
  constructor
  · rintro ⟨H, sol, _, rfl⟩
    rw [(completion_spec h).2 H sol]
  · exact fun he ↦ ⟨completion h, (completion_spec h).1, (completion_spec h).2, he⟩

theorem existsUnique_changeOfBasis (h : Walls d) (u : ℂ) (hu : u.im < 0) :
    ∃! B, ChangeOfBasis h completion u B :=
  EllipticNeighborhoods.existsUnique_changeOfBasis (d := d.model) h u hu

theorem completion_and_basis (d : Data) :
    ∃ H : Walls d → ℂ → Walls d,
      (∀ h, IsCompletion h (H h) ∧ ∀ F, IsCompletion h F → F = H h) ∧
      ∀ h (u : ℂ), u.im < 0 → ∃! B, ChangeOfBasis h H u B :=
  ⟨completion, completion_spec, existsUnique_changeOfBasis⟩

theorem existsUnique_potential (h : Walls d) :
    ∃! A : Global d, HasFormula (readGlobal A) h := by
  simp only [hasFormula_iff]
  exact EllipticNeighborhoods.existsUnique_thetaPotential_global (d := d.model) (completion h (conj d.τ))

theorem potential_harmonic (h : Walls d) (A : Global d) (ha : HasFormula (readGlobal A) h) :
    PowerSeries.coeff 0 (readGlobal A) = 0 ∧ Series.nabla d (readGlobal A) = 0 := by
  rw [(hasFormula_iff _ _).mp ha]
  exact ⟨EllipticNeighborhoods.coeff_zero_thetaPotential (d := d.model) (completion h (conj d.τ)),
    EllipticNeighborhoods.nabla_thetaPotential (d := d.model) (completion h (conj d.τ))⟩

variable {S : Surface d}

def Patch.model (i : Patch S) : EllipticNeighborhoods.Patch S.model :=
  ⟨i.U, i.e, i.chart, i.src, i.axis⟩

def Patch.ofModel (i : EllipticNeighborhoods.Patch S.model) : Patch S :=
  ⟨i.U, i.e, i.chart, i.src, i.axis⟩

def volumeEquiv (S : Surface d) : Volume S ≃ EllipticNeighborhoods.Volume S.model where
  toFun ρ i := ρ (Patch.ofModel i)
  invFun ρ i := ρ i.model
  left_inv _ := rfl
  right_inv _ := rfl

theorem glues_iff {ρ : Volume S} :
    Glues S ρ ↔ EllipticNeighborhoods.Glues S.model (volumeEquiv S ρ) :=
  ⟨fun h i j ↦ h (Patch.ofModel i) (Patch.ofModel j), fun h i j ↦ h i.model j.model⟩

theorem neighborhood_iff {ρ : Volume S} :
    OnNeighborhood S ρ ↔ EllipticNeighborhoods.OnNeighborhood S.model (volumeEquiv S ρ) := by
  constructor
  · rintro ⟨V, hv, hc, he⟩
    refine ⟨fun i ↦ V (Patch.ofModel i), fun i ↦ hv (Patch.ofModel i), fun x ↦ ?_,
      fun i j ↦ he (Patch.ofModel i) (Patch.ofModel j)⟩
    obtain ⟨i, hi⟩ := hc x
    exact ⟨i.model, hi⟩
  · rintro ⟨V, hv, hc, he⟩
    refine ⟨fun i ↦ V i.model, fun i ↦ hv i.model, fun x ↦ ?_,
      fun i j ↦ he i.model j.model⟩
    obtain ⟨i, hi⟩ := hc x
    exact ⟨Patch.ofModel i, hi⟩

def BoundaryGerm.model (g : BoundaryGerm d) : EllipticNeighborhoods.BoundaryGerm d.model where
  S := g.S.model
  mark := g.mark
  equivariant := g.equivariant
  c i := g.c (Patch.ofModel i)
  differential i := g.differential (Patch.ofModel i)
  trivial := g.trivial.imp' (volumeEquiv g.S) (fun _ ↦ glues_iff.mp)

theorem normalized_iff {g : BoundaryGerm d} {Ω : Volume g.S} :
    Normalized g Ω ↔ EllipticNeighborhoods.Normalized g.model (volumeEquiv g.S Ω) :=
  ⟨fun h ↦ ⟨glues_iff.mp h.1, fun i ↦ h.2 (Patch.ofModel i)⟩,
   fun h ↦ ⟨glues_iff.mpr h.1, fun i ↦ h.2 i.model⟩⟩

theorem existsUnique_normalized (g : BoundaryGerm d) : ∃! Ω, Normalized g Ω := by
  obtain ⟨Ω, hΩ, hu⟩ := EllipticNeighborhoods.existsUnique_normalized g.model
  refine ⟨(volumeEquiv g.S).symm Ω, normalized_iff.mpr hΩ, fun ρ hρ ↦ ?_⟩
  exact (volumeEquiv g.S).injective (hu _ (normalized_iff.mp hρ))

private theorem recover_frames {d' : EllipticNeighborhoods.Data} {S' : EllipticNeighborhoods.Surface d'}
    {b : EllipticNeighborhoods.Marking S'}
    (h : ∃ g : EllipticNeighborhoods.BoundaryGerm d', ∃ e : g.S = S', e ▸ g.mark = b) :
    ∃ c : (i : EllipticNeighborhoods.Patch S') → ↥(TauCeti.holomorphicGerms (i.U : Set ℂ)),
      ∀ (i : EllipticNeighborhoods.Patch S') z (hz : z ∈ i.U)
          (v : TangentSpace 𝓘(ℂ, Plane) (S'.ι (d'.proj z))),
          (mfderiv 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) i.e (S'.ι (d'.proj z)) v).2 =
            TauCeti.holomorphicGerms.eval z hz (c i) *
              b (d'.proj z) z rfl (S'.ι.isImmersion.normalClass _ (by simp) v) := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨g.c, g.differential⟩

theorem germComparison (S : Surface d) : GermComparison S := by
  have cmp (ρ : Volume S) : Glues S ρ ↔ OnNeighborhood S ρ :=
    glues_iff.trans ((EllipticNeighborhoods.glues_iff_onNeighborhood _ _).trans neighborhood_iff.symm)
  refine ⟨patch_cover S, cmp, fun b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hb, ρ, hρ⟩
    have hm : EllipticNeighborhoods.HolMark S.model b :=
      ⟨hb.1, fun i ↦ hb.2 (Patch.ofModel i)⟩
    obtain ⟨c, hc⟩ := recover_frames (hm.exists_germ
      ⟨_, glues_iff.mp ((cmp _).mpr hρ)⟩)
    refine ⟨⟨S, b, hb.1, fun i ↦ c i.model, fun i ↦ hc i.model, ρ, (cmp _).mpr hρ⟩, rfl, ?_⟩
    rfl
  · rintro ⟨g, rfl, rfl⟩
    obtain ⟨ρ, hρ⟩ := g.trivial
    exact ⟨⟨g.equivariant, fun i ↦ g.model.holMark.2 i.model⟩, ρ, (cmp _).mp hρ⟩

variable {g : BoundaryGerm d} {Ω : Volume g.S}

def candidateEquiv (g : BoundaryGerm d) : Candidate g ≃ EllipticNeighborhoods.Candidate g.model where
  toFun p := ⟨p.A, p.φ⟩
  invFun p := ⟨p.A, p.φ⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem harmonic_iff {p : Candidate g} :
    IsHarmonic g Ω p ↔
      EllipticNeighborhoods.IsHarmonic g.model (volumeEquiv g.S Ω) (candidateEquiv g p) := by
  constructor
  · intro hp
    refine ⟨hp.positive, hp.harmonic, hp.compatible, fun W ↦ ?_, fun i ↦ hp.form (Patch.ofModel i)⟩
    exact ⟨(hp.iso W).inj, (hp.iso W).image, (hp.iso W).filtered, (hp.iso W).boundary⟩
  · intro hp
    refine ⟨hp.positive, hp.harmonic, hp.compatible, fun W ↦ ?_, fun i ↦ hp.form i.model⟩
    exact ⟨(hp.iso W).inj, (hp.iso W).image, (hp.iso W).filtered, (hp.iso W).boundary⟩

theorem harmonic_unique (hΩ : Normalized g Ω) {p q : Candidate g}
    (hp : IsHarmonic g Ω p) (hq : IsHarmonic g Ω q) : p = q :=
  (candidateEquiv g).injective (EllipticNeighborhoods.harmonic_unique (normalized_iff.mp hΩ)
    (harmonic_iff.mp hp) (harmonic_iff.mp hq))

def cylinderEquiv (S : Surface d) : CylinderCover S ≃ EllipticNeighborhoods.CylinderCover S.model where
  toFun c := ⟨c.V, c.Y, c.π, c.covering, c.lift, c.continuous, c.over, c.fiber, c.full,
    c.deck, c.over_id, c.shift⟩
  invFun c := ⟨c.V, c.Y, c.π, c.covering, c.lift, c.continuous, c.over, c.fiber, c.full,
    c.deck, c.over_id, c.shift⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cylinder_exists (S : Surface d) : Nonempty (CylinderCover S) :=
  (EllipticNeighborhoods.cylinder_exists S.model).map (cylinderEquiv S).symm

def chartsEquiv (g : BoundaryGerm d) :
    (g.Chart → ChartMap) ≃ (g.model.Chart → EllipticNeighborhoods.ChartMap) where
  toFun B i := ⟨(B (Patch.ofModel i)).Z, (B (Patch.ofModel i)).R⟩
  invFun B i := ⟨(B i.model).Z, (B i.model).R⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {B : g.Chart → ChartMap} {h : Walls d} {μ : ℝ}

theorem adapted_iff : Adapted g Ω B ↔
    EllipticNeighborhoods.Adapted g.model (volumeEquiv g.S Ω) (chartsEquiv g B) :=
  ⟨fun b i ↦ b (Patch.ofModel i), fun b i ↦ b i.model⟩

theorem localStandard_iff : LocalStandard g Ω h μ B ↔
    EllipticNeighborhoods.LocalStandard g.model (volumeEquiv g.S Ω) h μ (chartsEquiv g B) := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨adapted_iff.mp b, fun M ↦ ?_⟩
    obtain ⟨ss,hs,he⟩ := hb M
    exact ⟨ss,hs,fun i j ↦ he (Patch.ofModel i) (Patch.ofModel j)⟩
  · rintro ⟨b,hb⟩
    refine ⟨adapted_iff.mpr b, fun M ↦ ?_⟩
    obtain ⟨ss,hs,he⟩ := hb M
    exact ⟨ss,hs,fun i j ↦ he i.model j.model⟩

theorem presents_iff : Presents g Ω h μ ↔
    EllipticNeighborhoods.Presents g.model (volumeEquiv g.S Ω) h μ := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨_,localStandard_iff.mp hB⟩
  · rintro ⟨B,hB⟩
    exact ⟨(chartsEquiv g).symm B,localStandard_iff.mpr hB⟩

theorem normalWalls_iff : NormalWalls g Ω h ↔
    EllipticNeighborhoods.NormalWalls g.model (volumeEquiv g.S Ω) h := by
  unfold NormalWalls EllipticNeighborhoods.NormalWalls
  simp only [presents_iff]
  rfl

theorem existsUnique_presents (hΩ : Normalized g Ω) (μ : ℝ) :
    ∃! h, Presents g Ω h μ := by
  simp only [ExistsUnique, presents_iff]
  exact EllipticNeighborhoods.existsUnique_presents (normalized_iff.mp hΩ) μ

theorem globalStandard_iff {c : CylinderCover g.S} : GlobalStandard g Ω c h μ B ↔
    EllipticNeighborhoods.GlobalStandard g.model (volumeEquiv g.S Ω) (cylinderEquiv g.S c)
      h μ (chartsEquiv g B) := by
  constructor
  · rintro ⟨b,x,v,hx,hv,hr,he⟩
    refine ⟨adapted_iff.mp b,x,v,hx,hv,fun i ↦ hr (Patch.ofModel i),fun M ↦ ?_⟩
    obtain ⟨ss,hs,hstep⟩ := he M
    exact ⟨ss,hs,fun i j ↦ hstep (Patch.ofModel i) (Patch.ofModel j)⟩
  · rintro ⟨b,x,v,hx,hv,hr,he⟩
    refine ⟨adapted_iff.mpr b,x,v,hx,hv,fun i ↦ hr i.model,fun M ↦ ?_⟩
    obtain ⟨ss,hs,hstep⟩ := he M
    exact ⟨ss,hs,fun i j ↦ hstep i.model j.model⟩

theorem coverComparison (hΩ : Normalized g Ω) : CoverComparison g Ω := by
  refine ⟨cylinder_exists g.S,fun c μ h ↦ ?_⟩
  obtain ⟨eq,uniq⟩ := (EllipticNeighborhoods.coverComparison (normalized_iff.mp hΩ)).2
    (cylinderEquiv g.S c) μ h
  exact ⟨fun B ↦ localStandard_iff.trans ((eq (chartsEquiv g B)).trans globalStandard_iff.symm),
    fun _ _ b b' i ↦ uniq _ _ (globalStandard_iff.mp b) (globalStandard_iff.mp b') i.model⟩

theorem existsUnique_normalWalls (hΩ : Normalized g Ω) :
    ∃! h, NormalWalls g Ω h := by
  simp only [ExistsUnique, normalWalls_iff]
  exact EllipticNeighborhoods.existsUnique_normalWalls (normalized_iff.mp hΩ)

variable {r : BoundaryGerm d}

def Shrinking.model (j : Shrinking r g) : EllipticNeighborhoods.Shrinking r.model g.model :=
  ⟨j.j, j.embedding, j.analytic, j.fixes, j.marked⟩

theorem shrinkInvariant (j : Shrinking r g) : ShrinkInvariant r g j := by
  obtain ⟨R, res, cut, h⟩ := EllipticNeighborhoods.shrinkInvariant j.model
  refine ⟨R, res, cut, fun Ω Ω' hn hn' ↦ ?_⟩
  obtain ⟨pr, eq⟩ := h _ _ (normalized_iff.mp hn) (normalized_iff.mp hn')
  exact ⟨fun h μ ↦ presents_iff.trans ((pr h μ).trans presents_iff.symm),
    fun _ _ hp hp' ↦ eq _ _ (harmonic_iff.mp hp) (harmonic_iff.mp hp')⟩

theorem neighborhoodComparison : NeighborhoodComparison :=
  ⟨fun _ S ↦ ⟨germComparison S,completionLimit S⟩,fun _ _ _ ↦ coverComparison,
    fun _ _ _ ↦ shrinkInvariant⟩

set_option maxHeartbeats 1500000 in
/-- The harmonic coordinates theorem for the independent statement of the challenge. -/
theorem harmonicCoordinates_full : HarmonicCoordinatesTheorem := by
  refine ⟨neighborhoodComparison,fun d g ↦ ?_⟩
  obtain ⟨_,Ω,hn,_,p,hp,_,h,hw,hf⟩ := EllipticNeighborhoods.harmonicCoordinates_full.2 d.model g.model
  let Ω' := (volumeEquiv g.S).symm Ω
  let p' := (candidateEquiv g).symm p
  have hn' : Normalized g Ω' := by
    rw [normalized_iff,show volumeEquiv g.S Ω' = Ω from (volumeEquiv g.S).apply_symm_apply Ω]
    exact hn
  have hp' : IsHarmonic g Ω' p' := by
    rw [harmonic_iff,show volumeEquiv g.S Ω' = Ω from (volumeEquiv g.S).apply_symm_apply Ω,
      show candidateEquiv g p' = p from (candidateEquiv g).apply_symm_apply p]
    exact hp
  refine ⟨patch_cover g.S,Ω',hn',fun _ hΩ ↦ (existsUnique_normalized g).unique hΩ hn',
    p',hp',fun _ hq ↦ harmonic_unique hn' hq hp',h,?_,?_⟩
  · apply (normalWalls_iff (g := g) (Ω := Ω') (h := h)).mpr
    rw [show volumeEquiv g.S Ω' = Ω from (volumeEquiv g.S).apply_symm_apply Ω]
    exact hw
  exact (hasFormula_iff _ _).mpr ((EllipticNeighborhoods.hasFormula_iff _ _).mp hf)

private theorem poles_model (S : Surface d) (m : ℕ) :
    poles S m = EllipticNeighborhoods.poles S.model m := by
  ext a
  constructor
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, fun i ↦ he (Patch.ofModel i)⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf, fun i ↦ he i.model⟩

private def poleEquiv (S : Surface d) (m : ℕ) : Am S m ≃ₗ[ℂ] EllipticNeighborhoods.Am S.model m :=
  LinearEquiv.ofEq _ _ (poles_model S m)

private theorem numerator_iff {m : ℕ} (a : Am S m) (i : Patch S) (u : Plane → ℂ) :
    Numerator i a u ↔ EllipticNeighborhoods.Numerator i.model (poleEquiv S m a) u :=
  Iff.rfl

private theorem leadingOnto_iff (g : BoundaryGerm d) (m : ℕ) :
    LeadingOnto g m ↔ EllipticNeighborhoods.LeadingOnto g.model m := by
  constructor
  · intro h σ
    obtain ⟨a, ha⟩ := h σ
    refine ⟨poleEquiv g.S m a, fun i ↦ ?_⟩
    obtain ⟨u, hu, he⟩ := ha (Patch.ofModel i)
    exact ⟨u, (numerator_iff a (Patch.ofModel i) u).mp hu, he⟩
  · intro h σ
    obtain ⟨a, ha⟩ := h σ
    let b := (poleEquiv g.S m).symm a
    refine ⟨b, fun i ↦ ?_⟩
    obtain ⟨u, hu, he⟩ := ha i.model
    refine ⟨u, (numerator_iff b i u).mpr ?_, he⟩
    rw [show poleEquiv g.S m b = a from (poleEquiv g.S m).apply_symm_apply a]
    exact hu

private theorem standardExpansion_iff {m : ℕ} (a : Am g.S m) (F : Series) :
    StandardExpansion g Ω h μ a F ↔
      EllipticNeighborhoods.StandardExpansion g.model (volumeEquiv g.S Ω) h μ (poleEquiv g.S m a) F := by
  constructor
  · rintro ⟨hF, h0, B, hB, he⟩
    refine ⟨hF, h0, chartsEquiv g B, localStandard_iff.mp hB, fun i ↦ ?_⟩
    obtain ⟨u, hu, hFu⟩ := he (Patch.ofModel i)
    exact ⟨u, (numerator_iff a (Patch.ofModel i) u).mp hu, hFu⟩
  · rintro ⟨hF, h0, B, hB, he⟩
    let B' := (chartsEquiv g).symm B
    have hB' : LocalStandard g Ω h μ B' := localStandard_iff.mpr (by
      simpa only [B', Equiv.apply_symm_apply] using hB)
    refine ⟨hF, h0, B', hB', fun i ↦ ?_⟩
    obtain ⟨u, hu, hFu⟩ := he i.model
    exact ⟨u, (numerator_iff a i u).mpr hu, hFu⟩

private theorem harmonicExpansion_iff {p : Candidate g} {m : ℕ} (a : Am g.S m) (F : Series) :
    HarmonicExpansion g p a F ↔
      EllipticNeighborhoods.HarmonicExpansion g.model (candidateEquiv g p) (poleEquiv g.S m a) F := by
  constructor
  · rintro ⟨hF, he⟩
    refine ⟨hF, fun i ↦ ?_⟩
    obtain ⟨W, hw, hW, u, T, U, hu, hT, hU, hFu⟩ := he (Patch.ofModel i)
    exact ⟨W, hw, hW, u, T, U, (numerator_iff a (Patch.ofModel i) u).mp hu, hT, hU, hFu⟩
  · rintro ⟨hF, he⟩
    refine ⟨hF, fun i ↦ ?_⟩
    obtain ⟨W, hw, hW, u, T, U, hu, hT, hU, hFu⟩ := he i.model
    exact ⟨W, hw, hW, u, T, U, (numerator_iff a i u).mpr hu, hT, hU, hFu⟩

private theorem standardProjection_of_model {m : ℕ} {a : Am g.S m} {s : Sections d}
    (hs : EllipticNeighborhoods.StandardProjection g.model (volumeEquiv g.S Ω) h
      (poleEquiv g.S m a) s) :
    StandardProjection g Ω h a s := by
  refine ⟨hs.1, fun μ ↦ ?_⟩
  obtain ⟨⟨F, hF, hu⟩, hs'⟩ := hs.2 μ
  exact ⟨⟨F, (standardExpansion_iff a F).mpr hF,
    fun G hG ↦ hu G ((standardExpansion_iff a G).mp hG)⟩,
    fun G hG ↦ hs' G ((standardExpansion_iff a G).mp hG)⟩

private theorem harmonicProjection_of_model_value {p : Candidate g}
    {m : ℕ} {a : Am g.S m} {s : Sections d}
    (hs : EllipticNeighborhoods.HarmonicProjection g.model (candidateEquiv g p) (poleEquiv g.S m a) s) :
    HarmonicProjection g p a s := by
  obtain ⟨hm, ⟨F, hF, hu⟩, hs'⟩ := hs
  exact ⟨hm, ⟨F, (harmonicExpansion_iff a F).mpr hF,
    fun G hG ↦ hu G ((harmonicExpansion_iff a G).mp hG)⟩,
    fun G hG ↦ hs' G ((harmonicExpansion_iff a G).mp hG)⟩

private def projectionOfModel (Q : EllipticNeighborhoods.Projection S.model) : Projection S :=
  fun m ↦ (Q m).comp (poleEquiv S m).toLinearMap

private theorem coherent_of_model {Q : EllipticNeighborhoods.Projection S.model}
    (hQ : EllipticNeighborhoods.Coherent Q) : Coherent (projectionOfModel Q) :=
  fun m n a b he ↦ hQ m n (poleEquiv S m a) (poleEquiv S n b) he

private theorem projectionResult_of_model {p : Candidate g} {B : Sections d ≃ₗ[ℂ] Sections d}
    (hP : EllipticNeighborhoods.ProjectionResult g.model (volumeEquiv g.S Ω)
      (candidateEquiv g p) h B) : ProjectionResult g Ω p h B := by
  obtain ⟨q, P, hq, hp, hs, hc, hi, honto⟩ := hP
  refine ⟨projectionOfModel q, projectionOfModel P, coherent_of_model hq,
    coherent_of_model hp, fun m a ↦ ?_, fun m a ↦ hc m (poleEquiv g.S m a),
    fun m n a b he ↦ hi m n (poleEquiv g.S m a) (poleEquiv g.S n b) he, fun m hu ↦ ?_⟩
  · exact ⟨standardProjection_of_model (hs m _).1, harmonicProjection_of_model_value (hs m _).2⟩
  · have ⟨hinj, hsurj⟩ := honto m (fun k h1 h2 ↦ (leadingOnto_iff g k).mp (hu k h1 h2))
    refine ⟨hinj.comp (poleEquiv g.S m).injective, ?_⟩
    have he : Set.range (projectionOfModel P m) = Set.range (P m) := by
      ext s
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨poleEquiv g.S m a, rfl⟩
      · rintro ⟨a, rfl⟩
        refine ⟨(poleEquiv g.S m).symm a, ?_⟩
        change P m (poleEquiv g.S m ((poleEquiv g.S m).symm a)) = P m a
        exact congrArg (P m) ((poleEquiv g.S m).apply_symm_apply a)
    rw [he]
    exact hsurj

/-- Transfer the projection comparison theorem from the proof model to the independent challenge statement. -/
theorem harmonicProjection_of_model (proof : EllipticNeighborhoods.ProjectionComparisonTheorem) : ProjectionComparisonTheorem := by
  refine ⟨harmonicCoordinates_full, fun d ↦ ?_⟩
  obtain ⟨H, hH, hB, hall⟩ := proof.2 d.model
  refine ⟨H, fun h ↦ ⟨isCompletion_iff.mpr (hH h).1,
    fun F hF ↦ (hH h).2 F (isCompletion_iff.mp hF)⟩, hB, fun g ↦ ?_⟩
  obtain ⟨Ω, p, h, B, hn, hp, hw, hpot, hchange, hproj⟩ := hall g.model
  let Ω' := (volumeEquiv g.S).symm Ω
  let p' := (candidateEquiv g).symm p
  have eΩ : volumeEquiv g.S Ω' = Ω := (volumeEquiv g.S).apply_symm_apply Ω
  have ep : candidateEquiv g p' = p := (candidateEquiv g).apply_symm_apply p
  refine ⟨Ω', p', h, B, normalized_iff.mpr (eΩ ▸ hn), harmonic_iff.mpr ?_,
    normalWalls_iff.mpr ?_, ?_, hchange, projectionResult_of_model ?_⟩
  · rwa [eΩ, ep]
  · rwa [eΩ]
  · exact hpot
  · rwa [eΩ, ep]

/-- The projection comparison theorem with the independent challenge definitions. -/
theorem harmonicProjection_full : ProjectionComparisonTheorem :=
  harmonicProjection_of_model EllipticNeighborhoods.harmonicProjection_full

end Challenge
