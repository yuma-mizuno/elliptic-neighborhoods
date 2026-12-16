module

public import FormalNeighborhoods.Analytic.Conjugacy
public import FormalNeighborhoods.Harmonic.Projection.Pole.Conjugacy

/-! Classification and rigidity for the marked wall quotients. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


variable {h k : Walls d} {μ ν : ℝ} {P : Cylinder d Y} {Q : Cylinder d Y'}

theorem ExtendsMarking.normalization (hp : IsWallAction h μ P.G) (hq : IsWallAction k ν Q.G)
    {f : Y ≅ Y'} (hf : ExtendsMarking P.p Q.p 1 0 1 f) :
    ∃ B, Normalizes P.G 1 1 k ν B ∧
      ∃ L : formalPlane ≅ formalPlane, HasCoordinates L.hom B.Z (X * B.R) ∧
        P.p ≫ f.hom = L.hom ≫ Q.p := by
  obtain ⟨Z,V,L,hl,hz,hr,ep⟩ := hf
  let B : ChartMap := ⟨Z,Series.tail V⟩
  have ez : Entire B.Z := hl.regular.1
  have er : Entire B.R := by
    intro i z
    change AnalyticAt ℂ (coeff i (Series.tail V)) z
    rw [Series.coeff_tail]
    exact hl.regular.2.1 _ _
  have hb : coeff 0 B.Z = id := hz.trans (funext fun z ↦ by simp)
  have hc : coeff 0 B.R = 1 := (Series.coeff_tail V 0).trans hr
  have eL : HasCoordinates L.hom B.Z (X * B.R) := by
    change HasCoordinates L.hom Z (X * Series.tail V)
    rwa [x_mul_tail_of_zero hl.regular.2.2]
  obtain ⟨pz,pr,e⟩ := P.intertwine_standard Q ep eL hb er
  have hj := ChartMap.conjugacy_volume hp hq ez er pz pr hb e
  refine ⟨B,?_,L,eL,ep⟩
  exact Cylinder.IsMarking.normalizes_of_composition ez er pz pr hb hc
    (by rw [one_mul,hj]) (by rw [← hq.eq_standard]; exact e)

/-- The standard models of two wall neighborhoods admit a marked isomorphism exactly when their wall
data coincide. -/
theorem marked_iso_iff (P : Cylinder d Y) (Q : Cylinder d Y') {h k : Walls d} {μ ν : ℝ}
    (hp : IsWallAction h μ P.G) (hq : IsWallAction k ν Q.G) :
    let marked := ExtendsMarking P.p Q.p 1 0 1
    ((∃ f, marked f) ↔ h = k) ∧ (∀ f g, marked f → marked g → f = g) := by
  have hv : P.G.IsVolume 1 := by rw [hp.eq_standard]; exact standardChart_isVolume _ _
  obtain ⟨u,hu,w,hw⟩ := marked_normal_form P hp.marking ⟨1,hv⟩
  have eu : 1 = u := (hu 1).mp ⟨hv,by simp⟩
  subst u
  have hid : ExtendsMarking P.p P.p 1 0 1 (Iso.refl Y) :=
    ⟨Series.base,X,Iso.refl _,HasCoordinates.identity,by simp [Series.base]; rfl,by simp,by simp⟩
  obtain ⟨A,hA,_⟩ := hid.normalization hp hp
  have ew := (hw μ).2 h A hA
  subst w
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨f,hf⟩
    obtain ⟨B,hB,_⟩ := ExtendsMarking.normalization hp hq hf
    exact ((hw ν).2 k B hB).symm
  · rintro rfl
    obtain ⟨B,hB⟩ := (hw ν).1.exists
    obtain ⟨f,_,L,hL,ep⟩ := (descend_normalization P Q hp.marking hB hq).exists
    refine ⟨f,B.Z,X * B.R,L,hL,?_,?_,ep⟩
    · rw [hB.2.2.2.2.1]
      funext z
      simp
    · rw [show 1 = 0+1 from rfl, coeff_succ_X_mul,hB.2.2.2.2.2.1]
  · intro f g hf hg
    obtain ⟨B,hB,L,hL,ef⟩ := ExtendsMarking.normalization hp hq hf
    obtain ⟨C,hC,K,hK,eg⟩ := ExtendsMarking.normalization hp hq hg
    have ek := (hw ν).2 k B hB
    subst k
    have e := (hw ν).1.unique hB hC
    subst C
    apply Iso.ext
    apply P.cancel
    rw [ef,eg,hL.unique hK]

end FormalNeighborhoods
