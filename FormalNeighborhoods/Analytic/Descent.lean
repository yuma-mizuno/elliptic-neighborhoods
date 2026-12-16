module

public import FormalNeighborhoods.Analytic.Cylinder
public import FormalNeighborhoods.Formal.Normalize.Marked

/-! A normalizing coordinate change intertwines the generators and descends
to a unique marked isomorphism of the two analytic towers. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


theorem first_pull (F : Series) (i : ℕ) (z : ℂ) :
    coeff i (Series.pull (Series.base + 1) X F) z = coeff i F (z+1) := by
  have e : Series.base + 1 = C (fun z : ℂ ↦ z + 1) := by
    rw [Series.base, ← map_one C, ← map_add]
    rfl
  rw [e, Series.coeff_pull_C, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · simp
  intro j _ hj
  simp [coeff_X_pow, Ne.symm hj]

theorem HasCoordinates.first_equivariant {d' : Data} (P : Cylinder d Y) (Q : Cylinder d' Y')
    {B : ChartMap} {L : formalPlane ⟶ formalPlane} (hL : HasCoordinates L B.Z (X * B.R))
    (ez : Entire B.Z) (er : Entire B.R) (pz : PeriodicSeries (B.Z - Series.base))
    (pr : PeriodicSeries B.R) : P.a.hom ≫ L = L ≫ Q.a.hom := by
  have e1 : Entire 1 := by
    intro i z
    rw [coeff_one]
    split <;> exact analyticAt_const
  have ea : Entire (Series.base + 1) := by
    intro i z
    rw [map_add]
    exact (Entire.base i z).add (e1 i z)
  have eV := Entire.X.mul er
  have h₁ := P.first.comp hL ea Entire.X coeff_zero_X ez eV (coeff_zero_X_mul _)
  have h₂ := hL.comp Q.first ez eV (coeff_zero_X_mul _) ea Entire.X coeff_zero_X
  have eZ : Series.pull (Series.base + 1) X B.Z = B.act (Series.base + 1) := by
    rw [B.act_add Entire.base e1, B.act_base, B.act_one]
    ext i z
    have e := pz i z
    rw [first_pull, map_add, Pi.add_apply]
    have eb := first_pull Series.base i z
    rw [Series.pull_base_eq, map_add, Pi.add_apply] at eb
    simp only [map_sub,Pi.sub_apply] at e
    linear_combination e - eb
  have eT : Series.pull (Series.base + 1) X (X * B.R) = B.act X := by
    rw [B.act_transverse]
    ext i z
    rw [first_pull]
    exact (PeriodicSeries.X.mul pr) i z
  rw [eZ,eT] at h₁
  exact h₁.unique h₂

theorem HasCoordinates.second_equivariant (P : Cylinder d Y) (Q : Cylinder d Y')
    {h : Walls d} {μ : ℝ} {c : ℂ → ℂ} {u : Series} {B : ChartMap}
    {L : formalPlane ⟶ formalPlane} (hL : HasCoordinates L B.Z (X * B.R))
    (hn : Normalizes P.G u c h μ B) (hw : IsWallAction h μ Q.G) :
    P.b.hom ≫ L = L ≫ Q.b.hom := by
  obtain ⟨ez,er,_,_,_,_,_,e⟩ := hn
  have h₁ := P.second.comp hL P.regular.1 (Entire.X.mul P.regular.2.1) (coeff_zero_X_mul _)
    ez (Entire.X.mul er) (coeff_zero_X_mul _)
  have h₂ := hL.comp Q.second ez (Entire.X.mul er) (coeff_zero_X_mul _)
    Q.regular.1 (Entire.X.mul Q.regular.2.1) (coeff_zero_X_mul _)
  have eZ : P.G.act B.Z = B.act Q.G.Z := by
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := (hw i).1
    have hq := PowerSeries.jet_eq_jet_iff.mp ((hw i).2 ss hs).1
    exact (PowerSeries.jet_eq_jet_iff.mp (e i ss hs).1 i (by omega)).trans
      (B.act_agree hq i (by omega)).symm
  have eT : P.G.act (X * B.R) = B.act (X * Q.G.R) := by
    apply PowerSeries.ext
    intro i
    obtain ⟨ss,hs⟩ := (hw i).1
    have hq := PowerSeries.jet_eq_jet_iff.mp ((hw i).2 ss hs).2
    exact (PowerSeries.jet_eq_jet_iff.mp (e i ss hs).2 i (by omega)).trans
      (B.act_agree hq i (by omega)).symm
  change HasCoordinates _ (P.G.act B.Z) (P.G.act (X * B.R)) at h₁
  rw [eZ,eT] at h₁
  exact h₁.unique h₂

/-- A standard wall normal form determines an isomorphism between the original and standard
quotients with the prescribed marking. -/
theorem descend_normalization (P : Cylinder d Y) (Q : Cylinder d Y')
    {h : Walls d} {μ : ℝ} {c : ℂ → ℂ} {u : Series} {B : ChartMap}
    (hc : P.IsMarking c) (hn : Normalizes P.G u c h μ B) (hw : IsWallAction h μ Q.G) :
    ∃! f : Y ≅ Y', P.e.hom ≫ f.hom.app 0 = Q.e.hom ∧
      ∃ L : formalPlane ≅ formalPlane, HasCoordinates L.hom B.Z (PowerSeries.X * B.R) ∧
        P.p ≫ f.hom = L.hom ≫ Q.p := by
  have ⟨ez,er,pz,pr,hz,hr,_⟩ := hn
  have hu (z : ℂ) : coeff 1 ((X : Series) * B.R) z ≠ 0 := by
    rw [show 1 = 0+1 from rfl, coeff_succ_X_mul, hr]
    exact hc.2.2.1 z
  obtain ⟨L,hL⟩ := Analytic.exists_axisIso ez (Entire.X.mul er) hz (coeff_zero_X_mul _) hu
  obtain ⟨f,ef,hf⟩ := P.descend_iso Q L (hL.first_equivariant P Q ez er pz pr)
    (hL.second_equivariant P Q hn hw)
  refine ⟨f,⟨P.boundary_descend Q hL hz ef,L,hL,ef⟩,?_⟩
  rintro g ⟨_,K,hK,ek⟩
  apply hf
  rw [ek,hK.unique hL]

end FormalNeighborhoods
