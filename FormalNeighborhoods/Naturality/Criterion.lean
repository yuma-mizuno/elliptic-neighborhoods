module

public import FormalNeighborhoods.Naturality.Transport.Basic
public import FormalNeighborhoods.Completion.Truncation

/-! For liftable towers the first discrepancy factors through the Poisson
quotient. The completion is triangular, so the same test works on the
harmonic coordinates. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}

open CategoryTheory TauCeti
variable {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}
    {P : Cylinder d Y} {Q : Cylinder d' Y'}
    {s : HarmonicChart h μ} {t : HarmonicChart h' ν}
    {L : formalPlane ⟶ formalPlane} {A : Marking d d'}


theorem liftable_harmonic_injective {k : Walls d} (s : HarmonicChart h μ) (u : HarmonicChart k μ)
    (hh : LiftsAll h μ) (hk : LiftsAll k μ)
    (hc : ∀ m > 0, 0 < Module.finrank ℂ (PoissonQuotient d m) → s.c m = u.c m) :
    h = k := by
  funext m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · funext i
      simpa using i.isLt
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ (PoissonQuotient d m)) with hQ | hQ
    · obtain ⟨ξ,hξ⟩ := first_wall_difference hm (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j) ih
      have : FiniteDimensional ℂ (ThetaPiece d m) :=
        Module.Finite.of_basis (thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
      have hSub : Subsingleton (PoissonQuotient d m) := Module.finrank_zero_iff.mp hQ
      funext i
      have e := LinearMap.congr_fun hξ (sigma d m i)
      rw [wallValue_sigma,Pi.sub_apply,Pi.sub_apply,LinearMap.comp_apply,Subsingleton.elim
        ((thetaBracketSpan d m).mkQ _) 0,map_zero] at e
      exact sub_eq_zero.mp e
    · have he := hc m hm hQ
      rw [harmonicCoordinates_eq_completion s,harmonicCoordinates_eq_completion u] at he
      have hu : (conj d.τ).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ
      have ec := Completion.correction_congr hu ih
      simp only [Completion.correction,Pi.sub_apply,he] at ec
      exact sub_right_inj.mp ec

/-- An extension of the marking, when it exists, is unique. Compatibility of the wall functionals
characterizes existence, and for liftable walls it suffices to test the bracket quotients. -/
theorem extension_criterion {d d' : Data} {Y Y' : ℕ ⥤ TauCeti.ComplexAnalyticSpace.{0}}
    (P : Cylinder d Y) (Q : Cylinder d' Y') {h : Walls d} {h' : Walls d'} {μ ν : ℝ}
    (hw : IsWallAction h μ P.G) (hw' : IsWallAction h' ν Q.G)
    (s : HarmonicChart h μ) (s' : HarmonicChart h' ν) {A : Marking d d'} (R : ThetaPullback A) :
    let extendsMap := ExtendsMarking P.p Q.p A.α A.t A.r
    let compatible := CompatibleAt R s.c s'.c
    (∀ F F', extendsMap F → extendsMap F' → F = F') ∧
    ((∃ F, extendsMap F) ↔ ∀ m > 0, compatible m) ∧
    (LiftsAll h μ → LiftsAll h' ν →
      ((∃ F, extendsMap F) ↔ ∀ m > 0,
        0 < Module.finrank ℂ (PoissonQuotient d m) → compatible m)) := by
  obtain ⟨hu,he⟩ := extension_iff hw hw' s s' R
  refine ⟨hu,he,fun hh hh' ↦ ⟨fun h m hm _ ↦ he.mp h m hm,?_⟩⟩
  intro hc
  obtain ⟨c,ec⟩ := ThetaPullback.exists_transport A s'.c
  let k := Completion.inverse (conj d.τ) c
  obtain ⟨u,eu⟩ := exists_harmonicChart k μ
  have hc' : u.c = c := eu.trans (Completion.inverse_right
    (by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ) c)
  obtain ⟨Z,V,e⟩ := Linearizes.of_potential u s' A (hc' ▸ ec)
  have hk : LiftsAll k μ := e.lifts R hh'
  have eh : h = k := by
    refine liftable_harmonic_injective s u hh hk ?_
    intro m hm hr
    apply thetaPotential_injective_at
    rw [hc',ec]
    exact (R.compatible_iff _ _ hm).mp (hc m hm hr)
  have es : s.c = u.c := by
    rw [harmonicCoordinates_eq_completion s,harmonicCoordinates_eq_completion u,eh]
  apply he.mpr
  rw [R.all_compatible,es,hc',ec]

end FormalNeighborhoods
