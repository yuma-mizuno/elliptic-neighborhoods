module

public import FormalNeighborhoods.Naturality.Transport.Basic
public import FormalNeighborhoods.Completion.Truncation
public import FormalNeighborhoods.Theta.Bracket.Rigidity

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
  refine hh.eq_of_eq_on_quotients hk ?_
  intro m hm hr ih
  have he := hc m hm hr
  rw [harmonicCoordinates_eq_completion s, harmonicCoordinates_eq_completion u] at he
  have hu : (conj d.τ).im < 0 := by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ
  have ec := Completion.correction_congr hu ih
  simp only [Completion.correction, Pi.sub_apply, he] at ec
  exact sub_right_inj.mp ec

/-- Equality of the pulled-back potentials at a positive height determines the source row. -/
theorem CompatibleAt.eq_row {k : Walls d} {R : ThetaPullback A}
    (hh : CompatibleAt R h h' m) (hk : CompatibleAt R k h' m) (hm : 0 < m) : h m = k m := by
  apply thetaPotential_injective_at
  exact ((R.compatible_iff _ _ hm).mp hh).trans ((R.compatible_iff _ _ hm).mp hk).symm

/-- Transporting a harmonic chart along a marking preserves liftability. The source cut
can be chosen independently of the cut on the target. -/
theorem ThetaPullback.exists_liftable_transport (R : ThetaPullback A)
    (t : HarmonicChart h' ν) (hh' : LiftsAll h' ν) (μ : ℝ) :
    ∃ (k : Walls d) (u : HarmonicChart k μ), LiftsAll k μ ∧ ∀ m > 0, CompatibleAt R u.c t.c m := by
  obtain ⟨c, ec⟩ := ThetaPullback.exists_transport A t.c
  let k := Completion.inverse (conj d.τ) c
  obtain ⟨u, eu⟩ := exists_harmonicChart k μ
  have hc : u.c = c := eu.trans (Completion.inverse_right
    (by rw [Complex.conj_im]; exact neg_neg_of_pos d.hτ) c)
  have he : thetaPotential u.c = A.potential (thetaPotential t.c) := hc.symm ▸ ec
  obtain ⟨Z, V, e⟩ := Linearizes.of_potential u t A he
  exact ⟨k, u, e.lifts R hh', (R.all_compatible _ _).mpr he⟩

/-- In degree at least five, compatibility of the initial walls suffices for compatibility
of the completed walls at every height. -/
theorem ThetaPullback.completion_compatible_of_first (R : ThetaPullback A)
    (hn : 5 ≤ d.n) (hh : LiftsAll h μ) (hh' : LiftsAll h' ν) (h₁ : CompatibleAt R h h' 1) :
    ∀ m > 0, CompatibleAt R (completion h (conj d.τ)) (completion h' (conj d'.τ)) m := by
  obtain ⟨t, ht⟩ := exists_harmonicChart h' ν
  obtain ⟨k, u, hk, hAll⟩ := R.exists_liftable_transport t hh' μ
  rw [harmonicCoordinates_eq_completion u, ht] at hAll
  have first {D : Data} (w : Walls D) :
      wallValue (completion w (conj D.τ)) 1 = wallValue w 1 := by
    apply wallValue_sameRow
    funext i
    exact (completion_spec w).one i _ (by rw [Complex.conj_im]; exact neg_neg_of_pos D.hτ)
  have he := hAll 1 Nat.one_pos
  rw [CompatibleAt, first, first] at he
  have hkh := liftable_rigidity hn hh hk (h₁.eq_row he Nat.one_pos)
  rwa [hkh]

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
  obtain ⟨k, u, hk, hAll⟩ := R.exists_liftable_transport s' hh' μ
  have eh : h = k := liftable_harmonic_injective s u hh hk
    (fun m hm hr ↦ (hc m hm hr).eq_row (hAll m hm) hm)
  have es : s.c = u.c := by
    rw [harmonicCoordinates_eq_completion s, harmonicCoordinates_eq_completion u, eh]
  apply he.mpr
  rw [es]
  exact hAll

end FormalNeighborhoods
