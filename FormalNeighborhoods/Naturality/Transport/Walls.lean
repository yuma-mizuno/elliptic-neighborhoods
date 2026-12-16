module

public import FormalNeighborhoods.Naturality.Descent

/-! The pullback of a harmonic potential is again a harmonic potential. -/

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


theorem thetaPotential_row (c : Walls d) (m : ℕ) :
    coeff m (thetaPotential c) = testDual d m
      (conj (-kappa⁻¹ * rootMass d m) • (∑ j, conj (c m j) • sigma d m j)) := by
  rw [testDual_smul,testDual_expansion]
  funext z
  simp only [testDual,thetaPotential,coeff_mk,eta,rootMass,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,← frame_metric,Complex.ofReal_pow,← Complex.mul_conj',map_mul,
    Complex.conj_conj,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every target wall sequence has a source sequence with compatible wall functionals in all
heights. -/
theorem ThetaPullback.exists_transport (A : Marking d d') (c' : Walls d') :
    ∃ c : Walls d, thetaPotential c = A.potential (thetaPotential c') := by
  obtain ⟨hR⟩ := existsUnique_thetaPullback A
  let R : ThetaPullback A := hR.default
  have he (m : ℕ) : ∃ v : Fin (d.n*m) → ℂ, ∀ c : Walls d, c m = v →
      coeff m (thetaPotential c) = coeff m (A.potential (thetaPotential c')) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨0,fun c _ ↦ ?_⟩
      funext z
      rw [coeff_zero_thetaPotential,Marking.potential,coeff_C_mul,Pi.mul_apply,
        A.coeff_transport,coeff_zero_thetaPotential,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero]
    obtain ⟨g,hg⟩ := R.potential_repr c' m
    let a := conj (-kappa⁻¹ * rootMass d m)
    have ha : a ≠ 0 := by
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr
        (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero kappa_ne_zero)) (rootMass_ne_zero d hm))
    let u := (normalizedBasis d m hm).symm (a⁻¹ • g)
    refine ⟨fun i ↦ conj (u i),fun c hc ↦ ?_⟩
    rw [thetaPotential_row,hg,hc]
    simp only [Complex.conj_conj,← normalizedBasis_apply d m hm]
    change testDual d m (a • normalizedBasis d m hm ((normalizedBasis d m hm).symm (a⁻¹ • g))) = _
    rw [LinearEquiv.apply_symm_apply,smul_inv_smul₀ ha]
  choose c hc using he
  exact ⟨c,PowerSeries.ext fun m ↦ hc m c rfl⟩

/-- Compatibility of the wall functionals in all positive heights is equivalent to equality of the
transported harmonic potentials. -/
theorem ThetaPullback.all_compatible (R : ThetaPullback A) (c : Walls d) (c' : Walls d') :
    (∀ m > 0, CompatibleAt R c c' m) ↔ thetaPotential c = A.potential (thetaPotential c') := by
  refine ⟨fun h ↦ PowerSeries.ext fun m ↦ ?_,fun h m hm ↦ (R.compatible_iff c c' hm).mpr
    (congrArg (coeff m) h)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · funext z
    rw [coeff_zero_thetaPotential,Marking.potential,coeff_C_mul,Pi.mul_apply,A.coeff_transport,
      coeff_zero_thetaPotential,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero]
  exact (R.compatible_iff c c' hm).mp (h m hm)

end FormalNeighborhoods
