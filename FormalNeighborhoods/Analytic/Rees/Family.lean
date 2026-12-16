module

public import FormalNeighborhoods.Analytic.Equation.Volume.Family

/-!
# Analytic families of lifted Rees equations

A family with fixed theta specialization admits jointly analytic equation lifts, deck charts and
normalized invariant log volumes. These data describe the corresponding formal neighborhoods
before wall normalization.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries

variable {d : Data} {r k : ℕ}

/-- Analytic families of homogeneous equations yield analytic families of their
formal deck transitions and normalized residue volume densities. -/
theorem ThetaCone.exists_equationDeckVolume_family
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (D : ThetaCone d r k) (G : P → Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (eG : ∀ p j, AnalyticPolynomialAt (fun t ↦ G t j) p)
    (hg : ∀ t j, (G t j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ t j, ThetaCone.specializeNormal r (G t j) = D.R j) :
    ∃ (L : P → Fin r → Series) (T : P → ChartMap) (U : P → Series),
      (∀ p, JointAnalyticAt (fun t ↦ (T t).Z) p ∧
        JointAnalyticAt (fun t ↦ (T t).R) p ∧ JointAnalyticAt U p) ∧
      ∀ t, (∀ i, coeff 0 (L t i) = D.x i ∧ Entire (L t i) ∧ PeriodicSeries (L t i)) ∧
        (∀ j, poleNumeratorEval (L t) (G t j) = 0) ∧
        (Entire (T t).Z ∧ Entire (T t).R ∧
          PeriodicSeries ((T t).Z - Series.base) ∧ PeriodicSeries (T t).R) ∧
        (coeff 0 (T t).Z = (fun z ↦ z + d.τ) ∧ coeff 0 (T t).R = d.factor (0,1)) ∧
        (∀ i, (T t).act (L t i) = (T t).R ^ D.w i * L t i) ∧
        (T t).IsVolume (U t) ∧ coeff 0 (U t) = 1 := by
  obtain ⟨L,eL,hL⟩ := D.exists_equationLifts_family G eG hg₀
  have hL₀ t i := ((hL t).1 i).1
  have pL t i := ((hL t).1 i).2.2
  have hLG t := (hL t).2
  obtain ⟨T,eT,hT⟩ := D.exists_equationDeck_family eL pL hL₀ hg hg₀ hLG
  obtain ⟨U,eU,hU⟩ := D.exists_equationVolume_family L eL pL hL₀ G eG hg hg₀ hLG T
    (fun t ↦ (hT t).1.1) (fun t ↦ (hT t).1.2.1) (fun t ↦ (hT t).2.1.1)
    (fun t z ↦ (hT t).2.1.2 ▸ d.factor_nonzero (0,1) z) (fun t ↦ (hT t).2.2)
  exact ⟨L,T,U,fun p ↦ ⟨(eT p).1,(eT p).2,eU p⟩,
    fun t ↦ ⟨(hL t).1,hLG t,(hT t).1,(hT t).2.1,(hT t).2.2,hU t⟩⟩

end FormalNeighborhoods
