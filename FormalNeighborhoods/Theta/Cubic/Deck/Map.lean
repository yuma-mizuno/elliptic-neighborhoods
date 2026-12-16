module

public import FormalNeighborhoods.Theta.Cubic.Deck.Basic
public import FormalNeighborhoods.Formal.EntirePull
import FormalNeighborhoods.Polar.Periodic

/-! # The plane cubic deck map and its normal multiplier -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open PowerSeries WallConstantTerm

/-- The full projective multiplier of the cubic deck transition, including its boundary theta
multiplier. -/
def DeckTransition.projectiveScale {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : Series := C (thetaMultiplier τ).val * T.L

theorem DeckTransition.scale_entire {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : Entire T.projectiveScale := by
  apply Entire.mul ?_ T.entireL
  intro j z
  rw [coeff_C]
  split_ifs
  · exact (thetaMultiplier τ).property.1.analyticAt z
  · exact analyticAt_const

theorem DeckTransition.scale_periodic {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : PeriodicSeries T.projectiveScale := by
  apply PeriodicSeries.mul ?_ T.periodicL
  intro j z
  rw [coeff_C]
  split_ifs
  · exact (thetaMultiplier τ).property.2 z
  · rfl

theorem DeckTransition.scale_leading {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : coeff 0 T.projectiveScale = (thetaMultiplier τ).val := by
  rw [DeckTransition.projectiveScale, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, T.initL, mul_one]

theorem DeckTransition.transverse_eq {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : T.V = PowerSeries.X * T.projectiveScale ^ 3 := by
  have he : Series.pull T.Z T.V PowerSeries.X = T.V := by
    ext j z
    exact Series.pull_X_at (congrFun T.initV z) j
  calc T.V = Series.pull T.Z T.V PowerSeries.X := he.symm
    _ = Series.pull T.Z T.V (MvPolynomial.aeval (formalCoordinates τ ν) (equation τ)) := by
      rw [formalCoordinates_equation]
    _ = MvPolynomial.aeval (fun i ↦ T.projectiveScale * formalCoordinates τ ν i) (equation τ) := by
      rw [Series.pull_aeval_entire T.initV _ (formalCoordinates_entire τ ν)]
      congr 2
      exact funext T.relation
    _ = PowerSeries.X * T.projectiveScale ^ 3 := by
      rw [aeval_mul_common (equation_homogeneous τ), formalCoordinates_equation, mul_comm]

/-- The projective gauge scales the normal coordinate by its cube. -/
def DeckTransition.chart {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) : ChartMap :=
  ⟨T.Z, T.projectiveScale ^ 3⟩

theorem DeckTransition.chart_coordinates {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) (i : Fin 3) :
    T.chart.act (formalCoordinates τ ν i) = T.projectiveScale * formalCoordinates τ ν i := by
  rw [ChartMap.act, DeckTransition.chart, ← T.transverse_eq]
  exact T.relation i

theorem DeckTransition.chart_regular {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) :
    Entire T.chart.Z ∧ Entire T.chart.R ∧
      PeriodicSeries (T.chart.Z - Series.base) ∧ PeriodicSeries T.chart.R := by
  refine ⟨T.entireZ, ?_, ?_, T.scale_periodic.power _⟩
  · unfold DeckTransition.chart
    rw [pow_succ, pow_succ, pow_one]
    exact (T.scale_entire.mul T.scale_entire).mul T.scale_entire
  · change PeriodicSeries (T.Z - Series.base)
    have he : T.Z - Series.base = (T.Z - C (fun z ↦ z+(τ : ℂ))) + C (fun _ ↦ (τ : ℂ)) := by
      simp only [Series.base]
      have hp : (fun z : ℂ ↦ z+((τ : ℂ))) = id + fun _ ↦ (τ : ℂ) := rfl
      rw [hp, map_add]
      abel
    rw [he]
    intro j z
    rw [map_add, Pi.add_apply, Pi.add_apply, T.periodicZ j z, coeff_C]
    split_ifs <;> rfl

theorem thetaMultiplier_cube (τ : UpperHalfPlane) (z : ℂ) :
    (thetaMultiplier τ).val z ^ 3 = TauCeti.thetaFactor 9 τ 0 0 0 1 z := by
  change TauCeti.thetaFactor 3 τ 0 0 0 1 z ^ 3 = _
  rw [TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem DeckTransition.chart_normal_leading {τ : UpperHalfPlane} {ν : TransverseField τ}
    (T : DeckTransition τ ν) (z : ℂ) : coeff 0 T.chart.R z = TauCeti.thetaFactor 9 τ 0 0 0 1 z := by
  change PowerSeries.coeff (R := ℂ → ℂ) 0 (T.projectiveScale ^ 3) z = _
  rw [coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
    scale_leading, Pi.pow_apply, thetaMultiplier_cube]

end FormalNeighborhoods.CubicPresentation