module

public import EllipticNeighborhoods.Hamilton.Realization
public import EllipticNeighborhoods.Hamilton.StrictCalculus

/-! Theorem 4.3. All choices of normalized form, harmonic pair and initial
wall data are made here, after proving the analytic and geometric comparisons. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries
open scoped ComplexConjugate

def transportedData {d : Data} {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    {b : ℝ} (hs : Irrational b) {A : Global d}
    (ha : readGlobal A = thetaPotential (H (conj d.τ))) : HarmonicStandardData A h (-b*d.n) := by
  refine standardDataOfTransport hH hs ha ?_ ?_ ?_
  · intro F
    rw [strictTransport_apply]
    exact smooth_strictRead_transport _ _ _ _
  · intro F
    rw [strictTransport_apply]
    exact kernel_strictRead_transport _ _ _ _
  · rw [strictTransport_apply,strictTransport_apply]
    apply preservesForm_strictRead_transport d hH b _ _ (vertical_normal_bracket hH hs _)
    exact (verticalLimit_order _ _ _ normal_order 0 (by decide)).trans coeff_zero_X

theorem realization43 : Realization43 :=
  realization_of_standardData fun {_} h {_} hs {_} ha ↦ ⟨transportedData (completion_spec h) hs ha⟩

/-- Harmonic coordinates with their completed theta formula, on the full sheaf. -/
theorem harmonicCoordinates_full : Theorem43 :=
  theorem43_iff.mpr ⟨geometry43,realization43,rigidity43⟩

end EllipticNeighborhoods
