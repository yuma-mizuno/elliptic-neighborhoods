module

public import FormalNeighborhoods.Harmonic.Coordinates
public import FormalNeighborhoods.Harmonic.Projection.Period.Pairing

/-! Division by the normal unit of a harmonic chart and its effect on finite jets. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Series
open scoped ComplexConjugate
variable {d : Data} {h : Walls d} {b μ : ℝ} {m : ℕ}


theorem JetEq.pull_input {U V : Series} (e : JetEq m U V) (Z T : Series) :
    JetEq m (Series.pull Z T U) (Series.pull Z T V) := by
  intro j hj
  funext z
  simp only [Series.pull, coeff_mk]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [e k (by have := Finset.mem_range.mp hk; omega)]

namespace HarmonicChart

variable (s : HarmonicChart h μ)

theorem tail_unit : IsUnit (tail s.T) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_tail,
    s.normal_one]
  exact isUnit_one

/-- The pole-cleared numerator of the formal pullback after division by the normal factor to the
required power. -/
def numerator (m : ℕ) (F : Series) : Series :=
  ↑(s.tail_unit.unit⁻¹) ^ m * pull s.Z s.T F

theorem numerator_eq (m : ℕ) (F : Series) :
    tail s.T ^ m * s.numerator m F = pull s.Z s.T F := by
  unfold numerator
  rw [← mul_assoc, ← mul_pow, s.tail_unit.mul_val_inv, one_pow, one_mul]

theorem numerator_agree (t : HarmonicChart h b) {ss : List ℚ}
    (hs : IsSlopeList d μ m ss) (ht : IsSlopeList d b m ss) (F : Series) :
    JetEq (m+1) (s.numerator m F) (t.numerator m F) := by
  obtain ⟨_, hz, hT⟩ := s.agree_jets t hs ht
  have he : JetEq (m+1) (tail s.T) (tail t.T) := by
    intro j hj
    rw [coeff_tail, coeff_tail, hT _ (by omega)]
  apply eqBelow_mul_unit_cancel (s.tail_unit.pow m)
  rw [numerator_eq]
  refine (hz.pull (hT.mono (by omega)) F).trans ?_
  rw [← t.numerator_eq m F]
  exact (he.symm.pow _).mul (.refl _)

/-- The harmonic projection of a pole numerator, given by its scalar mean and its pairings with the
dual theta basis. -/
def value (m : ℕ) (F : Series) : ThetaVector d.n m :=
  (torusMean d (coeff m (s.numerator m F)), fun i ↦
    thetaPairing d i.1.val (coeff (m - i.1.val) (s.numerator m F)) i.2)

theorem value_spec (m : ℕ) (F : Series) : IsHarmonicValue s m F (s.value m F) :=
  ⟨s.numerator m F, PowerSeries.jet_eq_jet_iff.mpr (by rw [numerator_eq]; exact JetEq.refl _),
    rfl, fun _ ↦ rfl⟩

theorem value_eq {F : Series} {x : ThetaVector d.n m} (hx : IsHarmonicValue s m F x) :
    s.value m F = x := by
  obtain ⟨U,hu,hx,hy⟩ := hx
  have he : JetEq (m+1) (s.numerator m F) U := by
    apply eqBelow_mul_unit_cancel (s.tail_unit.pow m)
    rw [numerator_eq]
    exact JetEq.symm (PowerSeries.jet_eq_jet_iff.mp hu)
  apply Prod.ext
  · simp only [value, he m (by omega), hx]
  · funext i
    exact (congrArg (fun f ↦ thetaPairing d i.1.val f i.2)
      (he (m - i.1.val) (by omega))).trans (hy i).symm

theorem value_agree (t : HarmonicChart h b) {ss : List ℚ}
    (hs : IsSlopeList d μ m ss) (ht : IsSlopeList d b m ss) (F : Series) :
    s.value m F = t.value m F := by
  have he := s.numerator_agree t hs ht F
  apply Prod.ext
  · simp only [value, he m (by omega)]
  · funext i
    exact congrArg (fun f ↦ thetaPairing d i.1.val f i.2) (he (m - i.1.val) (by omega))

end HarmonicChart
end FormalNeighborhoods
