module

public import FormalNeighborhoods.Naturality.Duality
public import FormalNeighborhoods.Naturality.Kernel.Transform

/-! The dual theta frame and the pairing under change of marking. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open TauCeti
variable {A : Marking d d'} (R : ThetaPullback A)

theorem thetaPiece_shift (g : ThetaPiece d m) (l : ℤ × ℤ) (z : ℂ) :
    g.val (d.shift l z) = d.factor l z ^ m * g.val z := by
  rw [factor_pow]
  simpa only [Data.shift,Int.natCast_mul] using
    add_eq_thetaFactor_mul_of_mem_thetaSections g.property l.1 l.2 z

theorem testDual_law (g : ThetaPiece d m) : CoefficientLaw d m (testDual d m g) := by
  intro l z
  have he := congrArg Complex.ofReal (thetaMetric_add_mul_norm_thetaFactor_sq
    (α := 0) (β := 0) (k := d.n * (m : ℤ)) d.hτ.ne' l.1 l.2 z)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,← Complex.mul_conj'] at he
  rw [testDual,testDual,thetaPiece_shift,map_mul, factor_pow,← he]
  unfold Data.shift
  ring

theorem testDual_periodic {f : ℂ → ℂ}
    (hf : ∀ l z, f (d.shift l z) = d.factor l z ^ m * f z) (g : ThetaPiece d m) :
    DoublyPeriodic d (testDual d m g * f) := by
  intro l z
  rw [Pi.mul_apply,hf,mul_left_comm,← mul_assoc,testDual_law g,Pi.mul_apply]

theorem testDual_smul (c : ℂ) (g : ThetaPiece d m) :
    testDual d m (conj c • g) = c • testDual d m g := by
  funext z
  simp only [testDual,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_conj]
  ring

theorem thetaMetric_pow (d : Data) (m : ℕ) (z : ℂ) :
    thetaMetric (d.n * (m : ℤ)) d.τ z = (thetaMetric d.n d.τ z) ^ m := by
  rw [thetaMetric_def,thetaMetric_def,← Real.exp_natCast_mul]
  push_cast
  congr 1
  ring

namespace Marking
/-- The degree-`m` constant by which the marking changes the normalized theta metric. -/
def metricRatio (A : Marking d d') (m : ℕ) : ℂ := (↑(‖A.normalized 0‖ ^ 2 : ℝ) : ℂ) ^ m

theorem metricRatio_ne_zero (A : Marking d d') (m : ℕ) : A.metricRatio m ≠ 0 := by
  unfold metricRatio normalized
  exact pow_ne_zero m (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr
    (div_ne_zero (A.unit 0) (Complex.exp_ne_zero _)))))

theorem metricRatio_eq (A : Marking d d') (m : ℕ) (z : ℂ) :
    (A.metricRatio m * (thetaMetric (d.n * (m : ℤ)) d.τ z : ℂ)) =
      (A.r z * conj (A.r z)) ^ m * (thetaMetric (d'.n * (m : ℤ)) d'.τ (A.point z) : ℂ) := by
  have he := (eq_div_iff (thetaMetric_pos _).ne').mp (A.normalized_norm z)
  rw [A.normalized_eq z] at he
  have he' := congrArg Complex.ofReal he
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at he'
  rw [metricRatio,thetaMetric_pow,thetaMetric_pow,Complex.ofReal_pow _ m,Complex.ofReal_pow _ m,
    ← mul_pow,← mul_pow,he', Complex.ofReal_pow,Complex.mul_conj']

end Marking

theorem ThetaPullback.testDual_transform (g : ThetaPiece d' m) (z : ℂ) :
    A.metricRatio m * testDual d m (R.T m g) z =
      A.r z ^ m * testDual d' m g (A.point z) := by
  have hn := A.unit z
  have hn' : conj (A.r z) ≠ 0 := by simpa using hn
  rw [testDual,testDual,← mul_assoc, A.metricRatio_eq, R.eval,map_mul,map_pow,map_inv₀,
    Marking.point,mul_pow]
  rw [inv_pow]
  field_simp [hn']

theorem ThetaPullback.testDual_mean {f : ℂ → ℂ} (hf : Continuous f)
    (hp : ∀ l z, f (d'.shift l z) = d'.factor l z ^ m * f z)
    (g : ThetaPiece d' m) :
    A.metricRatio m * torusMean d (testDual d m (R.T m g) *
      (fun z ↦ (A.r z)⁻¹ ^ m * f (A.point z))) = torusMean d' (testDual d' m g * f) := by
  rw [← (testDual_periodic hp g).mean_mark ((testDual_continuous g).mul hf) A,
    ← smul_eq_mul,← torusMean_smul]
  congr 1
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply]
  rw [← mul_assoc,R.testDual_transform]
  rw [inv_pow]
  field_simp [A.unit z]

end FormalNeighborhoods
