module

public import FormalNeighborhoods.Naturality.Orthonormal

/-! The coordinates of a harmonic coefficient are recovered by integration
against holomorphic theta sections. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open TauCeti
/-- The conjugate of a theta section multiplied by the invariant theta metric, giving a test
function for the period pairing. -/
def testDual (d : Data) (m : ℕ) (g : ThetaPiece d m) (z : ℂ) : ℂ :=
  (thetaMetric (d.n * (m : ℤ)) d.τ z : ℂ) * conj (g.val z)

/-- The square root of the Gaussian normalization factor for the period pairing in height `m`. -/
def rootMass (d : Data) (m : ℕ) := (Real.sqrt (2*d.n*m*d.τ.im) : ℂ)

theorem rootMass_ne_zero (d : Data) (hm : 0 < m) : rootMass d m ≠ 0 := by
  have := d.hn
  have := d.hτ
  unfold rootMass
  positivity

theorem testDual_continuous (g : ThetaPiece d m) : Continuous (testDual d m g) :=
  (Complex.continuous_ofReal.comp continuous_thetaMetric).mul
    (Complex.continuous_conj.comp (mem_thetaSections_iff.mp g.property).1.continuous)

theorem testDual_expansion (d : Data) (m : ℕ) (a : Fin (d.n*m) → ℂ) :
    testDual d m (∑ i, a i • sigma d m i) =
      ∑ i, conj (a i) • testDual d m (sigma d m i) := by
  funext z
  simp only [testDual,Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,
    smul_eq_mul,map_sum,map_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem thetaPairing_test (d : Data) (m : ℕ) (f : ℂ → ℂ) (i : Fin (d.n*m)) :
    thetaPairing d m f i = rootMass d m * torusMean d (testDual d m (sigma d m i) * f) := by
  rw [← smul_eq_mul,← torusMean_smul,thetaPairing]
  congr 1
  funext z
  simp only [eta,testDual,rootMass,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    ← frame_metric,Complex.ofReal_pow,← Complex.mul_conj',map_mul]
  ring

theorem testDual_sigma_mean (d : Data) (m : ℕ) (i j : Fin (d.n*m)) :
    rootMass d m * torusMean d (testDual d m (sigma d m j) * (sigma d m i).val) =
      if i = j then 1 else 0 := by
  rw [← thetaPairing_test]
  exact torusMean_sigma_eta d m i j

theorem testDual_separates (hm : 0 < m) {g : ThetaPiece d m}
    (h : ∀ F : ThetaPiece d m, torusMean d (testDual d m g * F.val) = 0) : g = 0 := by
  let a := (normalizedBasis d m hm).symm g
  have eg : g = ∑ i, a i • sigma d m i :=
    ((normalizedBasis d m hm).apply_symm_apply g).symm.trans (normalizedBasis_apply _ _ _ a)
  have he (j : Fin (d.n*m)) := h (sigma d m j)
  have ha (j : Fin (d.n*m)) : conj (a j) = 0 := by
    have e := he j
    rw [eg,testDual_expansion,Finset.sum_mul,torusMean_sum] at e
    · have h' := congrArg (rootMass d m * ·) e
      simp only [smul_mul_assoc,torusMean_smul,smul_eq_mul,Finset.mul_sum,mul_zero] at h'
      simp_rw [mul_left_comm (rootMass d m) (conj _), testDual_sigma_mean] at h'
      simpa using h'
    · exact fun i _ ↦ ((testDual_continuous _).const_smul _).mul (continuous_sigma d m j)
  rw [eg]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [(map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
    (ha j),zero_smul]

theorem testDual_sub (g h : ThetaPiece d m) :
    testDual d m (g-h) = testDual d m g - testDual d m h := by
  funext z
  simp [testDual,mul_sub]

theorem testDual_ext (hm : 0 < m) {g g' : ThetaPiece d m}
    (he : ∀ F : ThetaPiece d m, torusMean d (testDual d m g * F.val) =
      torusMean d (testDual d m g' * F.val)) : g = g' := by
  apply sub_eq_zero.mp
  apply testDual_separates hm
  intro F
  have hc := (mem_thetaSections_iff.mp F.property).1.continuous
  rw [testDual_sub, sub_mul, torusMean_sub d ((testDual_continuous _).mul hc)
    ((testDual_continuous _).mul hc), he F,sub_self]

end FormalNeighborhoods
