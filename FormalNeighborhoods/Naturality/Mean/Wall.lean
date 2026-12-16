module

public import FormalNeighborhoods.Naturality.DualMetric

/-! Interpretation of the wall functional by integration, including the
normalizing constant in the harmonic potential. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open TauCeti
variable {A : Marking d d'} (R : ThetaPullback A)

theorem wallValue_sigma (c : Walls d) (i : Fin (d.n*m)) :
    wallValue c m (sigma d m i) = c m i := by
  classical
  rw [sigma,map_smul,wallValue,LinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [Module.Basis.coord_apply]
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  · intro j _ hj
    simp [Module.Basis.coord_apply,hj]
  · simp

theorem wallPotential_test (c : Walls d) (m : ℕ) {f : ℂ → ℂ} (hf : Continuous f) :
    -kappa * torusMean d (coeff m (thetaPotential c) * f) =
      ∑ j : Fin (d.n*m), c m j * thetaPairing d m f j := by
  have he : -kappa • (coeff m (thetaPotential c) * f) =
      ∑ j : Fin (d.n*m), c m j • (fun z ↦ frame d m z * f z * eta d m j z) := by
    funext z
    simp only [Pi.smul_apply,Pi.mul_apply,thetaPotential,coeff_mk,Finset.sum_apply,smul_eq_mul,
      ← mul_assoc,neg_mul_neg,mul_inv_cancel₀ kappa_ne_zero,one_mul,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← smul_eq_mul,← torusMean_smul,he,torusMean_sum]
  · simp only [torusMean_smul,smul_eq_mul,thetaPairing]
  · intro j _
    exact (((continuous_frame d _).mul hf).mul (continuous_eta d _ j)).const_smul _

theorem wallPotential_pair (c : Walls d) (hm : 0 < m) (g : ThetaPiece d m) :
    -kappa * torusMean d (coeff m (thetaPotential c) * g.val) = wallValue c m g := by
  rw [wallPotential_test c m (mem_thetaSections_iff.mp g.property).1.continuous]
  let a := (normalizedBasis d m hm).symm g
  have eg : g = ∑ i, a i • sigma d m i :=
    ((normalizedBasis d m hm).apply_symm_apply g).symm.trans (normalizedBasis_apply _ _ _ a)
  rw [eg,map_sum]
  simp only [Submodule.coe_sum,SetLike.val_smul,smul_eq_mul,
    map_smul,wallValue_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (∑ x, a x • (sigma d m x).val) = fun z ↦ ∑ x, a x * (sigma d m x).val z by
    funext z; simp,thetaPairing_apply_expansion,mul_comm]

theorem wallPotential_repr (c : Walls d) (m : ℕ) :
    ∃ g : ThetaPiece d m, coeff m (thetaPotential c) = testDual d m g := by
  refine ⟨conj (-kappa⁻¹ * rootMass d m) • (∑ j, conj (c m j) • sigma d m j),?_⟩
  rw [testDual_smul,testDual_expansion]
  funext z
  simp only [testDual,thetaPotential,coeff_mk,eta,rootMass,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,← frame_metric,Complex.ofReal_pow,← Complex.mul_conj',map_mul,
    Complex.conj_conj,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem ThetaPullback.potential_repr (c' : Walls d') (m : ℕ) (R : ThetaPullback A) :
    ∃ g : ThetaPiece d m, coeff m (A.potential (thetaPotential c')) = testDual d m g := by
  obtain ⟨g,hg⟩ := wallPotential_repr c' m
  refine ⟨conj ((A.α^2)⁻¹ * A.metricRatio m) • (R.T m g),?_⟩
  rw [testDual_smul]
  funext z
  rw [Marking.potential,coeff_C_mul,Pi.mul_apply, A.coeff_transport,hg,
    ← R.testDual_transform,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem ThetaPullback.potential_mean (c' : Walls d') (hm : 0 < m)
    (F : ThetaPiece d' m) :
    A.α^2 * (-kappa * torusMean d (coeff m (A.potential (thetaPotential c')) *
      (R.T m F).val)) = wallValue c' m F := by
  obtain ⟨g,hg⟩ := wallPotential_repr c' m
  have e : coeff m (A.potential (thetaPotential c')) =
      ((A.α^2)⁻¹ * A.metricRatio m) • testDual d m (R.T m g) := by
    funext z
    rw [Marking.potential,coeff_C_mul,Pi.mul_apply,A.coeff_transport,hg,
      ← R.testDual_transform,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have eF : (R.T m F).val = (fun z ↦ (A.r z)⁻¹ ^ m * F.val (A.point z)) :=
    funext (R.eval m F)
  rw [← wallPotential_pair c' hm,hg,e,smul_mul_assoc,torusMean_smul,smul_eq_mul,eF,
    ← R.testDual_mean (mem_thetaSections_iff.mp F.property).1.continuous (thetaPiece_shift F) g]
  field_simp [A.scale]

theorem ThetaPullback.compatible_iff (c : Walls d) (c' : Walls d') (hm : 0 < m) :
    CompatibleAt R c c' m ↔
      coeff m (thetaPotential c) = coeff m (A.potential (thetaPotential c')) := by
  have e (F : ThetaPiece d' m) : wallValue c' m F = A.α^2 * wallValue c m (R.T m F) ↔
      torusMean d (coeff m (thetaPotential c) * (R.T m F).val) =
        torusMean d (coeff m (A.potential (thetaPotential c')) * (R.T m F).val) := by
    rw [← R.potential_mean c' hm F, ← wallPotential_pair c hm (R.T m F),
      mul_right_inj' (pow_ne_zero 2 A.scale),mul_right_inj' (neg_ne_zero.mpr kappa_ne_zero),eq_comm]
  constructor
  · intro hc
    obtain ⟨g,hg⟩ := wallPotential_repr c m
    obtain ⟨g',hg'⟩ := R.potential_repr c' m
    rw [hg,hg']
    congr 1
    apply testDual_ext hm
    intro W
    obtain ⟨F,rfl⟩ := (R.T m).surjective W
    rw [← hg,← hg']
    exact (e F).mp (LinearMap.congr_fun hc F)
  · intro hc
    apply LinearMap.ext
    intro F
    exact (e F).mpr (by rw [hc])

end FormalNeighborhoods
