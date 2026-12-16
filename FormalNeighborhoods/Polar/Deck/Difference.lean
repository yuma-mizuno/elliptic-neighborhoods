module

public import FormalNeighborhoods.Polar.LaurentDifference
public import FormalNeighborhoods.Theta.Bracket.Basic
public import Mathlib.Analysis.Complex.Periodic
import TauCeti.Analysis.Fourier.Decay

/-!
# Negative-degree deck equations

A periodic entire forcing term decomposes into residue classes of its Laurent coefficients. The negative-degree deck equation has a periodic entire solution precisely when every pairing with the dual theta sections vanishes.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open Function MeasureTheory LaurentDifference

variable {d : Data} {b : ℕ}

private theorem qParam_one (z : ℂ) : Periodic.qParam 1 z = Complex.exp (kappa * z) := by
  simp [Periodic.qParam, kappa]

private theorem periodic_exponential : Periodic (fun z : ℂ ↦ Complex.exp (kappa * z)) 1 := by
  intro z
  have hk : Complex.exp kappa = 1 := by
    simpa only [kappa, Int.cast_one, one_mul] using Complex.exp_int_mul_two_pi_mul_I 1
  change Complex.exp (kappa * (z + 1)) = _
  rw [mul_add, mul_one, Complex.exp_add, hk, mul_one]

private theorem cuspFunction_differentiableOn {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hp : Periodic F 1) : DifferentiableOn ℂ (Periodic.cuspFunction 1 F) {0}ᶜ := by
  intro x hx
  have hz := Periodic.qParam_right_inv (show (1 : ℝ) ≠ 0 by norm_num) (q := x) hx
  rw [← hz]
  exact (Periodic.differentiableAt_cuspFunction one_ne_zero hp (hF _)).differentiableWithinAt

theorem LaurentSummable.entire_periodic {f : ℤ → ℂ} (hf : LaurentSummable f) :
    Differentiable ℂ (fun z ↦ laurentSum f (Complex.exp (kappa * z))) ∧
      Periodic (fun z ↦ laurentSum f (Complex.exp (kappa * z))) 1 := by
  constructor
  · intro z
    have h₀ : DifferentiableAt ℂ (laurentSum f) (Complex.exp (kappa * z)) :=
      (hf.differentiableOn_sum _ (Complex.exp_ne_zero _)).differentiableAt
        (isClosed_singleton.isOpen_compl.mem_nhds (Complex.exp_ne_zero _))
    have h₁ : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (kappa * w)) z := by fun_prop
    exact h₀.comp z h₁
  · exact periodic_exponential.comp (laurentSum f)

/-- Laurent coefficients in the convention that the mode at j is exp(-2πijz). -/
def periodicLaurentCoeff (F : ℂ → ℂ) (j : ℤ) : ℂ :=
  TauCeti.circleLaurentCoeff (Periodic.cuspFunction 1 F) 0 1 (-j)

theorem periodicLaurentCoeff_summable {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hp : Periodic F 1) :
    LaurentSummable (periodicLaurentCoeff F) :=
  laurentSummable_coefficients (cuspFunction_differentiableOn hF hp)

theorem periodicLaurentCoeff_sum {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hp : Periodic F 1) (z : ℂ) :
    laurentSum (periodicLaurentCoeff F) (Complex.exp (kappa * z)) = F z := by
  unfold periodicLaurentCoeff
  rw [laurentSum_coefficients (cuspFunction_differentiableOn hF hp) (Complex.exp_ne_zero _),
    ← qParam_one]
  exact Periodic.eq_cuspFunction one_ne_zero hp z

private theorem wallPart_zeroCut {n : ℕ} [NeZero n] (w : ℤ → ℂ) (a : Fin n → ℂ) (z : ℂ) :
    laurentSum (wallPart n w (fun _ ↦ 0) a) (Complex.exp (kappa * z)) =
      ∑ i : Fin n, (a i / w (i.val : ℤ)) * Complex.exp (-kappa * i.val * z) := by
  classical
  let e (i : Fin n) : ℤ := residueIndex n i 0
  have he (i : Fin n) : e i = i.val := by simp [e, residueIndex, Int.divModEquiv_symm_apply]
  have hinj : Injective e := fun _ _ h ↦ congrArg Prod.snd ((Int.divModEquiv n).symm.injective h)
  rw [laurentSum, tsum_eq_sum (s := Finset.univ.image e)]
  · rw [Finset.sum_image hinj.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [e, wallPart_residueIndex, ↓reduceIte]
    rw [← show e i = residueIndex n i 0 from rfl, he, ← Complex.exp_intCast_mul, Int.cast_neg,
      Int.cast_natCast]
    congr 2
    ring
  · intro j hj
    have hne : (Int.divModEquiv n j).1 ≠ 0 := by
      intro hq
      apply hj
      refine Finset.mem_image.mpr ⟨(Int.divModEquiv n j).2, Finset.mem_univ _, ?_⟩
      change (Int.divModEquiv n).symm (0, (Int.divModEquiv n j).2) = j
      rw [← hq, Prod.mk.eta, Equiv.symm_apply_apply]
    simp only [wallPart, ite_eq_right hne, zero_mul]

/-- Every negative-degree deck coboundary annihilates the corresponding positive
theta sections under the period integral. -/
theorem negativeDeck_pairing (d : Data) (b : ℕ) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (pG : Periodic G 1) (f : ThetaPiece d b) :
    (∫ x : ℝ in 0..1, (G (x : ℂ) - d.factor (0, 1) x ^ b * G ((x : ℂ) + d.τ)) *
      f.val x) = 0 := by
  let P (z : ℂ) := G z * f.val z
  have hf := thetaPiece_mem_iff.mp f.property
  have hf₁ : Periodic f.val 1 := by
    intro z
    simpa using (TauCeti.mem_thetaSections_iff.mp f.property).2.1 z
  have hp : Periodic P ((1 : ℝ) : ℂ) := by
    intro z
    rw [Complex.ofReal_one]
    dsimp only [P]
    rw [pG, hf₁]
  have hd : Differentiable ℂ P := hG.mul hf.1
  have hP (z : ℂ) : (G z - d.factor (0, 1) z ^ b * G (z+d.τ)) * f.val z =
      P z - P (z+d.τ) := by
    have hz := hf.2 (0, 1) z
    simp only [Data.shift, Int.cast_zero, Int.cast_one, add_zero, one_mul] at hz
    dsimp only [P]
    rw [hz]
    ring
  simp_rw [hP]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ P x) volume 0 1 :=
    (hd.continuous.comp Complex.continuous_ofReal).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ ↦ P (x+d.τ)) volume 0 1 :=
    (hd.continuous.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub h1 h2,
    hp.intervalIntegral_comp_add_eq_of_differentiable hd d.τ, sub_self]

private theorem residual_pairing (d : Data) (hb : 0 < b) (A : Fin (d.n*b) → ℂ)
    [NeZero (d.n*b)] (j : Fin (d.n*b)) :
    (∫ x : ℝ in 0..1,
      laurentSum (wallPart (d.n*b) (normalizingGaussian d b) (fun _ ↦ 0) A)
        (Complex.exp (kappa * (x : ℂ))) *
      (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hb) d.hτ 0 0 j).val x) =
      A j / normalizingGaussian d b j.val := by
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hb) d.hτ 0 0
  let W (i : Fin (d.n*b)) := A i / normalizingGaussian d b i.val
  let V (i : Fin (d.n*b)) (x : ℝ) := W i * Complex.exp (-kappa * i.val * (x : ℂ)) * (B j).val x
  have hd := (TauCeti.mem_thetaSections_iff.mp (B j).property).1
  have hi (i : Fin (d.n*b)) : IntervalIntegrable (V i) volume 0 1 := by
    exact (((continuous_const.mul (show Continuous _ by fun_prop)).mul
      (hd.continuous.comp Complex.continuous_ofReal))).intervalIntegrable 0 1
  simp_rw [wallPart_zeroCut, Finset.sum_mul]
  change (∫ x : ℝ in 0..1, ∑ i, V i x) = W j
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hi i)]
  have heval (i : Fin (d.n*b)) :
      (∫ x : ℝ in 0..1, V i x) = W i * (if j = i then 1 else 0) := by
    simp only [V, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [← Module.Basis.repr_self_apply B j i, TauCeti.thetaSectionsBasis_repr_apply,
      TauCeti.twistedFourierCoeff_eq_integral]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [kappa, Complex.ofReal_zero, add_zero, Int.cast_natCast]
    congr 2
    ring
  simp_rw [heval, mul_ite, mul_one, mul_zero]
  simp

theorem degreeSplit_profile_eq_zero (d : Data) {b : ℕ} (hb : 0 < b) [NeZero (d.n*b)]
    {R : ℂ → ℂ} (hR : Differentiable ℂ R) (pR : Periodic R 1)
    (hpair : ∀ f : ThetaPiece d b, (∫ x : ℝ in 0..1, R (x : ℂ) * f.val x) = 0)
    {A : Fin (d.n*b) → ℂ} {K : ℤ → ℂ}
    (hK : DegreeSplit (d.n*b) (periodicLaurentCoeff R) (normalizingGaussian d b)
      (fun _ ↦ 0) (A,K)) : ∀ j, A j = 0 := by
  have hr := periodicLaurentCoeff_summable hR pR
  let G (z : ℂ) := laurentSum K (Complex.exp (kappa * z))
  have hG := LaurentSummable.entire_periodic hK.1
  have hEq (z : ℂ) := hK.function_equation hb hr z
  simp only [periodicLaurentCoeff_sum hR pR] at hEq
  let W (z : ℂ) := laurentSum (wallPart (d.n*b) (normalizingGaussian d b) (fun _ ↦ 0) A)
    (Complex.exp (kappa * z))
  have hW (z : ℂ) : W z = R z + (G z - d.factor (0, 1) z ^ b * G (z+d.τ)) := by
    specialize hEq z
    change G z - d.factor (0, 1) z ^ b * G (z+d.τ) = W z - R z at hEq
    linear_combination -hEq
  have hWA (f : ThetaPiece d b) : (∫ x : ℝ in 0..1, W (x : ℂ) * f.val x) = 0 := by
    have hf := (TauCeti.mem_thetaSections_iff.mp f.property).1.continuous.comp Complex.continuous_ofReal
    have hg := hG.1.continuous
    have hfactor : Continuous (d.factor (0, 1)) := by
      change Continuous (fun z ↦ TauCeti.thetaFactor (d.n : ℤ) d.τ 0 0 0 1 z)
      simp only [TauCeti.thetaFactor_def]
      fun_prop
    change Continuous G at hg
    have h1 : IntervalIntegrable (fun x : ℝ ↦ R (x : ℂ) * f.val x) volume 0 1 :=
      ((hR.continuous.comp Complex.continuous_ofReal).mul hf).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ ↦
        (G (x : ℂ) - d.factor (0, 1) x ^ b * G ((x : ℂ)+d.τ)) * f.val x) volume 0 1 :=
      (((hg.comp Complex.continuous_ofReal).sub
        (((hfactor.comp Complex.continuous_ofReal).pow b).mul
          (hg.comp (Complex.continuous_ofReal.add continuous_const)))).mul hf).intervalIntegrable 0 1
    simp_rw [hW, add_mul]
    rw [intervalIntegral.integral_add h1 h2, hpair, negativeDeck_pairing d b hG.1 hG.2 f, zero_add]
  have hA (j : Fin (d.n*b)) : A j = 0 := by
    have he := residual_pairing d hb A j
    rw [show (∫ x : ℝ in 0..1, W (x : ℂ) *
      (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hb) d.hτ 0 0 j).val x) = 0 from hWA _] at he
    exact (div_eq_zero_iff.mp he.symm).resolve_right (normalizingGaussian_ne_zero _ _ _)
  exact hA

/-- A periodic entire inhomogeneity is a negative-degree deck coboundary exactly
when its period pairing with every positive-degree theta section vanishes. -/
theorem negativeDeck_solvable_iff (d : Data) (hb : 0 < b) {R : ℂ → ℂ}
    (hR : Differentiable ℂ R) (pR : Periodic R 1) :
    (∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Periodic G 1 ∧
      ∀ z, G z - d.factor (0, 1) z ^ b * G (z+d.τ) = R z) ↔
      ∀ f : ThetaPiece d b, (∫ x : ℝ in 0..1, R (x : ℂ) * f.val x) = 0 := by
  constructor
  · rintro ⟨G, hG, pG, he⟩ f
    simp_rw [← he]
    exact negativeDeck_pairing d b hG pG f
  · intro hpair
    let : NeZero (d.n*b) := ⟨(Nat.mul_pos d.hn hb).ne'⟩
    have hr := periodicLaurentCoeff_summable hR pR
    obtain ⟨⟨A, K⟩, hK, _⟩ := split_degree_gaussian d b hb (periodicLaurentCoeff R) (fun _ ↦ 0) hr
    have hA := degreeSplit_profile_eq_zero d hb hR pR hpair hK
    let G (z : ℂ) := laurentSum K (Complex.exp (kappa * z))
    have hG := LaurentSummable.entire_periodic hK.1
    have hEq (z : ℂ) := hK.function_equation hb hr z
    simp only [periodicLaurentCoeff_sum hR pR] at hEq
    let W (z : ℂ) := laurentSum (wallPart (d.n*b) (normalizingGaussian d b) (fun _ ↦ 0) A)
      (Complex.exp (kappa * z))
    have hW (z : ℂ) : W z = R z + (G z - d.factor (0, 1) z ^ b * G (z+d.τ)) := by
      specialize hEq z
      change G z - d.factor (0, 1) z ^ b * G (z+d.τ) = W z - R z at hEq
      linear_combination -hEq
    have hWzero (z : ℂ) : W z = 0 := by simp [W, wallPart_zeroCut, hA]
    refine ⟨-G, hG.1.neg, (fun z ↦ congrArg Neg.neg (hG.2 z)), fun z ↦ ?_⟩
    have hh := hW z
    rw [hWzero] at hh
    change -G z - d.factor (0, 1) z ^ b * -G (z+d.τ) = R z
    linear_combination hh

end FormalNeighborhoods
