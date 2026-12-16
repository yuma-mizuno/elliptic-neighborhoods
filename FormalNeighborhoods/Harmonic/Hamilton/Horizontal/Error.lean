module

public import FormalNeighborhoods.Harmonic.Hamilton.Horizontal.Bounds

/-! The mass error of the strict normal-coordinate substitution. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology Interval

private def CoeffMem {E : Type*} (S : Subalgebra ℂ (E → ℂ)) (F : E → ℂ⟦X⟧) : Prop :=
  ∀ n : ℕ, (fun w ↦ coeff n (F w)) ∈ S

private theorem coeffMem_const {E : Type*} (S : Subalgebra ℂ (E → ℂ)) (F : ℂ⟦X⟧) :
    CoeffMem S (fun _ ↦ F) := by
  intro n
  exact S.algebraMap_mem (coeff n F)

private theorem CoeffMem.mul {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {F G : E → ℂ⟦X⟧}
    (hF : CoeffMem S F) (hG : CoeffMem S G) : CoeffMem S (fun w ↦ F w * G w) := by
  intro n
  have h := S.sum_mem (t := Finset.antidiagonal n)
    (fun p _ ↦ S.mul_mem (hF p.1) (hG p.2))
  convert h using 1
  funext w
  rw [coeff_mul, Finset.sum_apply]
  rfl

private theorem CoeffMem.add {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {F G : E → ℂ⟦X⟧}
    (hF : CoeffMem S F) (hG : CoeffMem S G) : CoeffMem S (fun w ↦ F w + G w) := by
  intro n
  simpa only [map_add, Pi.add_def] using S.add_mem (hF n) (hG n)

private theorem CoeffMem.neg {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {F : E → ℂ⟦X⟧}
    (hF : CoeffMem S F) : CoeffMem S (fun w ↦ -F w) := by
  intro n
  simpa only [map_neg, Pi.neg_def] using S.neg_mem (hF n)

private theorem CoeffMem.pow {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {F : E → ℂ⟦X⟧}
    (hF : CoeffMem S F) (j : ℕ) : CoeffMem S (fun w ↦ F w ^ j) := by
  induction j with
  | zero => simpa only [pow_zero] using coeffMem_const S (1 : ℂ⟦X⟧)
  | succ j ih => simpa only [pow_succ] using ih.mul hF

private theorem CoeffMem.subst {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {F G : E → ℂ⟦X⟧}
    (hF : CoeffMem S F) (hG : CoeffMem S G) (h0 : ∀ w, constantCoeff (G w) = 0) :
    CoeffMem S (fun w ↦ (F w).subst (G w)) := by
  intro n
  have h := S.sum_mem (t := Finset.range (n+1)) (fun j _ ↦ S.mul_mem (hF j) (hG.pow j n))
  convert h using 1
  funext w
  rw [coeff_subst_eq_sum_range _ (h0 w), Finset.sum_apply]
  rfl

private theorem CoeffMem.C {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {f : E → ℂ}
    (hf : f ∈ S) : CoeffMem S (fun w ↦ C (f w)) := by
  intro n
  cases n
  · simpa only [coeff_C, ite_true] using hf
  · simp only [coeff_C, Nat.succ_ne_zero, ite_false]
    exact S.zero_mem

private theorem algEquiv_map_C (e : ℂ⟦X⟧ ≃ₐ[ℂ] ℂ⟦X⟧) (c : ℂ) : e (C c) = C c := by
  have h : algebraMap ℂ ℂ⟦X⟧ c = C c := by
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← h, AlgEquiv.commutes]

private def powerDifference (Ψ D : ℂ⟦X⟧) : ℕ → ℂ⟦X⟧
  | 0 => 0
  | j+1 => powerDifference Ψ D j * Ψ + X ^ j * D

private theorem powerDifference_mul {Ψ D : ℂ⟦X⟧} {q : ℂ} (h : Ψ - X = C q * D)
    (j : ℕ) : Ψ ^ j - X ^ j = C q * powerDifference Ψ D j := by
  induction j with
  | zero => simp [powerDifference]
  | succ j ih =>
    rw [powerDifference, mul_add, pow_succ, pow_succ]
    have h₁ : C q * (powerDifference Ψ D j * Ψ) = (Ψ ^ j - X ^ j) * Ψ := by
      rw [← mul_assoc, ← ih]
    have h₂ : C q * (X ^ j * D) = X ^ j * (Ψ - X) := by rw [h, mul_left_comm]
    rw [h₁,h₂]
    ring

private theorem CoeffMem.powerDifference {E : Type*} {S : Subalgebra ℂ (E → ℂ)}
    {Ψ D : E → ℂ⟦X⟧} (hΨ : CoeffMem S Ψ) (hD : CoeffMem S D) (j : ℕ) :
    CoeffMem S (fun w ↦ powerDifference (Ψ w) (D w) j) := by
  induction j with
  | zero => exact coeffMem_const S 0
  | succ j ih => exact (ih.mul hΨ).add ((coeffMem_const S (X ^ j)).mul hD)

/-- If the logarithm of a strict coordinate is a scalar times a series with bounded
coefficients, the coefficient error of inverse substitution factors through that scalar.
The multiplier at each input degree has coefficients in the same coefficient subalgebra. -/
private theorem inverseSubstitution_error_coeff {E : Type*} (S : Subalgebra ℂ (E → ℂ))
    (q : E → ℂ) (hq : q ∈ S) (B : E → ℂ⟦X⟧) (hB : CoeffMem S B)
    (h0 : ∀ w, constantCoeff (C (q w) * B w) = 0) :
    ∃ T : ℕ → ℕ → E → ℂ, (∀ j k, T j k ∈ S) ∧
      ∀ (F : E → ℂ⟦X⟧) (w : E) (m : ℕ),
        coeff m ((exponentialCoordinate (C (q w) * B w) (h0 w)).substAlgEquiv.symm (F w) - F w) =
          q w * ∑ j ∈ Finset.range (m+1), coeff j (F w) * T j m w := by
  let L := fun w ↦ C (q w) * B w
  have hL : CoeffMem S L := (CoeffMem.C hq).mul hB
  let φ := fun w ↦ exponentialCoordinate (L w) (h0 w)
  have hφ : CoeffMem S (fun w ↦ (φ w).toPowerSeries) :=
    exponentialCoordinate_coeff_mem S L hL h0
  have hstrict (w : E) : coeff 1 (φ w).toPowerSeries = 1 :=
    (coeff_succ_X_mul 0 _).trans ((coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_seriesExp (h0 w)))
  let I := fun w ↦ (φ w).substAlgEquiv.symm
  let Ψ := fun w ↦ I w X
  have hΨ : CoeffMem S Ψ :=
    inverseSubstitution_coeff_mem S φ hφ hstrict (fun _ ↦ X) (coeffMem_const S X)
  obtain ⟨P,hP⟩ : (X : ℂ⟦X⟧) ∣ PowerSeries.exp ℂ - 1 :=
    X_dvd_iff.mpr (by simp)
  let G := fun w ↦ X * (B w * P.subst (L w))
  have hG : CoeffMem S G :=
    (coeffMem_const S X).mul (hB.mul ((coeffMem_const S P).subst hL h0))
  have hφ_eq (w : E) : (φ w).toPowerSeries - X = C (q w) * G w := by
    have hh := congrArg (fun F : ℂ⟦X⟧ ↦ F.subst (L w)) hP
    have hl := HasSubst.of_constantCoeff_zero' (h0 w)
    change (PowerSeries.exp ℂ - 1).subst (L w) = (X * P).subst (L w) at hh
    rw [subst_sub hl, subst_mul hl, subst_one (L w), subst_X hl] at hh
    change X * seriesExp (L w) - X = C (q w) * (X * (B w * P.subst (L w)))
    have he : X * (seriesExp (L w) - 1) = X * seriesExp (L w) - X := by rw [mul_sub, mul_one]
    rw [← he]
    rw [show seriesExp (L w) - 1 = L w * P.subst (L w) from hh]
    dsimp only [L]
    ring
  let D := fun w ↦ -(I w (G w))
  have hDb : CoeffMem S D := (show CoeffMem S (fun w ↦ I w (G w)) from
    inverseSubstitution_coeff_mem S φ hφ hstrict G hG).neg
  have hD (w : E) : Ψ w - X = C (q w) * D w := by
    have hEq := congrArg (I w) (hφ_eq w)
    rw [map_sub, map_mul, algEquiv_map_C, ← TauCeti.FormalCoordinate.substAlgEquiv_X,
      AlgEquiv.symm_apply_apply] at hEq
    change X - Ψ w = C (q w) * I w (G w) at hEq
    dsimp only [D]
    linear_combination -hEq
  let T := fun (j k : ℕ) (w : E) ↦ coeff k (powerDifference (Ψ w) (D w) j)
  refine ⟨T, fun j k ↦ hΨ.powerDifference hDb j k, ?_⟩
  intro F w m
  have hΨ0 : constantCoeff (Ψ w) = 0 := by
    change constantCoeff (I w X) = 0
    rw [show I w = (φ w)⁻¹.substAlgEquiv from TauCeti.FormalCoordinate.substAlgEquiv_symm _,
      TauCeti.FormalCoordinate.substAlgEquiv_X]
    exact (φ w)⁻¹.constantCoeff_toPowerSeries
  have hsubst : I w (F w) = (F w).subst (Ψ w) := by
    rw [show I w = (φ w)⁻¹.substAlgEquiv from TauCeti.FormalCoordinate.substAlgEquiv_symm _]
    rw [TauCeti.FormalCoordinate.substAlgEquiv_apply]
    apply congrArg ((F w).subst)
    exact (TauCeti.FormalCoordinate.substAlgEquiv_X (φ w)⁻¹).symm.trans
      (congrArg (fun e : ℂ⟦X⟧ ≃ₐ[ℂ] ℂ⟦X⟧ ↦ e X) (TauCeti.FormalCoordinate.substAlgEquiv_symm _).symm)
  change coeff m (I w (F w) - F w) = q w * _
  have hF := coeff_subst_eq_sum_range (F w) (constantCoeff_X (R := ℂ)) m
  rw [X_subst] at hF
  rw [hsubst, map_sub, coeff_subst_eq_sum_range _ hΨ0, hF]
  simp only [smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_sub, ← map_sub, powerDifference_mul (hD w) j, coeff_C_mul]
  change coeff j (F w) * (q w * T j m w) = _
  ring

private theorem eventually_fieldA_envelope {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (m : ℕ) (a b R : ℝ) :
    ∃ C ≥ 0, ∃ E ≥ 0, ∀ᶠ t in atTop, ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ s ∈ uIcc a b, ∀ z : ℂ, ‖z‖ ≤ R →
        ‖coeff m (fieldA d (H (logVerticalParameter d t)) s (logVerticalParameter d t)
          (exponentialBase z))‖ ≤ g s) ∧ (∫ s in min a b..max a b, g s) ≤ C ∧
        ∀ s, g s ≤ E * Real.sqrt (Real.exp t) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0,le_rfl,0,le_rfl,Eventually.of_forall (fun t ↦
      ⟨fun _ ↦ 0,continuous_const,by simp [coeff_fieldA],by simp,by simp⟩)⟩
  obtain ⟨C,hC,E,hE,hEnv⟩ := eventually_horizontal_envelope hH hm a b R
  let c := ‖kappa⁻¹‖
  refine ⟨c*C,by positivity,c*E,by positivity,?_⟩
  filter_upwards [hEnv] with t ht
  obtain ⟨g,hg,hmajor,hint,hsup⟩ := ht
  refine ⟨fun s ↦ c * g s, hg.const_mul c, ?_, ?_, ?_⟩
  · intro s hs z hz
    have hu := hmajor s hs z hz
    rw [unprimedHorizontalCoeff_eq d _ hm, norm_mul, norm_neg] at hu
    have hk : c * ‖kappa‖ = 1 := by
      rw [← norm_mul, inv_mul_cancel₀ kappa_ne_zero, norm_one]
    rw [← one_mul ‖coeff _ _‖, ← hk, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hint (norm_nonneg _)
  · intro s
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsup s) (norm_nonneg _)

private theorem norm_period_inv_bound (d : Data) (t : ℝ) :
    ‖(d.τ - logVerticalParameter d t)⁻¹‖ ≤ (Real.exp t)⁻¹ := by
  rw [logVerticalParameter, sub_verticalParameter, norm_inv, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg d.hτ.le (Real.exp_nonneg t))]
  exact inv_anti₀ (Real.exp_pos t) (by linarith [d.hτ])

private theorem tendsto_inv_sqrt_depth : Tendsto (fun t ↦ (Real.sqrt (Real.exp t))⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr fun t ↦ ?_
  change Real.exp (-(t/2)) = _
  rw [Real.exp_neg, Real.exp_half]

/-- At every height, the strict-coordinate correction has mass tending to zero. -/
theorem eventually_horizontal_substitution_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (a b R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MassBound a b R ε (fun s z ↦ coeff m (gaussianHorizontal d H (s,t)) z -
      unprimedHorizontalCoeff d (H (logVerticalParameter d t)) m t s z) := by
  let S := eventuallyBoundedCoefficients {p : ℝ × ℂ | p.1 ∈ uIcc a b ∧ ‖p.2‖ ≤ R}
  let u := logVerticalParameter d
  let x := exponentialBase
  let A := fun w : ℝ × (ℝ × ℂ) ↦ fieldA d (H (u w.1)) w.2.1 (u w.1) (x w.2.2)
  let L := fun w : ℝ × (ℝ × ℂ) ↦ transverseLog d (H (u w.1)) w.2.1 (u w.1) (x w.2.2)
  let q := fun w : ℝ × (ℝ × ℂ) ↦ ((Real.sqrt (Real.exp w.1))⁻¹ : ℝ)
  let B := fun w : ℝ × (ℝ × ℂ) ↦ C (Real.sqrt (Real.exp w.1) : ℂ) * L w
  have hq : (fun w ↦ (q w : ℂ)) ∈ S := by
    refine ⟨1,zero_le_one,?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have ht1 : 1 ≤ Real.exp t := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
    intro w hw
    simp only [q, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_le_one_of_one_le₀ (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1)
  have hB : CoeffMem S B := by
    intro j
    obtain ⟨M,hM,E,hE,hEnv⟩ := eventually_fieldA_envelope hH j a b R
    refine ⟨E,hE,?_⟩
    filter_upwards [hEnv] with t ht
    obtain ⟨g,hg,hmajor,hint,hsup⟩ := ht
    intro w hw
    rw [show B (t,w) = C (Real.sqrt (Real.exp t) : ℂ) *
      (C (d.τ - u t)⁻¹ * A (t,w)) from rfl, coeff_C_mul, coeff_C_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    let β := Real.exp t
    have hβ : 0 < β := Real.exp_pos _
    calc
      _ ≤ Real.sqrt β * (β⁻¹ * (E * Real.sqrt β)) := by
        gcongr
        · exact norm_period_inv_bound d t
        · exact (hmajor w.1 hw.1 w.2 hw.2).trans (hsup w.1)
      _ = E := by
        have hsq := Real.sq_sqrt hβ.le
        field_simp [hβ.ne']
        nlinarith
  have hqB (w : ℝ × (ℝ × ℂ)) : C (q w : ℂ) * B w = L w := by
    have hn : (Real.sqrt (Real.exp w.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Real.exp_pos w.1)).ne'
    dsimp only [q,B]
    rw [Complex.ofReal_inv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  have h₀ (w : ℝ × (ℝ × ℂ)) : constantCoeff (C (q w : ℂ) * B w) = 0 := by
    rw [hqB]
    exact constantCoeff_transverseLog ..
  obtain ⟨T,hT,hDiff⟩ := inverseSubstitution_error_coeff S (fun w ↦ (q w : ℂ)) hq B hB h₀
  have hDiffA (s t : ℝ) (z : ℂ) :
      coeff m (gaussianHorizontal d H (s,t)) z -
          unprimedHorizontalCoeff d (H (u t)) m t s z =
        (-kappa * (q (t,(s,z)) : ℂ)) *
          ∑ j ∈ Finset.range (m+1), coeff j (A (t,(s,z))) * T j m (t,(s,z)) := by
    have ht := hDiff A (t,(s,z)) m
    have hψ : (exponentialCoordinate (C (q (t,(s,z)) : ℂ) * B (t,(s,z))) (h₀ (t,(s,z)))) =
        fieldCoordinate d (H (u t)) s (u t) (x z) := by
      apply TauCeti.FormalCoordinate.ext
      change X * seriesExp (C (q (t,(s,z)) : ℂ) * B (t,(s,z))) = X * seriesExp (L (t,(s,z)))
      rw [hqB]
    rw [hψ] at ht
    change coeff m (primedFieldA d (H (u t)) s (u t) (x z) - A (t,(s,z))) = _ at ht
    rw [unprimedHorizontalCoeff_eq d _ hm, gaussianHorizontal, coeff_C_mul, Pi.mul_apply,
      coeff_rectangleA, ← mul_sub, ← map_sub]
    rw [mul_assoc, ← ht]
  have hmass (j : ℕ) : ∃ C ≥ 0, ∀ᶠ t in atTop,
      MassBound a b R C (fun s z ↦ coeff j (A (t,(s,z)))) := by
    obtain ⟨C,hC,E,hE,hEnv⟩ := eventually_fieldA_envelope hH j a b R
    exact ⟨C,hC,hEnv.mono (fun t ht ↦ by
      obtain ⟨g,hg,hmajor,hint,_⟩ := ht
      exact ⟨g,hg, hmajor,hint⟩)⟩
  choose C hC hmass using hmass
  have hb (j : ℕ) : ∃ D ≥ 0, ∀ᶠ t in atTop, ∀ s ∈ uIcc a b, ∀ z, ‖z‖ ≤ R →
      ‖T j m (t,(s,z))‖ ≤ D := by
    obtain ⟨D,hD,ht⟩ := hT j m
    exact ⟨D,hD,ht.mono (fun t h s hs z hz ↦ h (s,z) ⟨hs,hz⟩)⟩
  choose D hD hb using hb
  let ι := Finset.range (m+1)
  let N := ∑ j ∈ ι, D j * C j
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hD j) (hC j)
  let P : ℝ := ι.card * N
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hlim : Tendsto (fun t ↦ ‖kappa‖ * (Real.sqrt (Real.exp t))⁻¹ * P) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (tendsto_inv_sqrt_depth.const_mul ‖kappa‖).mul_const P
  filter_upwards [(eventually_all_finset ι).mpr (fun j (_ : j ∈ ι) ↦ (hmass j).and (hb j)),
    hlim.eventually (Iic_mem_nhds hε)] with t ht htε
  have hs (j : ℕ) (hj : j ∈ ι) : MassBound a b R N
      (fun s z ↦ coeff j (A (t,(s,z))) * T j m (t,(s,z))) := by
    apply MassBound.mono
      ((ht j hj).1.scale (hD j) (fun s hs z hz ↦ ?_))
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hD j) (hC j)) hj)
    rw [norm_mul, mul_comm (D j)]
    exact mul_le_mul_of_nonneg_left ((ht j hj).2 s hs z hz) (norm_nonneg _)
  apply MassBound.mono ((MassBound.sum ι _ hs).scale (D := ‖kappa‖ * (Real.sqrt (Real.exp t))⁻¹)
    (by positivity) ?_) (by exact htε)
  intro s hs z hz
  rw [hDiffA, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by dsimp [q]; positivity)]

/-- The strict horizontal Gaussian coefficients approach the selected center profiles in mass. -/
theorem eventually_horizontal_massBound {d : Data} {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) {m : ℕ} (hm : 0 < m) (o : Option ℤ) (a b R : ℝ)
    (hcenter : ∀ p : ℤ, -(p : ℝ) / (d.n * m) ∈ uIcc a b → o = some p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, MassBound a b R ε
      (fun s z ↦ coeff m (gaussianHorizontal d H (s,t)) z - singleCenterProfile d h m o t s z) := by
  filter_upwards [eventually_horizontal_substitution_massBound hH hm a b R (show 0 < ε/2 by positivity),
    eventually_unprimedHorizontal_massBound hH hm o a b R hcenter (show 0 < ε/2 by positivity)]
    with t ht₁ ht₂
  rw [← add_halves ε]
  convert ht₁.add ht₂ using 1
  funext s z
  ring

end FormalNeighborhoods
