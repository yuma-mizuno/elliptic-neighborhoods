module

public import EllipticNeighborhoods.Projection.WallResidue
public import EllipticNeighborhoods.Hamilton.Family
public import EllipticNeighborhoods.Formal.Substitution
public import EllipticNeighborhoods.Geometry.LogPair
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Hamiltonian transport of the numerator of a Laurent series with a fixed pole bound. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set MeasureTheory Series
open scoped Topology Interval

/-- The factor left after dividing the transported normal coordinate by the normal variable.
The leading coefficient is one for Hamiltonian transports. -/
def poleDenominator (D : entireSeries →ₐ[ℂ] entireSeries) : Series :=
  1 + X * tail (tail (D entireNormal).val)

theorem constantCoeff_poleDenominator (D : entireSeries →ₐ[ℂ] entireSeries) :
    constantCoeff (poleDenominator D) = 1 := by simp [poleDenominator]

theorem poleDenominator_eq_tail (D : entireSeries →ₐ[ℂ] entireSeries)
    (hD : coeff 1 (D entireNormal).val = 1) : poleDenominator D = tail (D entireNormal).val := by
  ext j z
  cases j with
  | zero => simp [poleDenominator,coeff_tail,hD]
  | succ j => simp [poleDenominator,coeff_tail]

/-- The numerator transported with pole bound m, with the new normal unit divided out. -/
def poleImage (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) : Series :=
  invOfUnit (poleDenominator D) 1 ^ m * (D F).val

theorem poleDenominator_mul_poleImage (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) :
    poleDenominator D ^ m * poleImage m D F = (D F).val := by
  rw [poleImage, ← mul_assoc, ← mul_pow, mul_invOfUnit _ 1 (constantCoeff_poleDenominator D), one_pow, one_mul]

theorem tail_mul_poleImage (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries)
    (hD : coeff 1 (D entireNormal).val = 1) :
    tail (D entireNormal).val ^ m * poleImage m D F = (D F).val := by
  rw [← poleDenominator_eq_tail D hD, poleDenominator_mul_poleImage]

private def finiteInverse (n : ℕ) (R : Series) : Series :=
  ∑ j ∈ Finset.range n, (1-R)^j

private theorem invOfUnit_eqBelow_finiteInverse (R : Series) (hR : constantCoeff R = 1) (n : ℕ) :
    EqBelow n (invOfUnit R 1) (finiteInverse n R) := by
  have he : finiteInverse n R * R = 1 - (1 - R)^n := by
    simpa only [finiteInverse, sub_sub_cancel] using geom_sum_mul_neg (1-R) n
  have hf : invOfUnit R 1 - finiteInverse n R = (1-R)^n * invOfUnit R 1 := by
    have hu := mul_invOfUnit R 1 hR
    calc
      _ = invOfUnit R 1 - (finiteInverse n R * R) * invOfUnit R 1 := by
        rw [mul_assoc, hu, mul_one]
      _ = _ := by rw [he]; ring
  have h₀ : EqBelow 1 (1-R) 0 :=
    (eqBelow_one_iff _ _).mpr (by simp [coeff_zero_eq_constantCoeff_apply,hR])
  have hp (k : ℕ) : EqBelow k ((1-R)^k) 0 := by
    induction k with
    | zero => exact eqBelow_zero _ _
    | succ k ih => simpa only [pow_succ, Nat.succ_eq_add_one] using order_mul ih h₀
  intro j hj
  apply sub_eq_zero.mp
  rw [← map_sub, hf]
  have hh := (hp n).mul (EqBelow.refl (k := n) (invOfUnit R 1)) j hj
  simpa only [zero_mul, map_zero] using hh

private theorem poleImage_eqBelow (n m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) :
    EqBelow n (poleImage m D F) (finiteInverse n (poleDenominator D) ^ m * (D F).val) :=
  ((invOfUnit_eqBelow_finiteInverse _ (constantCoeff_poleDenominator D) n).pow m).mul (EqBelow.refl _)

private structure PoleRegular (F : ℝ → Series) : Prop where
  continuous : ∀ j, Continuous (fun q : ℝ × ℂ ↦ coeff j (F q.1) q.2)
  entire : ∀ t, Entire (F t)
  periodic : ∀ t, PeriodicSeries (F t)
  timeDiff : ∀ j t z, DifferentiableAt ℝ (fun r : ℝ ↦ coeff j (F r) z) t

namespace PoleRegular

private theorem const {F : Series} (h : Entire F) (hp : PeriodicSeries F) :
    PoleRegular (fun _ ↦ F) :=
  ⟨fun j ↦ (continuous_iff_continuousAt.mpr fun z ↦ (h j z).continuousAt).comp continuous_snd,
    fun _ ↦ h,fun _ ↦ hp,fun _ _ _ ↦ differentiableAt_const _⟩

private theorem zero : PoleRegular (fun _ ↦ 0) := const Entire.zero (by simp [PeriodicSeries])

private theorem one : PoleRegular (fun _ ↦ 1) :=
  const (entireSeries.one_mem) (by intro j z; cases j <;> simp)

private theorem X : PoleRegular (fun _ ↦ X) :=
  const entire_X (by intro j z; simp only [coeff_X]; split_ifs <;> rfl)

private theorem tail {F : ℝ → Series} (h : PoleRegular F) :
    PoleRegular (fun t ↦ Series.tail (F t)) := by
  refine ⟨fun j ↦ ?_,fun t j z ↦ ?_,fun t j z ↦ ?_,fun j t z ↦ ?_⟩
  · simpa only [coeff_tail] using h.continuous (j+1)
  · simpa only [coeff_tail] using h.entire t (j+1) z
  · simpa only [coeff_tail] using h.periodic t (j+1) z
  · simpa only [coeff_tail] using h.timeDiff (j+1) t z

private theorem add {F G : ℝ → Series} (hf : PoleRegular F) (hg : PoleRegular G) :
    PoleRegular (fun t ↦ F t + G t) := by
  refine ⟨fun j ↦ ?_,fun t ↦ (hf.entire t).add (hg.entire t),fun t j z ↦ ?_,fun j t z ↦ ?_⟩
  · simp only [map_add, Pi.add_apply]
    exact (hf.continuous j).add (hg.continuous j)
  · simp only [map_add, Pi.add_apply, hf.periodic t j z, hg.periodic t j z]
  · simp only [map_add, Pi.add_apply]
    exact (hf.timeDiff j t z).add (hg.timeDiff j t z)

private theorem neg {F : ℝ → Series} (h : PoleRegular F) : PoleRegular (fun t ↦ -F t) := by
  refine ⟨fun j ↦ ?_,fun t ↦ (h.entire t).neg,fun t j z ↦ ?_,fun j t z ↦ ?_⟩
  · simp only [map_neg, Pi.neg_apply]
    exact (h.continuous j).neg
  · simp only [map_neg, Pi.neg_apply, h.periodic t j z]
  · simp only [map_neg, Pi.neg_apply]
    exact (h.timeDiff j t z).neg

private theorem mul {F G : ℝ → Series} (hf : PoleRegular F) (hg : PoleRegular G) :
    PoleRegular (fun t ↦ F t * G t) := by
  refine ⟨fun j ↦ ?_,fun t ↦ (hf.entire t).mul (hg.entire t),fun t j z ↦ ?_,fun j t z ↦ ?_⟩
  · simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
    exact continuous_finsetSum _ (fun k _ ↦ (hf.continuous k.1).mul (hg.continuous k.2))
  · simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply, hf.periodic t _ z, hg.periodic t _ z]
  · simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
    exact DifferentiableAt.fun_sum (fun k _ ↦ (hf.timeDiff k.1 t z).mul (hg.timeDiff k.2 t z))

private theorem pow {F : ℝ → Series} (h : PoleRegular F) (n : ℕ) :
    PoleRegular (fun t ↦ F t ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem finiteInverse {R : ℝ → Series} (h : PoleRegular R) (n : ℕ) :
    PoleRegular (fun t ↦ EllipticNeighborhoods.finiteInverse n (R t)) := by
  induction n with
  | zero => simpa only [EllipticNeighborhoods.finiteInverse, Finset.range_zero, Finset.sum_empty] using zero
  | succ n ih =>
    simp only [EllipticNeighborhoods.finiteInverse, Finset.sum_range_succ]
    have hn := (one.add h.neg).pow n
    simpa only [EllipticNeighborhoods.finiteInverse, sub_eq_add_neg] using ih.add hn

private theorem transport (d : Data) (B : HamiltonPath) (a : ℝ) (F : entireSeries)
    (hB : ∀ t, PeriodicSeries (B.field t)) (hF : PeriodicSeries F.val) :
    PoleRegular (fun t ↦ (transport B a t F).val) := by
  refine ⟨transport_continuous B a F,(fun t ↦ (EllipticNeighborhoods.transport B a t F).property),?_ ,?_⟩
  · intro t
    exact (PeriodicSeries.deck_iff (d := d)).mpr (transport_deck_int d 1 B
      (fun r ↦ PeriodicSeries.deck_iff.mp (hB r)) a t F F (PeriodicSeries.deck_iff.mp hF))
  · intro j t z
    exact ((transport_solves B a F).equation j t z).differentiableAt

private theorem poleImage_transport (d : Data) (B : HamiltonPath) (a : ℝ) (F : entireSeries)
    (hB : ∀ t, PeriodicSeries (B.field t)) (hF : PeriodicSeries F.val) (m : ℕ) :
    PoleRegular (fun t ↦ poleImage m (transportAlgEquiv B a t).toAlgHom F) := by
  let D := fun t ↦ (transportAlgEquiv B a t).toAlgHom
  have hN : PoleRegular (fun t ↦ (D t entireNormal).val) := by
    simpa only [D, AlgEquiv.toAlgHom_apply, transportAlgEquiv_apply] using
      transport d B a entireNormal hB (by intro j z; simp only [entireNormal,coeff_X]; split_ifs <;> rfl)
  have hOut : PoleRegular (fun t ↦ (D t F).val) := by
    simpa only [D, AlgEquiv.toAlgHom_apply, transportAlgEquiv_apply] using transport d B a F hB hF
  have hR : PoleRegular (fun t ↦ poleDenominator (D t)) := one.add (X.mul hN.tail.tail)
  have he (j : ℕ) (t : ℝ) := poleImage_eqBelow (j+1) m (D t) F j (Nat.lt_succ_self j)
  have hp (j : ℕ) := ((hR.finiteInverse (j+1)).pow m).mul hOut
  refine ⟨fun j ↦ ?_, fun t j z ↦ ?_, fun t j z ↦ ?_, fun j t z ↦ ?_⟩
  · change Continuous (fun q : ℝ × ℂ ↦ coeff j (poleImage m (D q.1) F) q.2)
    simp_rw [he j]
    exact (hp j).continuous j
  · rw [he j]
    exact (hp j).entire t j z
  · rw [he j]
    exact (hp j).periodic t j z
  · change DifferentiableAt ℝ (fun r : ℝ ↦ coeff j (poleImage m (D r) F) z) t
    simp_rw [he j]
    exact (hp j).timeDiff j t z

end PoleRegular

theorem entire_poleImage_transport (d : Data) (B : HamiltonPath) (a t : ℝ) (F : entireSeries)
    (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m : ℕ) :
    Entire (poleImage m (transportAlgEquiv B a t).toAlgHom F) :=
  (PoleRegular.poleImage_transport d B a F hB hF m).entire t

theorem periodic_poleImage_transport (d : Data) (B : HamiltonPath) (a t : ℝ) (F : entireSeries)
    (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m : ℕ) :
    PeriodicSeries (poleImage m (transportAlgEquiv B a t).toAlgHom F) :=
  (PoleRegular.poleImage_transport d B a F hB hF m).periodic t

theorem continuous_poleImage_transport (d : Data) (B : HamiltonPath) (a : ℝ) (F : entireSeries)
    (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m j : ℕ) :
    Continuous (fun q : ℝ × ℂ ↦ coeff j (poleImage m (transportAlgEquiv B a q.1).toAlgHom F) q.2) :=
  (PoleRegular.poleImage_transport d B a F hB hF m).continuous j

private theorem bracket_mul_right {H F G : Series} (hH : Entire H) (hF : Entire F) (hG : Entire G) :
    bracket H (F*G) = bracket H F * G + F * bracket H G := by
  let h : entireSeries := ⟨H,hH⟩
  let f : entireSeries := ⟨F,hF⟩
  let g : entireSeries := ⟨G,hG⟩
  have he := congrArg Subtype.val ((hamiltonianDerivation h).leibniz f g)
  simpa only [hamiltonianDerivation_apply, Subalgebra.coe_add, Subalgebra.coe_mul, h, f, g,
    smul_eq_mul, add_comm, mul_comm] using he

private theorem bracket_pow_right {H F : Series} (hH : Entire H) (hF : Entire F) (m : ℕ) :
    bracket H (F^m) = m * F^(m-1) * bracket H F := by
  let h : entireSeries := ⟨H,hH⟩
  let f : entireSeries := ⟨F,hF⟩
  have he := congrArg Subtype.val ((hamiltonianDerivation h).leibniz_pow f m)
  have hnat : ((m : entireSeries).val) = (m : Series) := map_natCast entireSeries.val m
  simpa only [hamiltonianDerivation_apply, Subalgebra.coe_pow, Subalgebra.coe_smul, hnat, Subalgebra.coe_mul, h, f,
    smul_eq_mul, nsmul_eq_mul, mul_assoc] using he

private theorem bracket_X_mul {H R : Series} (hH : Entire H) (hR : Entire R) :
    bracket H (X*R) =
      X * (bracket H R - C (fun _ ↦ kappa⁻¹) * dz H * R) := by
  have he : euler (X : Series) = X := by simp [euler]
  have hd : dz (X : Series) = 0 := by
    ext j z
    rw [coeff_dz, coeff_X]
    split_ifs <;> simp
  rw [bracket_mul_right hH entire_X hR]
  nth_rw 1 [bracket]
  rw [he, hd]
  ring

private theorem transport_normal_coeffs (B : HamiltonPath) (a t : ℝ) :
    coeff 0 (transport B a t entireNormal).val = 0 ∧
      coeff 1 (transport B a t entireNormal).val = 1 := by
  have h : EqBelow 1 entireNormal.val 0 := fun j hj ↦ by
    rw [show j = 0 by omega]
    simp [entireNormal]
  have hh := transport_order B a t entireNormal h
  exact ⟨(hh 0 (by decide)).trans (by simp [entireNormal]),
    (hh 1 (by decide)).trans (by simp [entireNormal])⟩

private theorem transport_normal_eq_X_mul (B : HamiltonPath) (a t : ℝ) :
    (transport B a t entireNormal).val = X * poleDenominator (transportAlgEquiv B a t).toAlgHom := by
  have hh := transport_normal_coeffs B a t
  rw [poleDenominator_eq_tail _ (by simpa only [AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply] using hh.2),
    AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply]
  ext j z
  cases j with
  | zero => simp [hh.1]
  | succ k => simp [coeff_tail]

private theorem poleDenominator_transport_hasDerivAt (d : Data) (B : HamiltonPath) (a t : ℝ)
    (hB : ∀ s, PeriodicSeries (B.field s)) (j : ℕ) (z : ℂ) :
    let R := fun s ↦ poleDenominator (transportAlgEquiv B a s).toAlgHom
    HasDerivAt (fun s : ℝ ↦ coeff j (R s) z)
      (coeff (R := ℂ → ℂ) j (bracket (B.field t) (R t) - C (fun _ : ℂ ↦ kappa⁻¹) * dz (B.field t) * R t) z) t := by
  intro R
  have hn : PoleRegular (fun s ↦ (transport B a s entireNormal).val) :=
    PoleRegular.transport d B a entireNormal hB (by intro j z; simp only [entireNormal,coeff_X]; split_ifs <;> rfl)
  have he : R = fun s ↦ tail (transport B a s entireNormal).val := by
    funext s
    dsimp only [R]
    rw [poleDenominator_eq_tail]
    · rw [AlgEquiv.toAlgHom_apply, transportAlgEquiv_apply]
    · rw [AlgEquiv.toAlgHom_apply, transportAlgEquiv_apply, (transport_normal_coeffs B a s).2]
  have hR : Entire (R t) := he ▸ hn.tail.entire t
  have hd := (transport_solves B a entireNormal).equation (j+1) t z
  have hh := transport_normal_eq_X_mul B a t
  rw [hh, bracket_X_mul (B.entire t) hR, coeff_succ_X_mul] at hd
  simpa only [he, coeff_tail] using hd

/-- The transported numerator solves the pole-order Hamiltonian equation. -/
theorem hasDerivAt_poleImage_transport (d : Data) (B : HamiltonPath) (a t : ℝ)
    (F : entireSeries) (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m j : ℕ) (z : ℂ) :
    let P := fun s ↦ poleImage m (transportAlgEquiv B a s).toAlgHom F
    HasDerivAt (fun s : ℝ ↦ coeff j (P s) z) (coeff j (poleBracket m (B.field t) (P t)) z) t := by
  intro P
  let R := fun s ↦ poleDenominator (transportAlgEquiv B a s).toAlgHom
  let H := B.field t
  let D := fun s ↦ evaluateSeries z (R s)
  let N := fun s ↦ evaluateSeries z (P s)
  let K := evaluateSeries z (bracket H (R t))
  let C₀ := C (fun _ : ℂ ↦ kappa⁻¹) * dz H
  let C₁ := evaluateSeries z C₀
  let Dr := K - C₁ * D t
  let Nr := seriesDeriv N t
  have hD : HasSeriesDerivAt D Dr t := by
    have hh := fun j ↦ poleDenominator_transport_hasDerivAt d B a t hB j z
    intro k
    simp only [D,coeff_evaluateSeries]
    change HasDerivAt (fun s : ℝ ↦ coeff k (R s) z) _ t
    have he : Dr = evaluateSeries z (bracket H (R t) - C₀ * R t) := by
      simp only [Dr,K,C₁,D,map_sub,map_mul]
    rw [he, coeff_evaluateSeries]
    exact hh k
  have hp := PoleRegular.poleImage_transport d B a F hB hF m
  have hN : HasSeriesDerivAt N Nr t :=
    HasSeriesDerivAt.of_differentiable (fun k ↦ by simpa only [N,coeff_evaluateSeries] using hp.timeDiff k t z)
  have hd := (hD.pow m).mul hN
  have he (r : ℝ) : D r ^ m * N r = evaluateSeries z (transport B a r F).val := by
    simp only [D,N,← map_pow,← map_mul,R,P,poleDenominator_mul_poleImage,
      AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply]
  have hd' := hd.congr_of_eventuallyEq (Eventually.of_forall (fun r ↦ (he r).symm))
  have hTr : HasSeriesDerivAt (fun r ↦ evaluateSeries z (transport B a r F).val)
      (evaluateSeries z (bracket H (transport B a t F).val)) t := by
    intro k
    simp only [coeff_evaluateSeries]
    exact (transport_solves B a F).equation k t z
  have hUniq := hd'.seriesDeriv_eq.symm.trans hTr.seriesDeriv_eq
  change (m : ℂ⟦X⟧) * D t ^ (m-1) * Dr * N t + D t ^ m * Nr =
    evaluateSeries z (bracket H (transport B a t F).val) at hUniq
  have eR : Entire (R t) := by
    have hh := PoleRegular.transport d B a entireNormal hB (by intro j z; simp only [entireNormal,coeff_X]; split_ifs <;> rfl)
    dsimp only [R]
    rw [poleDenominator_eq_tail _ (by simpa only [AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply] using
      (transport_normal_coeffs B a t).2),AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply]
    exact hh.tail.entire t
  have eH := B.entire t
  have eP := hp.entire t
  have he' : R t ^ m * P t = (transport B a t F).val := by
    simpa only [R,P,AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply] using
      poleDenominator_mul_poleImage m (transportAlgEquiv B a t).toAlgHom F
  rw [← he', bracket_mul_right eH (entireSeries.pow_mem eR m) eP,
    bracket_pow_right eH eR m] at hUniq
  simp only [map_add,map_mul,map_pow,map_natCast] at hUniq
  have hc : IsUnit (D t) := by
    change IsUnit (evaluateSeries z (R t))
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evaluateSeries,
      coeff_zero_eq_constantCoeff_apply]
    dsimp only [R]
    rw [constantCoeff_poleDenominator]
    simp
  have hx : (m : ℂ⟦X⟧) * D t ^ (m-1) * D t = (m : ℂ⟦X⟧) * D t ^ m := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,pow_succ,mul_assoc]
  have hEq : Nr = evaluateSeries z (poleBracket m H (P t)) := by
    apply (hc.pow m).mul_right_inj.mp
    have hc₁ : C (fun _ : ℂ ↦ kappa⁻¹ * (m : ℂ)) = (m : Series) * C (fun _ ↦ kappa⁻¹) := by
      have hh : (fun _ : ℂ ↦ kappa⁻¹ * (m : ℂ)) = (m : ℂ → ℂ) * (fun _ ↦ kappa⁻¹) := by
        funext z
        simp only [Pi.mul_apply, Pi.natCast_apply, mul_comm]
      rw [hh,map_mul,map_natCast]
    have hpole : poleBracket m H (P t) = bracket H (P t) + (m : Series) * C₀ * P t := by
      rw [poleBracket,hc₁]
      dsimp only [C₀]
      ring
    rw [hpole]
    simp only [map_add,map_mul,map_natCast]
    change D t ^ m * Nr = D t ^ m * (evaluateSeries z (bracket H (P t)) + (m : ℂ⟦X⟧) * C₁ * N t)
    dsimp only [Dr] at hUniq
    change (m : ℂ⟦X⟧) * D t^(m-1) * (K - C₁*D t) * N t + D t^m * Nr =
      (m : ℂ⟦X⟧) * D t^(m-1) * K * N t + D t^m * evaluateSeries z (bracket H (P t)) at hUniq
    linear_combination hUniq + C₁ * N t * hx
  have hj := hN j
  rw [hEq,coeff_evaluateSeries] at hj
  simpa only [N,coeff_evaluateSeries] using hj

/-- For jointly continuous families of entire series, the coefficients of the
pole bracket also depend jointly continuously on time and the base point. -/
theorem continuous_poleBracket_family {H F : ℝ → Series} (m : ℕ)
    (hH : ∀ t, Entire (H t)) (hF : ∀ t, Entire (F t))
    (cH : ∀ j, Continuous (fun q : ℝ × ℂ ↦ coeff j (H q.1) q.2))
    (cF : ∀ j, Continuous (fun q : ℝ × ℂ ↦ coeff j (F q.1) q.2)) (j : ℕ) :
    Continuous (fun q : ℝ × ℂ ↦ coeff j (poleBracket m (H q.1) (F q.1)) q.2) := by
  have cZdH (k : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff k (dz (H q.1)) q.2) := by
    have hh := continuous_deriv_family (cH k) (fun t z ↦ (hH t k z).differentiableAt)
    simpa only [coeff_dz] using hh
  have cZdF (k : ℕ) : Continuous (fun q : ℝ × ℂ ↦ coeff k (dz (F q.1)) q.2) := by
    have hh := continuous_deriv_family (cF k) (fun t z ↦ (hF t k z).differentiableAt)
    simpa only [coeff_dz] using hh
  have c1 : Continuous (fun q : ℝ × ℂ ↦ coeff j (euler (H q.1) * dz (F q.1)) q.2) := by
    simp only [coeff_mul, coeff_euler, Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply]
    exact continuous_finsetSum _ (fun k _ ↦ (continuous_const.mul (cH k.1)).mul (cZdF k.2))
  have c2 : Continuous (fun q : ℝ × ℂ ↦ coeff j (dz (H q.1) * euler (F q.1)) q.2) := by
    simp only [coeff_mul, coeff_euler, Finset.sum_apply, Pi.mul_apply, Pi.natCast_apply]
    exact continuous_finsetSum _ (fun k _ ↦ (cZdH k.1).mul (continuous_const.mul (cF k.2)))
  have c3 : Continuous (fun q : ℝ × ℂ ↦ coeff j (dz (H q.1) * F q.1) q.2) := by
    simp only [coeff_mul, Finset.sum_apply, Pi.mul_apply]
    exact continuous_finsetSum _ (fun k _ ↦ (cZdH k.1).mul (cF k.2))
  have hpol (s : ℝ) : poleBracket m (H s) (F s) =
      bracket (H s) (F s) + C (fun _ ↦ kappa⁻¹ * (m : ℂ)) * (dz (H s) * F s) := by
    rw [poleBracket,mul_assoc]
  simp only [hpol, bracket, map_add, coeff_C_mul, map_sub, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  exact ((c1.sub c2).const_mul _).add (c3.const_mul _)

theorem continuous_poleBracket_transport (d : Data) (B : HamiltonPath) (a : ℝ) (F : entireSeries)
    (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m j : ℕ) :
    Continuous (fun q : ℝ × ℂ ↦ coeff j
      (poleBracket m (B.field q.1) (poleImage m (transportAlgEquiv B a q.1).toAlgHom F)) q.2) :=
  continuous_poleBracket_family m B.entire (fun t ↦ entire_poleImage_transport d B a t F hB hF m)
    B.continuous (continuous_poleImage_transport d B a F hB hF m) j

/-- Differentiate a fixed interval integral in a real parameter when both the
integrand and its time derivative are jointly continuous. -/
theorem hasDerivAt_integral_real_of_continuous_time {F G : ℝ × ℝ → ℂ}
    (cF : Continuous F) (cG : Continuous G)
    (hG : ∀ t r, HasDerivAt (fun t ↦ F (t,r)) (G (t,r)) t) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ r in a..b, F (s,r)) (∫ r in a..b, G (t,r)) t := by
  let L : (ℝ × ℝ) → ℝ →L[ℝ] ℂ := fun q ↦ ContinuousLinearMap.toSpanSingleton ℝ (G q)
  have hc : Continuous L := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℂ).continuous.comp cG
  have he (q : ℝ × ℝ) : fderiv ℝ (fun t ↦ F (t,q.2)) q.1 = L q :=
    (hG q.1 q.2).hasFDerivAt.fderiv
  have hL : Continuous (fun q : ℝ × ℝ ↦ fderiv ℝ (fun t ↦ F (t,q.2)) q.1) := by
    simp_rw [he]
    exact hc
  have h := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (f := fun t r ↦ F (t,r)) (x₀ := t) (u := univ) (Filter.univ_mem) (a := a) (b := b) (μ := volume)
    cF.continuousOn (fun r _ ↦ fun s _ ↦ (hG s r).differentiableAt.differentiableWithinAt) hL.continuousOn
  refine h.hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · change (∫ r in a..b, fderiv ℝ (fun s ↦ F (s,r)) t 1) = _
    simp only [he (t,_), L, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  · exact (hL.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem poleImage_transport_refl (B : HamiltonPath) (a : ℝ) (F : entireSeries) (m : ℕ) :
    poleImage m (transportAlgEquiv B a a).toAlgHom F = F.val := by
  have he : tail (X : Series) = 1 := by
    ext j z
    cases j with
    | zero => simp [coeff_tail]
    | succ k => simp [coeff_tail,coeff_X]
  have hN : (((transportAlgEquiv B a a).toAlgHom) entireNormal).val = (X : Series) := by
    rw [AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply,transport_refl]
    rfl
  have hD : poleDenominator (transportAlgEquiv B a a).toAlgHom = 1 := by
    have hc : coeff 1 ((transportAlgEquiv B a a).toAlgHom entireNormal).val = 1 := by rw [hN]; simp
    rw [poleDenominator_eq_tail _ hc, hN, he]
  have h := poleDenominator_mul_poleImage m (transportAlgEquiv B a a).toAlgHom F
  rwa [hD, one_pow, one_mul, AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply,transport_refl] at h

/-- The horizontal Laurent constant term is preserved by finite-time Hamiltonian
transport with a fixed pole bound. -/
theorem transverseCT_poleImage_transport (d : Data) (B : HamiltonPath) (a t : ℝ)
    (F : entireSeries) (hB : ∀ s, PeriodicSeries (B.field s)) (hF : PeriodicSeries F.val) (m : ℕ) :
    transverseCT m (poleImage m (transportAlgEquiv B a t).toAlgHom F) = transverseCT m F.val := by
  let P := fun s ↦ poleImage m (transportAlgEquiv B a s).toAlgHom F
  let f := fun s ↦ transverseCT m (P s)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have cF := (continuous_poleImage_transport d B a F hB hF m m).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))
    have cG := (continuous_poleBracket_transport d B a F hB hF m m).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd))
    have hh := hasDerivAt_integral_real_of_continuous_time cF cG
      (fun s r ↦ hasDerivAt_poleImage_transport d B a s F hB hF m m (r : ℂ)) 0 1 s
    change HasDerivAt f (transverseCT m (poleBracket m (B.field s) (P s))) s at hh
    rwa [transverseCT_poleBracket m (B.entire s) (entire_poleImage_transport d B a s F hB hF m)
      (hB s) (periodic_poleImage_transport d B a s F hB hF m)] at hh
  have e := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t a
  change f t = _
  rw [e]
  exact congrArg (transverseCT m) (poleImage_transport_refl B a F m)

private structure LocalSeriesLimit (F : ℝ → Series) (G : Series) : Prop where
  locally : ∀ j, TendstoLocallyUniformlyOn (fun t ↦ coeff j (F t)) (coeff j G) atTop univ
  entire : Entire G

namespace LocalSeriesLimit

private theorem const (G : Series) (hG : Entire G) : LocalSeriesLimit (fun _ ↦ G) G := by
  refine ⟨fun j ↦ TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_, hG⟩
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε

private theorem add {F G : ℝ → Series} {f g : Series}
    (hF : LocalSeriesLimit F f) (hG : LocalSeriesLimit G g) :
    LocalSeriesLimit (fun t ↦ F t + G t) (f + g) :=
  ⟨fun j ↦ by simpa only [map_add, Pi.add_def] using (hF.locally j).add (hG.locally j),
    hF.entire.add hG.entire⟩

private theorem neg {F : ℝ → Series} {f : Series} (hF : LocalSeriesLimit F f) :
    LocalSeriesLimit (fun t ↦ -F t) (-f) :=
  ⟨fun j ↦ by simpa only [map_neg, Pi.neg_def] using (hF.locally j).neg, hF.entire.neg⟩

private theorem sum {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℂ → ℂ) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ I, TendstoLocallyUniformlyOn (F i) (f i) atTop univ) :
    TendstoLocallyUniformlyOn (fun t ↦ ∑ i ∈ I, F i t) (∑ i ∈ I, f i) atTop univ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  | @insert j I hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem mul {F G : ℝ → Series} {f g : Series}
    (hF : LocalSeriesLimit F f) (hG : LocalSeriesLimit G g) :
    LocalSeriesLimit (fun t ↦ F t * G t) (f * g) := by
  refine ⟨fun j ↦ ?_, hF.entire.mul hG.entire⟩
  simp only [coeff_mul]
  apply sum
  intro k hk
  exact (hF.locally k.1).mul₀ (hG.locally k.2)
    ((continuous_iff_continuousAt.mpr fun z ↦ (hF.entire k.1 z).continuousAt).continuousOn)
    ((continuous_iff_continuousAt.mpr fun z ↦ (hG.entire k.2 z).continuousAt).continuousOn)

private theorem pow {F : ℝ → Series} {f : Series} (hF : LocalSeriesLimit F f) (n : ℕ) :
    LocalSeriesLimit (fun t ↦ F t ^ n) (f ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const (1 : Series) entireSeries.one_mem
  | succ n ih => simpa only [pow_succ] using ih.mul hF

private theorem tail {F : ℝ → Series} {f : Series} (hF : LocalSeriesLimit F f) :
    LocalSeriesLimit (fun t ↦ Series.tail (F t)) (Series.tail f) :=
  ⟨fun j ↦ by simpa only [coeff_tail] using hF.locally (j+1), fun j z ↦ by
    simpa only [coeff_tail] using hF.entire (j+1) z⟩

private theorem finiteInverse {R : ℝ → Series} {r : Series} (hR : LocalSeriesLimit R r) (n : ℕ) :
    LocalSeriesLimit (fun t ↦ EllipticNeighborhoods.finiteInverse n (R t)) (EllipticNeighborhoods.finiteInverse n r) := by
  induction n with
  | zero =>
    simpa only [EllipticNeighborhoods.finiteInverse, Finset.range_zero, Finset.sum_empty] using const 0 Entire.zero
  | succ n ih =>
    have h := ((const (1 : Series) entireSeries.one_mem).add hR.neg).pow n
    simpa only [EllipticNeighborhoods.finiteInverse, Finset.sum_range_succ, sub_eq_add_neg] using ih.add h

end LocalSeriesLimit

/-- The numerators of the vertical transports converge compactly in every transverse degree. -/
theorem poleImage_vertical_locally {B : HamiltonPath} (h : B.SmallTail) (y : ℝ) (F : entireSeries)
    (m j : ℕ) :
    TendstoLocallyUniformlyOn (fun t ↦ coeff j (poleImage m (transportAlgEquiv B t y).toAlgHom F))
      (coeff j (poleImage m (verticalHom h y) F)) atTop univ := by
  let D := fun t ↦ (transportAlgEquiv B t y).toAlgHom
  let L := verticalHom h y
  have hn : LocalSeriesLimit (fun t ↦ (D t entireNormal).val) (L entireNormal).val := by
    refine ⟨fun k ↦ ?_, (L entireNormal).property⟩
    change TendstoLocallyUniformlyOn (fun t ↦ coeff k ((D t) entireNormal).val)
      (coeff k (verticalLimit h y entireNormal).val) atTop univ
    simpa only [D,AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply] using
      (vertical_limit h y entireNormal k).locally le_rfl
  have hf : LocalSeriesLimit (fun t ↦ (D t F).val) (L F).val := by
    refine ⟨fun k ↦ ?_, (L F).property⟩
    change TendstoLocallyUniformlyOn (fun t ↦ coeff k ((D t) F).val)
      (coeff k (verticalLimit h y F).val) atTop univ
    simpa only [D,AlgEquiv.toAlgHom_apply,transportAlgEquiv_apply] using
      (vertical_limit h y F k).locally le_rfl
  have hr : LocalSeriesLimit (fun t ↦ poleDenominator (D t)) (poleDenominator L) :=
    (LocalSeriesLimit.const 1 entireSeries.one_mem).add ((LocalSeriesLimit.const X entire_X).mul hn.tail.tail)
  have he (t : ℝ) := poleImage_eqBelow (j+1) m (D t) F j (Nat.lt_succ_self j)
  have hL := poleImage_eqBelow (j+1) m L F j (Nat.lt_succ_self j)
  change TendstoLocallyUniformlyOn (fun t ↦ coeff j (poleImage m (D t) F))
    (coeff j (poleImage m L F)) atTop univ
  simp_rw [he, hL]
  exact (((hr.finiteInverse (j+1)).pow m).mul hf).locally j

/-- The limiting vertical transport also preserves the horizontal Laurent constant term. -/
theorem transverseCT_poleImage_vertical (d : Data) {B : HamiltonPath} (h : B.SmallTail)
    (y : ℝ) (F : entireSeries) (hB : ∀ s, PeriodicSeries (B.field s))
    (hF : PeriodicSeries F.val) (m : ℕ) :
    transverseCT m (poleImage m (verticalHom h y) F) = transverseCT m F.val := by
  have hl := (poleImage_vertical_locally h y F m m).comp (fun r : ℝ ↦ (r : ℂ))
    (mapsTo_univ _ (uIcc (0 : ℝ) 1)) Complex.continuous_ofReal.continuousOn
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_uIcc).mp hl
  have hc : ∀ᶠ t : ℝ in atTop, ContinuousOn
      (fun r : ℝ ↦ coeff m (poleImage m (transportAlgEquiv B t y).toAlgHom F) (r : ℂ)) (uIcc 0 1) :=
    Eventually.of_forall fun t ↦
      ((continuous_iff_continuousAt.mpr fun z ↦
        (entire_poleImage_transport d B t y F hB hF m m z).continuousAt).comp
          Complex.continuous_ofReal).continuousOn
  have he := hu.tendsto_intervalIntegral_of_continuousOn (μ := volume) hc
  change Tendsto (fun t ↦ transverseCT m (poleImage m (transportAlgEquiv B t y).toAlgHom F))
    atTop (𝓝 (transverseCT m (poleImage m (verticalHom h y) F))) at he
  simp_rw [transverseCT_poleImage_transport d B _ y F hB hF m] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

/-- Pole clearing preserves entire coefficient functions for an arbitrary endomorphism
of the algebra of entire series. -/
theorem entire_poleImage (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries) :
    Entire (poleImage m D F) := by
  have hTail {G : Series} (e : Entire G) : Entire (tail G) := fun j z ↦ by
    simpa only [coeff_tail] using e (j+1) z
  have hR : Entire (poleDenominator D) :=
    (show Entire 1 from entireSeries.one_mem).add (entire_X.mul (hTail (hTail (D entireNormal).property)))
  have hsub : Entire (1 - poleDenominator D) :=
    (show Entire 1 from entireSeries.one_mem).add hR.neg
  intro j z
  rw [poleImage_eqBelow (j+1) m D F j (Nat.lt_succ_self j)]
  have he (n : ℕ) : Entire (finiteInverse n (poleDenominator D)) := by
    induction n with
    | zero => simp only [finiteInverse, Finset.range_zero, Finset.sum_empty]; exact Entire.zero
    | succ n ih =>
      rw [finiteInverse, Finset.sum_range_succ]
      exact ih.add (entireSeries.pow_mem hsub n)
  exact ((entireSeries.pow_mem (he (j+1)) m).mul (D F).property) j z

/-- Composition of two positive-degree substitutions multiplies their normal units. -/
theorem poleDenominator_comp (D E : entireSeries →ₐ[ℂ] entireSeries)
    (hD₀ : coeff 0 (D entireNormal).val = 0) (hD₁ : coeff 1 (D entireNormal).val = 1)
    (hE₀ : coeff 0 (E entireNormal).val = 0) (hE₁ : coeff 1 (E entireNormal).val = 1)
    (hDE₁ : coeff 1 ((D.comp E) entireNormal).val = 1) :
    poleDenominator (D.comp E) =
      poleDenominator D * (D ⟨poleDenominator E,by
        have h := entire_poleImage 0 E 1
        rw [poleImage,pow_zero,one_mul,map_one] at h
        have htail {R : Series} (he : Entire R) : Entire (tail R) := fun j z ↦ by
          simpa only [coeff_tail] using he (j+1) z
        exact (show Entire 1 from entireSeries.one_mem).add
          (entire_X.mul (htail (htail (E entireNormal).property)))⟩).val := by
  have eN (A : entireSeries →ₐ[ℂ] entireSeries) (h : coeff 0 (A entireNormal).val = 0) :
      (A entireNormal).val = X * tail (A entireNormal).val := by
    ext j z
    cases j with
    | zero => simp [h]
    | succ k => simp [coeff_tail]
  let R : entireSeries := ⟨poleDenominator E,by
    have htail {R : Series} (he : Entire R) : Entire (tail R) := fun j z ↦ by
      simpa only [coeff_tail] using he (j+1) z
    exact (show Entire 1 from entireSeries.one_mem).add
      (entire_X.mul (htail (htail (E entireNormal).property)))⟩
  have hE : E entireNormal = entireNormal * R := Subtype.ext (by
    rw [eN E hE₀, ← poleDenominator_eq_tail E hE₁]; rfl)
  have hc : ((D.comp E) entireNormal).val = X * (poleDenominator D * (D R).val) := by
    change (D (E entireNormal)).val = _
    rw [hE,map_mul,Subalgebra.coe_mul,eN D hD₀,← poleDenominator_eq_tail D hD₁,mul_assoc]
  have h₀ : coeff 0 ((D.comp E) entireNormal).val = 0 := by rw [hc]; simp
  rw [poleDenominator_eq_tail _ hDE₁]
  apply X_mul_cancel
  rw [← eN _ h₀,hc]

private theorem entire_poleDenominator (D : entireSeries →ₐ[ℂ] entireSeries) :
    Entire (poleDenominator D) := by
  have hTail {G : Series} (e : Entire G) : Entire (tail G) := fun j z ↦ by
    simpa only [coeff_tail] using e (j+1) z
  exact (show Entire 1 from entireSeries.one_mem).add
    (entire_X.mul (hTail (hTail (D entireNormal).property)))

theorem periodic_poleImage (m : ℕ) (D : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries)
    (hN : PeriodicSeries (D entireNormal).val) (hF : PeriodicSeries (D F).val) :
    PeriodicSeries (poleImage m D F) := by
  let R := poleDenominator D
  have hR : PoleRegular (fun _ ↦ R) := PoleRegular.one.add
    (PoleRegular.X.mul (PoleRegular.const (D entireNormal).property hN).tail.tail)
  have he (j : ℕ) := ((hR.finiteInverse (j+1)).pow m).mul (PoleRegular.const (D F).property hF)
  intro j z
  rw [poleImage_eqBelow (j+1) m D F j (Nat.lt_succ_self j)]
  exact (he j).periodic 0 j z

/-- Two successive pole clearings agree with the clearing for the composed substitution. -/
theorem poleImage_comp (m : ℕ) (D E : entireSeries →ₐ[ℂ] entireSeries) (F : entireSeries)
    (hD₀ : coeff 0 (D entireNormal).val = 0) (hD₁ : coeff 1 (D entireNormal).val = 1)
    (hE₀ : coeff 0 (E entireNormal).val = 0) (hE₁ : coeff 1 (E entireNormal).val = 1)
    (hDE₁ : coeff 1 ((D.comp E) entireNormal).val = 1) :
    poleImage m D ⟨poleImage m E F,entire_poleImage m E F⟩ = poleImage m (D.comp E) F := by
  let R : entireSeries := ⟨poleDenominator E,entire_poleDenominator E⟩
  let P : entireSeries := ⟨poleImage m E F,entire_poleImage m E F⟩
  have he : R ^ m * P = E F := Subtype.ext (by
    simp only [Subalgebra.coe_mul,Subalgebra.coe_pow,R,P,poleDenominator_mul_poleImage])
  have hd := congrArg (fun G : entireSeries ↦ (D G).val) he
  simp only [map_mul,map_pow,Subalgebra.coe_mul,Subalgebra.coe_pow] at hd
  have hc : IsUnit (poleDenominator (D.comp E)) :=
    isUnit_iff_constantCoeff.mpr ((constantCoeff_poleDenominator _).symm ▸ isUnit_one)
  change poleImage m D P = poleImage m (D.comp E) F
  apply (hc.pow m).mul_right_inj.mp
  rw [poleDenominator_mul_poleImage,poleDenominator_comp D E hD₀ hD₁ hE₀ hE₁ hDE₁]
  change (poleDenominator D * (D R).val)^m * poleImage m D P = _
  rw [mul_pow,mul_right_comm,poleDenominator_mul_poleImage]
  simpa only [mul_comm, AlgHom.comp_apply] using hd

end EllipticNeighborhoods
