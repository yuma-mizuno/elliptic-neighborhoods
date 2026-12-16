module

public import FormalNeighborhoods.Analytic.Rees.Uniqueness
public import FormalNeighborhoods.Deformation.Complement

/-!
# Separation of deformation parameters by wall jets

If two walls agree through a given height, their parameters of at most that weight agree. A first difference in an equation would otherwise give a nonzero variation in the corresponding Jacobian cokernel.
-/

public section
noncomputable section

namespace FormalNeighborhoods.Deformation
open PowerSeries WallConstantTerm

variable {d : Data} {r k : ℕ} {h h' : Walls d} {μ : ℝ}

private theorem standard_prefix {m : ℕ} (he : ∀ j ≤ m, h j = h' j) :
    AgreeBelow (m+1) (standardChart h μ).Z (standardChart h' μ).Z ∧
    AgreeBelow (m+1) (standardChart h μ).R (standardChart h' μ).R := by
  let S := standardChart h μ
  let T := standardChart h' μ
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
  have hZ : AgreeBelow (m+1) S.Z T.Z := (standardChart_agree h hs).1.trans
    ((poleStandardStep_agree (fun i hi ↦ he i (Nat.lt_succ_iff.mp hi)) ss 0 Series.base).trans
      (standardChart_agree h' hs).1.symm)
  have hR : coeff 0 S.R = coeff 0 T.R := (standardChart_leading h μ).2.trans (standardChart_leading h' μ).2.symm
  exact ⟨hZ,ChartMap.normal_agree_of_base (u := 1) coeff_zero_one hZ hR
    (standardChart_regular h μ).1 (standardChart_regular h' μ).1 (standardChart_leading h μ).1
      (by rw [one_mul]; exact standardChart_logJac h μ) (by rw [one_mul]; exact standardChart_logJac h' μ)⟩

private theorem shiftedCoefficient_mem {l m : ℕ} {L L' : Series}
    (hL : IsPoleNumerator h μ l L) (hL' : IsPoleNumerator h' μ l L')
    (hW : ∀ j ≤ m, h j = h' j) (hEq : AgreeBelow m L' L) :
    coeff m L' - coeff m L ∈ ThetaCone.shiftedPiece d m l := by
  let S := standardChart h μ
  let T := standardChart h' μ
  let F := L' - L
  have hF : ∀ j < m, coeff j F = 0 := by
    intro j hj
    rw [map_sub,hEq j hj,sub_self]
  obtain ⟨hZ,hR⟩ := standard_prefix (μ := μ) hW
  have hS : AgreeBelow (m+1) (S.act L') (S.R ^ l * L') := by
    have he := ChartMap.act_agree_chart hZ hR L'
    rw [hL'.act_eq] at he
    exact he.trans ((hR.symm.pow l).mul (.refl _ _))
  have hAct : coeff m (S.act F) = coeff m (S.R ^ l * F) := by
    rw [S.act_sub hL'.1 hL.1,mul_sub,map_sub,map_sub,hL.act_eq,hS m (Nat.lt_succ_self _)]
  have hCoef (z : ℂ) : coeff m F (z+d.τ) * d.factor (0,1) z ^ m =
      coeff m F z * d.factor (0,1) z ^ l := by
    have he := congrFun hAct z
    change coeff m (Series.pull S.Z (X*S.R) F) z = _ at he
    rw [Series.coeff_pull_of_vanish (by simp) m (fun j hj ↦
      Filter.EventuallyEq.of_eq (hF j hj)), (standardChart_leading h μ).1,
      coeff_succ_X_mul 0, (standardChart_leading h μ).2, mul_comm (S.R ^ l),
      coeff_mul_at_order hF, coeff_zero_eq_constantCoeff_apply,map_pow, ← coeff_zero_eq_constantCoeff_apply,
      (standardChart_leading h μ).2, Pi.mul_apply, Pi.pow_apply] at he
    exact he
  have eF := hL'.1.sub hL.1
  have pF := hL'.2.1.sub hL.2.1
  change coeff m F ∈ ThetaCone.shiftedPiece d m l
  rw [ThetaCone.shiftedPiece]
  by_cases hm : m ≤ l
  · rw [ite_eq_left hm]
    have hh (z : ℂ) : coeff m F (z+d.τ) = d.factor (0,1) z ^ (l-m) * coeff m F z := by
      apply mul_right_cancel₀ (pow_ne_zero m (d.factor_nonzero _ _))
      rw [hCoef]
      rw [mul_comm _ (coeff m F z),mul_assoc, ← pow_add,Nat.sub_add_cancel hm]
    apply TauCeti.mem_thetaSections_iff.mpr
    refine ⟨fun z ↦ (eF m z).differentiableAt,fun z ↦ by simpa [F] using pF m z,fun z ↦ ?_⟩
    rw [hh]
    congr 1
    rw [Data.factor,TauCeti.thetaFactor_zero_one,← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right hm,Submodule.mem_bot]
    apply negative_theta_zero (d := d) (q := m-l) (by omega)
      (fun z ↦ (eF m z).differentiableAt) (pF m)
    intro z
    apply mul_right_cancel₀ (pow_ne_zero l (d.factor_nonzero _ _))
    rw [mul_comm _ (coeff m F (z+d.τ)),mul_assoc, ← pow_add,Nat.sub_add_cancel (by omega : l ≤ m)]
    exact (hCoef z).symm

private theorem eval_weighted_equation {D : ThetaCone d r k} (C : Complement D)
    (L : Fin r → Series) (t : Params d) (j : Fin k) :
    poleNumeratorEval L (weightedDeformationEquations weight D.R C.P t j) =
      MvPolynomial.aeval L (D.R j) +
        ∑ i, X ^ weight i *
          (algebraMap ℂ Series (t i) * MvPolynomial.aeval L (C.P i j)) := by
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) L
  change MvPolynomial.aeval F _ = _
  simp only [weightedDeformationEquations,map_add,map_sum,map_mul,map_pow,
    MvPolynomial.aeval_C,MvPolynomial.aeval_X,MvPolynomial.aeval_rename,F,Sum.elim_inl,
    Function.comp_def,Sum.elim_inr]
  exact congrArg (MvPolynomial.aeval L (D.R j) + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

private theorem coefficient_of_perturbation {D : ThetaCone d r k} (C : Complement D)
    {L L' : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    {m : ℕ} (hEq : ∀ i, AgreeBelow m (L' i) (L i))
    (t s : Params d) (hts : ∀ i, weight i < m → t i = s i) (j : Fin k) (i : ParameterIndex d) :
    coeff m (X ^ weight i * (algebraMap ℂ Series (s i) * MvPolynomial.aeval L' (C.P i j))) -
      coeff m (X ^ weight i * (algebraMap ℂ Series (t i) * MvPolynomial.aeval L (C.P i j))) =
        if weight i = m then (s i - t i) • MvPolynomial.aeval D.x (C.P i j) else 0 := by
  classical
  simp only [coeff_X_pow_mul']
  by_cases hm : weight i ≤ m
  · rw [ite_eq_left hm,ite_eq_left hm]
    rcases Nat.lt_or_eq_of_le hm with hlt | hEq'
    · rw [ite_eq_right hlt.ne,hts i hlt]
      exact sub_eq_zero.mpr (((AgreeBelow.refl m _).mul (polyEval_agree hEq _))
        (m-weight i) (by have := Nat.zero_lt_succ i.1.val; change 0 < weight i at this; omega))
    · rw [ite_eq_left hEq',hEq',Nat.sub_self,Series.coeff_zero_mul,Series.coeff_zero_mul,coeff_zero_polyEval,
        coeff_zero_polyEval,funext hL]
      have h₀ (i : Fin r) : coeff 0 (L' i) = D.x i :=
        (hEq i 0 (by rw [← hEq']; exact Nat.zero_lt_succ _)).trans (hL i)
      rw [funext h₀]
      simp only [PowerSeries.algebraMap_apply,coeff_zero_C,sub_smul]
      rfl
  · rw [ite_eq_right hm,ite_eq_right hm,ite_eq_right (by omega),sub_self]

private theorem top_relation {D : ThetaCone d r k} (C : Complement D)
    {L L' : Fin r → Series} (hL : ∀ i, coeff 0 (L i) = D.x i)
    (m : ℕ) (hm : 0 < m) (hEq : ∀ i, AgreeBelow m (L' i) (L i))
    (t s : Params d) (hts : ∀ i, weight i < m → t i = s i)
    (he : ∀ j, poleNumeratorEval L (weightedDeformationEquations weight D.R C.P t j) = 0)
    (he' : ∀ j, poleNumeratorEval L' (weightedDeformationEquations weight D.R C.P s j) = 0)
    (j : Fin k) :
    (∑ i, MvPolynomial.aeval D.x (MvPolynomial.pderiv i (D.R j)) * (coeff m (L' i) - coeff m (L i))) +
        ∑ i, (if weight i = m then (s i - t i) • MvPolynomial.aeval D.x (C.P i j) else 0) = 0 := by
  classical
  have hh : coeff m (poleNumeratorEval L' (weightedDeformationEquations weight D.R C.P s j)) -
      coeff m (poleNumeratorEval L (weightedDeformationEquations weight D.R C.P t j)) = 0 := by
    rw [he',he,sub_self]
  have h₀ (i : Fin r) : coeff 0 (L' i) = D.x i := (hEq i 0 hm).trans (hL i)
  rw [eval_weighted_equation C,eval_weighted_equation C,map_add,map_add,map_sum,map_sum,
    add_sub_add_comm,coeff_polyEval_sub hm hEq,funext h₀,← Finset.sum_sub_distrib] at hh
  simpa only [coefficient_of_perturbation C hL hEq t s hts] using hh

private theorem top_parameter_eq {D : ThetaCone d r k} (C : Complement D)
    {m : ℕ} (hm : 0 < m) (v : D.JacobianSource m) (t s : Params d)
    (hJ : ∀ j, (D.jacobian m v).val j +
        ∑ i, (if weight i = m then (s i-t i) • MvPolynomial.aeval D.x (C.P i j) else 0) = 0) :
    (∀ i, weight i = m → t i = s i) ∧ v = 0 := by
  classical
  by_cases h₆ : m ≤ 6
  · obtain ⟨j,rfl⟩ : ∃ j : Fin 6, j.val+1 = m := ⟨⟨m-1,by omega⟩,by dsimp; omega⟩
    let m' := j.val+1
    let delta (i : Fin (Module.finrank ℂ (PoissonQuotient d m'))) := s ⟨j,i⟩ - t ⟨j,i⟩
    let term (i : Fin (Module.finrank ℂ (PoissonQuotient d m'))) : D.JacobianTarget m' := C.vector ⟨j,i⟩
    let Z : D.JacobianTarget m' := ∑ i, delta i • term i
    have hZ (l : Fin k) : Z.val l = ∑ i, (if weight i = m' then
        (s i-t i) • MvPolynomial.aeval D.x (C.P i l) else 0) := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single j]
      · change (↑(∑ i, delta i • term i) : Fin k → ℂ → ℂ) l = _
        rw [Submodule.coe_sum,Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [Submodule.coe_smul,Pi.smul_apply,ite_eq_left (show weight ⟨j,i⟩ = m' from rfl)]
        exact congrArg (delta i • ·) (C.evaluated ⟨j,i⟩ l)
      · intro l _ hl
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right ?_
        intro he
        apply hl
        apply Fin.ext
        exact Nat.add_right_cancel he
      · simp
    have hZZ : D.jacobian m' v + Z = 0 := by
      apply Subtype.ext
      funext l
      change (D.jacobian m' v).val l + Z.val l = 0
      rw [hZ]
      exact hJ l
    have hRange : Z ∈ LinearMap.range (D.jacobian m') := by
      refine ⟨-v,?_⟩
      rw [map_neg,neg_eq_iff_add_eq_zero]
      exact hZZ
    have hDelta := C.coord_eq_zero_of_mem_range j hRange
    have hZero : Z = 0 := by
      change ∑ i, delta i • term i = 0
      rw [show delta = 0 from hDelta]
      simp
    refine ⟨?_,D.jacobian_injective m' hm ?_⟩
    · rintro ⟨i,l⟩ he
      have hi : i = j := Fin.ext (Nat.add_right_cancel he)
      subst i
      exact (sub_eq_zero.mp (congrFun hDelta l)).symm
    · rw [hZero,add_zero] at hZZ
      rwa [map_zero]
  · have hJ' (l : Fin k) : (D.jacobian m v).val l = 0 := by
      have he := hJ l
      have hwt (i : ParameterIndex d) : weight i ≠ m := by
        have hi := i.1.isLt
        unfold weight
        omega
      simpa only [hwt,ite_false,Finset.sum_const_zero,add_zero] using he
    refine ⟨fun i hi ↦ ?_,D.jacobian_injective m hm ?_⟩
    · have hwt := i.1.isLt
      unfold weight at hi
      omega
    · rw [map_zero]
      exact Subtype.ext (funext hJ')

/-- Agreement of the walls through height m determines the deformation parameters
through that height in a fixed Jacobian complement. -/
theorem Complement.parameter_separate {D : ThetaCone d r k} (C : Complement D)
    (t s : Params d) (P : PoleReesPresentation h μ D.w D.x
      (weightedDeformationEquations weight D.R C.P t))
    (Q : PoleReesPresentation h' μ D.w D.x
      (weightedDeformationEquations weight D.R C.P s))
    (hg : ∀ t j, (weightedDeformationEquations weight D.R C.P t j).IsWeightedHomogeneous
      (coneWeights D.w) (D.e j))
    (m : ℕ) (hw : ∀ n ≤ m, h n = h' n) :
    ∀ i, weight i ≤ m → t i = s i := by
  have hL (i : Fin r) : coeff 0 (P.lifts i) = D.x i := (P.lift_spec i).1
  have hL' (i : Fin r) : coeff 0 (Q.lifts i) = D.x i := (Q.lift_spec i).1
  have he (j : Fin k) := (P.kernel_eq (D.e j) _ (hg t j)).mpr (Ideal.subset_span (Set.mem_range_self j))
  have he' (j : Fin k) := (Q.kernel_eq (D.e j) _ (hg s j)).mpr (Ideal.subset_span (Set.mem_range_self j))
  suffices hh : (∀ i, AgreeBelow (m+1) (Q.lifts i) (P.lifts i)) ∧ ∀ i, weight i ≤ m → t i = s i by
    exact hh.2
  induction m with
  | zero =>
    exact ⟨fun i ↦ (agreeBelow_one_iff _ _).mpr ((hL' i).trans (hL i).symm),
      fun i hi ↦ by unfold weight at hi; omega⟩
  | succ m ih =>
    have hPrev := ih fun n hn ↦ hw n (hn.trans (Nat.le_succ m))
    let v : D.JacobianSource (m+1) := ⟨fun i ↦ coeff (m+1) (Q.lifts i) - coeff (m+1) (P.lifts i),
      fun i _ ↦ shiftedCoefficient_mem (P.lift_spec i).2 (Q.lift_spec i).2 hw (hPrev.1 i)⟩
    have hTop := top_relation C hL (m+1) (Nat.zero_lt_succ _) hPrev.1 t s
      (fun i hi ↦ hPrev.2 i (Nat.lt_succ_iff.mp hi)) he he'
    have hRel (j : Fin k) :
        (D.jacobian (m+1) v).val j +
          ∑ i, (if weight i=m+1 then (s i-t i) • MvPolynomial.aeval D.x (C.P i j) else 0) = 0 := hTop j
    obtain ⟨hParams,hVec⟩ := top_parameter_eq C (Nat.zero_lt_succ _) v t s hRel
    refine ⟨?_, fun i hi ↦ ?_⟩
    · intro i l hl
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with hlt | hl'
      · exact hPrev.1 i l hlt
      · subst l
        have e := congrArg (fun w : D.JacobianSource (m+1) ↦ w.val i) hVec
        change coeff (m+1) (Q.lifts i) - coeff (m+1) (P.lifts i) = 0 at e
        exact sub_eq_zero.mp e
    · rcases Nat.lt_or_eq_of_le hi with hl | hl
      · exact hPrev.2 i (Nat.lt_succ_iff.mp hl)
      · exact hParams i hl

end FormalNeighborhoods.Deformation
