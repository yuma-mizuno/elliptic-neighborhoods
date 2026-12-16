module

public import FormalNeighborhoods.Analytic.Rees.Defs
public import FormalNeighborhoods.Analytic.Equation.Jets
public import FormalNeighborhoods.Formal.Family.Algebra
public import FormalNeighborhoods.Formal.PeriodicEvaluation
public import FormalNeighborhoods.Formal.EntirePull
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Periodic lifts of theta generators

Equations specializing to the theta cone admit entire periodic formal generator lifts with the
prescribed boundary values. The lifts can also be chosen with joint analytic dependence on
equation parameters.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
open scoped Matrix

variable {d : Data} {r k : ℕ}

namespace ThetaCone

private def equationEval (L : Fin r → Series) :
    MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] Series :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ X) L)

private def stepLifts (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (m : ℕ) (L : Fin r → Series) : Fin r → Series :=
  fun i ↦ L i + monomial m (fun z ↦ -∑ j, R z i j * coeff m (equationEval L (G j)) z)

private theorem stepLifts_agree (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (m : ℕ) (L : Fin r → Series) (i : Fin r) :
    AgreeBelow m (stepLifts R G m L i) (L i) := by
  intro j hj
  simp [stepLifts,coeff_monomial,hj.ne]

private theorem stepLifts_regular (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (eR : ∀ i j, Differentiable ℂ (fun z ↦ R z i j))
    (pR : ∀ i j, Function.Periodic (fun z ↦ R z i j) 1)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (m : ℕ) {L : Fin r → Series}
    (eL : ∀ i, Entire (L i)) (pL : ∀ i, PeriodicSeries (L i)) :
    (∀ i, Entire (stepLifts R G m L i)) ∧ (∀ i, PeriodicSeries (stepLifts R G m L i)) := by
  have he (j : Fin k) := Entire.aeval_polynomial (Sum.elim (fun _ ↦ X) L) (by rintro (_|i); exact Entire.X; exact eL i) (G j)
  have hp (j : Fin k) := PeriodicSeries.aeval_polynomial (Sum.elim (fun _ ↦ X) L)
    (by rintro (_|i); exact PeriodicSeries.X; exact pL i) (G j)
  constructor
  · intro i j z
    rw [stepLifts, map_add, coeff_monomial]
    apply (eL i j z).add
    split_ifs with hj
    · exact (analyticAt_finset_sum_apply Finset.univ (fun j _ ↦
        ((eR i j).analyticAt z).mul (he j m z))).neg
    · exact analyticAt_const
  · intro i j z
    simp only [stepLifts,map_add,coeff_monomial]
    by_cases hj : j = m
    · rw [ite_eq_left hj]
      change coeff j (L i) (z+1) + -(∑ l, R (z+1) i l *
          coeff m (equationEval L (G l)) (z+1)) = _
      simp only [Pi.add_apply, pL i j z]
      congr 2
      apply Finset.sum_congr rfl
      intro l _
      exact congrArg₂ (· * ·) (pR i l z) (hp l m z)
    · simp only [ite_eq_right hj,Pi.add_apply,Pi.zero_apply,pL i j z]

/-- Specialization of the normal variable to zero while retaining the theta generator variables. -/
abbrev specializeNormal (r : ℕ) :
    MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) MvPolynomial.X)

theorem pderiv_specializeNormal (i : Fin r) (p : MvPolynomial (Unit ⊕ Fin r) ℂ) :
    MvPolynomial.pderiv i (specializeNormal r p) = specializeNormal r (MvPolynomial.pderiv (Sum.inr i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [specializeNormal]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,hp]
    cases j with
    | inl j =>
      rw [MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr]
      simp [specializeNormal]
    | inr j =>
      by_cases h : i = j
      · subst j
        simp [specializeNormal]
      · rw [MvPolynomial.pderiv_X_of_ne (Sum.inr_injective.ne (Ne.symm h))]
        simp [specializeNormal,MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

theorem specializeNormal_eval (x : Fin r → ℂ → ℂ) (p : MvPolynomial (Unit ⊕ Fin r) ℂ) :
    MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) x) p = MvPolynomial.aeval x (specializeNormal r p) := by
  have he : MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) x) =
      (MvPolynomial.aeval x).comp (specializeNormal r) := by
    apply MvPolynomial.algHom_ext
    rintro (j | j) <;> simp [specializeNormal]
  exact congrArg (fun F : MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] ℂ → ℂ ↦ F p) he

private theorem relation_jet_next (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hR : ∀ z, (Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
        (MvPolynomial.pderiv i (D.R j)) z : Matrix (Fin k) (Fin r) ℂ) * R z = 1)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hG : ∀ j, MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) (G j) = D.R j)
    (m : ℕ) (hm : 0 < m) (L : Fin r → Series) (hL : ∀ i, coeff 0 (L i) = D.x i)
    (hOld : ∀ j, AgreeBelow m (equationEval L (G j)) 0) :
    ∀ j, AgreeBelow (m+1) (equationEval (stepLifts R G m L) (G j)) 0 := by
  classical
  intro j i hi
  let L' := stepLifts R G m L
  let F' : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) L'
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ X) L
  have ha (l : Unit ⊕ Fin r) : AgreeBelow m (F' l) (F l) := by
    cases l with
    | inl l => exact .refl _ _
    | inr l => exact stepLifts_agree R G m L l
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | hEq
  · exact (polyEval_agree ha (G j) i hilt).trans (hOld j i hilt)
  · subst i
    funext z
    have hh := congrFun (coeff_polyEval_sub hm ha (G j)) z
    have ha₀ : (fun l ↦ coeff 0 (F' l)) = Sum.elim (fun _ ↦ 0) D.x := by
      funext l
      cases l with
      | inl l => change coeff 0 (X : Series) = _; simp
      | inr l => exact (ha _ 0 hm).trans (hL l)
    rw [ha₀] at hh
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,Fintype.sum_sum_type, F',F] at hh
    simp only [Sum.elim_inl,Sum.elim_inr,sub_self,mul_zero,Finset.sum_const_zero,zero_add] at hh
    have he (i : Fin r) : coeff m (L' i) z - coeff m (L i) z =
        -∑ l, R z i l * coeff m (equationEval L (G l)) z := by
      simp only [L',stepLifts,map_add,coeff_monomial,ite_eq_left,Pi.add_apply]
      ring
    simp_rw [he] at hh
    let A : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun j i ↦
      MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (MvPolynomial.pderiv i (D.R j)) z
    let v (l : Fin k) := coeff m (equationEval L (G l)) z
    have hDeriv (i : Fin r) :
        MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) D.x) (MvPolynomial.pderiv (Sum.inr i) (G j)) z =
          A j i := by
      have hSpec : specializeNormal r (G j) = D.R j := hG j
      rw [specializeNormal_eval, ← pderiv_specializeNormal, hSpec]
      rfl
    simp_rw [hDeriv] at hh
    have hProd : (∑ i, A j i * -(∑ l, R z i l * v l)) = -v j := by
      have hA : A * R z = 1 := hR z
      rw [show (∑ i, A j i * -(∑ l, R z i l * v l)) = -((A *ᵥ (R z *ᵥ v)) j) from by
        simp only [Matrix.mulVec,dotProduct,mul_neg,Finset.sum_neg_distrib]]
      rw [Matrix.mulVec_mulVec,hA,Matrix.one_mulVec]
    change coeff m (equationEval L' (G j)) z - v j = _ at hh
    rw [hProd] at hh
    simpa using (by linear_combination hh :
      coeff m (equationEval L' (G j)) z = 0)

private def liftStage (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) : ℕ → Fin r → Series
  | 0 => fun i ↦ C (D.x i)
  | n+1 => stepLifts R G (n+1) (liftStage D R G n)

private theorem liftStage_leading (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (n : ℕ) (i : Fin r) :
    coeff 0 (liftStage D R G n i) = D.x i := by
  induction n with
  | zero => simp [liftStage]
  | succ n ih =>
    exact (stepLifts_agree R G (n+1) (liftStage D R G n) i 0 (Nat.zero_lt_succ n)).trans ih

private theorem liftStage_agree (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (n : ℕ) (i : Fin r) :
    AgreeBelow (n+1) (liftStage D R G (n+1) i) (liftStage D R G n i) :=
  stepLifts_agree R G (n+1) (liftStage D R G n) i

private theorem liftStage_solves (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (hR : ∀ z, (Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
        (MvPolynomial.pderiv i (D.R j)) z : Matrix (Fin k) (Fin r) ℂ) * R z = 1)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hG : ∀ j, MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) (G j) = D.R j)
    (n : ℕ) : ∀ j, AgreeBelow (n+1) (equationEval (liftStage D R G n) (G j)) 0 := by
  induction n with
  | zero =>
    intro j
    rw [agreeBelow_one_iff, map_zero]
    unfold equationEval
    rw [coeff_zero_polyEval]
    have h₀ : (fun l ↦ coeff 0 (Sum.elim (fun _ : Unit ↦ X) (liftStage D R G 0) l)) =
        Sum.elim (fun _ ↦ 0) D.x := by
      funext l
      cases l with
      | inl l => change coeff 0 (X : Series) = _; simp
      | inr l => exact liftStage_leading D R G 0 l
    rw [h₀, specializeNormal_eval, show specializeNormal r (G j) = D.R j from hG j]
    apply RingHom.mem_ker.mp
    change D.R j ∈ RingHom.ker (MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x)
    rw [D.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self j)
  | succ n ih =>
    exact relation_jet_next D R hR G hG (n+1) (Nat.zero_lt_succ n)
      (liftStage D R G n) (liftStage_leading D R G n) ih

private theorem liftStage_regular (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (eR : ∀ i j, Differentiable ℂ (fun z ↦ R z i j))
    (pR : ∀ i j, Function.Periodic (fun z ↦ R z i j) 1)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (n : ℕ) :
    (∀ i, Entire (liftStage D R G n i)) ∧ (∀ i, PeriodicSeries (liftStage D R G n i)) := by
  induction n with
  | zero =>
    have hx (i : Fin r) := TauCeti.mem_thetaSections_iff.mp (D.generator_mem i)
    constructor
    · intro i j z
      change AnalyticAt ℂ (coeff j (C (D.x i))) z
      rw [coeff_C]
      split_ifs
      · exact (hx i).1.analyticAt z
      · exact analyticAt_const
    · intro i j z
      change coeff j (C (D.x i)) (z+1) = coeff j (C (D.x i)) z
      rw [coeff_C]
      split_ifs
      · simpa using (hx i).2.1 z
      · rfl
  | succ n ih => exact stepLifts_regular R eR pR G (n+1) ih.1 ih.2

private def assembleLifts (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (i : Fin r) : Series :=
  PowerSeries.mk fun j ↦ coeff j (liftStage D R G j i)

private theorem assembleLifts_agree (D : ThetaCone d r k) (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ) (n : ℕ) (i : Fin r) :
    AgreeBelow (n+1) (assembleLifts D R G i) (liftStage D R G n i) := by
  let f : ℕ → Series
    | 0 => 0
    | n+1 => liftStage D R G n i
  have hf (m : ℕ) : AgreeBelow m (f (m+1)) (f m) := by
    cases m with
    | zero => exact agreeBelow_zero _ _
    | succ m => exact liftStage_agree D R G m i
  exact assemble_spec f hf (n+1)

private theorem assembleLifts_spec (D : ThetaCone d r k)
    (R : ℂ → Matrix (Fin r) (Fin k) ℂ)
    (rR : ∀ i j, Differentiable ℂ (fun z ↦ R z i j) ∧ Function.Periodic (fun z ↦ R z i j) 1)
    (hR : ∀ z, (Matrix.of fun j i ↦ MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
        (MvPolynomial.pderiv i (D.R j)) z : Matrix (Fin k) (Fin r) ℂ) * R z = 1)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hG : ∀ j, MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim (fun _ ↦ 0) MvPolynomial.X) (G j) = D.R j) :
    let L := assembleLifts D R G;
      (∀ i, coeff 0 (L i) = D.x i ∧ Entire (L i) ∧ PeriodicSeries (L i)) ∧
      ∀ j, poleNumeratorEval L (G j) = 0 := by
  let L := assembleLifts D R G
  refine ⟨fun i ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (assembleLifts_agree D R G 0 i 0 Nat.zero_lt_one).trans (liftStage_leading D R G 0 i)
  · intro j z
    change AnalyticAt ℂ (coeff j (PowerSeries.mk fun l ↦ coeff l (liftStage D R G l i))) z
    rw [coeff_mk]
    exact (liftStage_regular D R (fun i j ↦ (rR i j).1) (fun i j ↦ (rR i j).2) G j).1 i j z
  · intro j
    change Function.Periodic (coeff j (PowerSeries.mk fun l ↦ coeff l (liftStage D R G l i))) 1
    rw [coeff_mk]
    exact (liftStage_regular D R (fun i j ↦ (rR i j).1) (fun i j ↦ (rR i j).2) G j).2 i j
  · intro j
    apply PowerSeries.ext
    intro n
    have hh (l : Unit ⊕ Fin r) : AgreeBelow (n+1)
        (Sum.elim (fun _ ↦ X) L l) (Sum.elim (fun _ ↦ X) (liftStage D R G n) l) := by
      cases l with
      | inl l => exact .refl _ _
      | inr l => exact assembleLifts_agree D R G n l
    exact (polyEval_agree hh (G j) n (Nat.lt_succ_self n)).trans
      (liftStage_solves D R hR G hG n j n (Nat.lt_succ_self n))

/-- Every polynomial perturbation of a theta cone admits periodic entire formal
lifts of its generators that solve the perturbed equations. -/
theorem exists_equationLifts (D : ThetaCone d r k)
    (G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hG : ∀ j, specializeNormal r (G j) = D.R j) :
    ∃ L : Fin r → Series,
      (∀ i, coeff 0 (L i) = D.x i ∧ Entire (L i) ∧ PeriodicSeries (L i)) ∧
      ∀ j, poleNumeratorEval L (G j) = 0 := by
  obtain ⟨R,rR,hR⟩ := D.periodic_jacobian_rightInverse
  exact ⟨_,assembleLifts_spec D R rR hR G hG⟩

/-- A fixed right inverse of the boundary Jacobian lifts the whole analytic family. -/
theorem exists_equationLifts_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (D : ThetaCone d r k) (G : P → Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (eG : ∀ p j, AnalyticPolynomialAt (fun t ↦ G t j) p)
    (hG : ∀ t j, specializeNormal r (G t j) = D.R j) :
    ∃ L : P → Fin r → Series, (∀ p i, JointAnalyticAt (fun t ↦ L t i) p) ∧
      ∀ t, (∀ i, coeff 0 (L t i) = D.x i ∧ Entire (L t i) ∧ PeriodicSeries (L t i)) ∧
        ∀ j, poleNumeratorEval (L t) (G t j) = 0 := by
  obtain ⟨R,rR,hR⟩ := D.periodic_jacobian_rightInverse
  refine ⟨fun t ↦ assembleLifts D R (G t), ?_, fun t ↦ assembleLifts_spec D R rR hR (G t) (hG t)⟩
  intro p
  have hStage (m : ℕ) : ∀ i : Fin r, JointAnalyticAt (fun t ↦ liftStage D R (G t) m i) p := by
    induction m with
    | zero =>
      intro i
      exact JointAnalyticAt.C fun z ↦
        ((TauCeti.mem_thetaSections_iff.mp (D.generator_mem i)).1.analyticAt z).comp_of_eq
          analyticAt_snd rfl
    | succ m ih =>
      intro i
      let S (t : P) := liftStage D R (G t) m
      have he (j : Fin k) : JointAnalyticAt (fun t ↦ equationEval (S t) (G t j)) p := by
        apply JointAnalyticAt.aeval _ (eG p j)
        rintro (_|l)
        · exact JointAnalyticAt.X p
        · exact ih l
      apply (ih i).add (JointAnalyticAt.monomial (m := m+1) ?_)
      intro z
      exact (analyticAt_finset_sum_apply Finset.univ
        (f := fun j (q : P × ℂ) ↦ R q.2 i j * coeff (m+1) (equationEval (S q.1) (G q.1 j)) q.2)
        (fun j _ ↦ (((rR i j).1.analyticAt z).comp_of_eq analyticAt_snd rfl).mul
          (he j (m+1) z))).neg
  intro i m z
  simpa only [assembleLifts, coeff_mk] using hStage m i m z

end ThetaCone
end FormalNeighborhoods
