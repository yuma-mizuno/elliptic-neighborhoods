module

public import FormalNeighborhoods.Theta.Presentation.Defs
public import FormalNeighborhoods.Theta.Bracket.SmallHeights
public import FormalNeighborhoods.Theta.Graded
public import FormalNeighborhoods.Theta.WeightedEvaluation
public import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Complex.Theta.Vanishing

/-! # Weighted Weierstrass presentations in degrees one and two -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.WeierstrassPresentation

open MvPolynomial EllipticPoleBasis

inductive Degree where
  | one
  | two

/-- The degree of the normal bundle in the low-degree Weierstrass presentation. -/
def baseDegree : Degree → ℕ
  | .one => 1
  | .two => 2

/-- The smallest grading weight containing the Weierstrass coordinate of pole order two. -/
def xWeight : Degree → ℕ
  | .one => 2
  | .two => 1

/-- The smallest grading weight containing the Weierstrass coordinate of pole order three. -/
def yWeight : Degree → ℕ
  | .one => 3
  | .two => 2

/-- The three generator weights of the low-degree Weierstrass presentation. -/
def weights (e : Degree) : Fin 3 → ℕ := ![1, xWeight e, yWeight e]

private theorem baseDegree_pos (e : Degree) : 0 < baseDegree e := by cases e <;> decide

private theorem xpos (e : Degree) : 0 < xWeight e := by cases e <;> decide

private theorem ypos (e : Degree) : 0 < yWeight e := by cases e <;> decide

/-- The polynomial ring in the generators used in the Weierstrass presentation. -/
abbrev Polynomial := MvPolynomial (Fin 3) ℂ

private def xPower (e : Degree) := 2 * yWeight e - 3 * xWeight e
private def aPower (e : Degree) := 2 * yWeight e - xWeight e
private def bPower (e : Degree) := 2 * yWeight e

private def generators (e : Degree) (τ : UpperHalfPlane) : Fin 3 → ℂ → ℂ :=
  ![(monomialSection τ (baseDegree e) 0 0 (by omega)).val,
    (monomialSection τ (baseDegree e * xWeight e) 1 0 (by cases e <;> decide)).val,
    (monomialSection τ (baseDegree e * yWeight e) 0 1 (by cases e <;> decide)).val]

private theorem generators_mem (e : Degree) (τ : UpperHalfPlane) (i : Fin 3) :
    generators e τ i ∈ TauCeti.thetaSections (baseDegree e * weights e i) τ 0 0 := by
  fin_cases i
  · change (monomialSection τ (baseDegree e) 0 0 (by omega)).val ∈
      TauCeti.thetaSections (baseDegree e * 1) τ 0 0
    simpa only [mul_one] using (monomialSection τ (baseDegree e) 0 0 (by omega)).property
  · exact (monomialSection τ (baseDegree e * xWeight e) 1 0 (by cases e <;> decide)).property
  · exact (monomialSection τ (baseDegree e * yWeight e) 0 1 (by cases e <;> decide)).property

private abbrev evaluate (e : Degree) (τ : UpperHalfPlane) :=
  eval₂Hom (algebraMap ℂ (ℂ → ℂ)) (generators e τ)

private theorem differentiable_evaluate (e : Degree) (τ : UpperHalfPlane) (p : Polynomial) :
    Differentiable ℂ (evaluate e τ p) :=
  differentiable_eval_functions _ (fun i ↦ (TauCeti.mem_thetaSections_iff.mp (generators_mem e τ i)).1) p

private def term (a b c : ℕ) : Polynomial :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c

private def equation (e : Degree) (τ : UpperHalfPlane) : Polynomial :=
  term 0 0 2 - term (xPower e) 3 0 - C (cubicA τ) * term (aPower e) 1 0 -
    C (cubicB τ) * term (bPower e) 0 0

private theorem term_homogeneous (e : Degree) (a b c : ℕ) :
    (term a b c).IsWeightedHomogeneous (weights e) (a + xWeight e * b + yWeight e * c) := by
  unfold term
  have h0 : weights e 0 = 1 := rfl
  have h1 : weights e 1 = xWeight e := rfl
  have h2 : weights e 2 = yWeight e := rfl
  simpa [h0, h1, h2, nsmul_eq_mul, Nat.mul_comm] using
    (((isWeightedHomogeneous_X ℂ (weights e) 0).pow a).mul
      ((isWeightedHomogeneous_X ℂ (weights e) 1).pow b)).mul
      ((isWeightedHomogeneous_X ℂ (weights e) 2).pow c)

private theorem homogeneous_equation (e : Degree) (τ : UpperHalfPlane) :
    (equation e τ).IsWeightedHomogeneous (weights e) (bPower e) := by
  unfold equation
  have h0 := term_homogeneous e 0 0 2
  have h1 := term_homogeneous e (xPower e) 3 0
  have h2 := (isWeightedHomogeneous_C (weights e) (cubicA τ)).mul (term_homogeneous e (aPower e) 1 0)
  have h3 := (isWeightedHomogeneous_C (weights e) (cubicB τ)).mul (term_homogeneous e (bPower e) 0 0)
  cases e <;> exact ((h0.sub h1).sub h2).sub h3

private theorem term_evaluate (e : Degree) (τ : UpperHalfPlane) (m a b c : ℕ)
    (ht : a + xWeight e * b + yWeight e * c = m) (hbc : 2*b + 3*c ≤ baseDegree e*m) :
    evaluate e τ (term a b c) = (monomialSection τ (baseDegree e*m) b c hbc).val := by
  apply EllipticPoleBasis.evaluate_eq_off τ (differentiable_evaluate e τ _)
    (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
  intro z hz
  rw [evaluate_functions_at, monomialSection_apply _ _ _ _ _ hz]
  have h0 : generators e τ 0 z = thetaOne τ z ^ baseDegree e := by
    change (monomialSection τ (baseDegree e) 0 0 (by omega)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  have h1 : generators e τ 1 z = thetaOne τ z ^ (baseDegree e*xWeight e) * EllipticPoleBasis.X τ z := by
    change (monomialSection τ (baseDegree e*xWeight e) 1 0 (by cases e <;> decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  have h2 : generators e τ 2 z = thetaOne τ z ^ (baseDegree e*yWeight e) * Y τ z := by
    change (monomialSection τ (baseDegree e*yWeight e) 0 1 (by cases e <;> decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  simp only [term, map_mul, map_pow, eval_X, h0, h1, h2, EllipticPoleBasis.monomial,
    Pi.mul_apply, Pi.pow_apply, mul_pow]
  rw [← ht]
  simp only [Nat.mul_add, pow_add, pow_mul]
  ring

private theorem equation_evaluate (e : Degree) (τ : UpperHalfPlane) : evaluate e τ (equation e τ) = 0 := by
  apply EllipticPoleBasis.evaluate_eq_off τ (differentiable_evaluate e τ _) (differentiable_const 0)
  intro z hz
  simp only [equation, map_sub, map_mul, eval₂Hom_C]
  rw [term_evaluate e τ (bPower e) 0 0 2 (by cases e <;> decide) (by cases e <;> decide),
    term_evaluate e τ (bPower e) (xPower e) 3 0 (by cases e <;> decide) (by cases e <;> decide),
    term_evaluate e τ (bPower e) (aPower e) 1 0 (by cases e <;> decide) (by cases e <;> decide),
    term_evaluate e τ (bPower e) (bPower e) 0 0 (by cases e <;> decide) (by cases e <;> decide)]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial,
    pow_zero, pow_one, Pi.pow_apply, Pi.one_apply, mul_one, one_mul]
  linear_combination thetaOne τ z ^ (baseDegree e * bPower e) * cubic_equation τ hz

private theorem exponents_for_pole (e : Degree) {m r : ℕ}
    (hr : r ≤ baseDegree e*m) (hr' : r ≠ 1) :
    ∃ a b c : ℕ, c < 2 ∧ a+xWeight e*b+yWeight e*c = m ∧ 2*b+3*c = r := by
  by_cases h : r % 2 = 0
  · refine ⟨m-xWeight e*(r/2), r/2, 0, by decide, ?_, by omega⟩
    cases e <;> dsimp [baseDegree, xWeight, yWeight] at * <;> omega
  · refine ⟨m-xWeight e*((r-3)/2)-yWeight e, (r-3)/2, 1, by decide, ?_, by omega⟩
    cases e <;> dsimp [baseDegree, xWeight, yWeight] at * <;> omega

private theorem image_weighted (e : Degree) (τ : UpperHalfPlane) (m : ℕ) :
    evaluate e τ '' (weightedHomogeneousSubmodule ℂ (weights e) m : Set _) =
      (TauCeti.thetaSections (baseDegree e*m) τ 0 0 : Set _) := by
  classical
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact evaluate_weighted_homogeneous τ _ _ _ (generators_mem e τ) hp
  · intro hf
    let d : Data := ⟨baseDegree e, baseDegree_pos e, τ, τ.im_pos⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨q, rfl⟩ := (TauCeti.mem_thetaSections_zero_iff_const τ.im_pos.ne'
        ⟨0, Int.cast_zero⟩ ⟨0, Int.cast_zero⟩).mp hf
      exact ⟨C q, isWeightedHomogeneous_C (weights e) q, eval₂Hom_C _ _ q⟩
    let f' : ThetaPiece d m := ⟨f, hf⟩
    let T := thetaBasisByOrder d m hm
    have hpre (i : Fin (baseDegree e*m)) :
        ∃ p : Polynomial, p.IsWeightedHomogeneous (weights e) m ∧ evaluate e τ p = (T i).val := by
      obtain ⟨a, b, c, hc, hsum, hr⟩ := exponents_for_pole e (poleIndex_le i) (poleIndex_ne_one i)
      have hbc : 2*b+3*c ≤ baseDegree e*m := hr.trans_le (poleIndex_le i)
      refine ⟨term a b c, hsum ▸ term_homogeneous e a b c, ?_⟩
      rw [term_evaluate e τ m a b c hsum hbc]
      apply EllipticPoleBasis.evaluate_eq_off τ
        (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
        (TauCeti.mem_thetaSections_iff.mp (T i).property).1
      intro z hz
      have he : T i = poleVector d m i := thetaBasisByOrder_apply d m hm i
      rw [he, poleVector, monomialSection_apply _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz]
      have h1 : poleExponentX (poleIndex i) = b := by
        unfold poleExponentX
        split <;> omega
      have h2 : poleExponentY (poleIndex i) = c := by
        unfold poleExponentY
        omega
      rw [h1,h2]
    choose p hph hpe using hpre
    refine ⟨∑ i, T.repr f' i • p i, ?_, ?_⟩
    · exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (hph i))
    · simp only [map_sum, eval₂Hom_smul, algebraMap_smul, hpe]
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (T.sum_repr f')


private def NormalExponent (e : Degree) (m : ℕ) :=
  {u : ℕ × ℕ × ℕ // u.2.2 < 2 ∧ u.1 + xWeight e*u.2.1 + yWeight e*u.2.2 = m}

private theorem normal_bounds (e : Degree) (m : ℕ) (u : NormalExponent e m) :
    u.val.1 ≤ m ∧ u.val.2.1 ≤ m := by
  have h := u.property.2
  cases e <;> dsimp only [xWeight, yWeight] at h <;> omega

private instance normalExponentFintype (e : Degree) (m : ℕ) : Fintype (NormalExponent e m) :=
  Fintype.ofInjective
    (fun u ↦ ((⟨u.val.1, Nat.lt_succ_of_le (normal_bounds e m u).1⟩ : Fin (m+1)),
      (⟨u.val.2.1, Nat.lt_succ_of_le (normal_bounds e m u).2⟩ : Fin (m+1)),
      (⟨u.val.2.2, u.property.1⟩ : Fin 2)))
    (by
      intro u v he
      apply Subtype.ext
      exact Prod.ext (congrArg (fun x ↦ x.1.val) he)
        (Prod.ext (congrArg (fun x ↦ x.2.1.val) he) (congrArg (fun x ↦ x.2.2.val) he)))

private def normalMonomial {e : Degree} {m : ℕ} (u : NormalExponent e m) : Polynomial :=
  term u.val.1 u.val.2.1 u.val.2.2

private def relationIdeal (e : Degree) (τ : UpperHalfPlane) : Ideal Polynomial :=
  Ideal.span {equation e τ}

private theorem relationIdeal_le_ker (e : Degree) (τ : UpperHalfPlane) :
    relationIdeal e τ ≤ RingHom.ker (evaluate e τ) :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (equation_evaluate e τ)))

private theorem reduce_term (e : Degree) (τ : UpperHalfPlane) (m : ℕ) (a b c : ℕ)
    (ht : a+xWeight e*b+yWeight e*c = m) : term a b c ∈
      (relationIdeal e τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial e m)) := by
  let S := (relationIdeal e τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial e m))
  change term a b c ∈ S
  induction c using Nat.strong_induction_on generalizing a b with
  | ind c ih =>
    by_cases hc : c < 2
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(a,b,c), hc, ht⟩, rfl⟩)
    · have ht₁ : (a+xPower e) + xWeight e*(b+3) + yWeight e*(c-2) = m := by
        cases e <;> dsimp [xPower, xWeight, yWeight] at * <;> omega
      have ht₂ : (a+aPower e) + xWeight e*(b+1) + yWeight e*(c-2) = m := by
        cases e <;> dsimp [aPower, xWeight, yWeight] at * <;> omega
      have ht₃ : (a+bPower e) + xWeight e*b + yWeight e*(c-2) = m := by
        cases e <;> dsimp [bPower, xWeight, yWeight] at * <;> omega
      have h₁ := ih (c-2) (by omega) (a+xPower e) (b+3) ht₁
      have h₂ := ih (c-2) (by omega) (a+aPower e) (b+1) ht₂
      have h₃ := ih (c-2) (by omega) (a+bPower e) b ht₃
      have hR : term a b (c-2) * equation e τ ∈ S := by
        apply Submodule.mem_sup_left
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      have he : term a b c =
          term (a+xPower e) (b+3) (c-2) + cubicA τ • term (a+aPower e) (b+1) (c-2) +
            cubicB τ • term (a+bPower e) b (c-2) + term a b (c-2) * equation e τ := by
        have hc' : (c-2)+2 = c := by omega
        unfold equation term
        conv_lhs => rw [← hc']
        simp only [pow_add, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [he]
      exact S.add_mem (S.add_mem (S.add_mem h₁ (S.smul_mem _ h₂)) (S.smul_mem _ h₃)) hR

private theorem reduce_homogeneous (e : Degree) (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsWeightedHomogeneous (weights e) m) : p ∈
      (relationIdeal e τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial e m)) := by
  classical
  nth_rw 1 [← p.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro s hs
  have ht := hp (mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum,
    Finset.sum_subset (Finset.subset_univ s.support) (fun j _ hj ↦ by
      simp only [Finsupp.notMem_support_iff.mp hj, zero_smul]), Fin.sum_univ_three] at ht
  have ht' : s 0 + xWeight e*s 1 + yWeight e*s 2 = m := by
    simpa [weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul, mul_comm] using ht
  rw [MvPolynomial.monomial_eq]
  have hprod : (s.prod fun i e ↦ MvPolynomial.X i ^ e : Polynomial) = term (s 0) (s 1) (s 2) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, term]
  rw [hprod, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (reduce_term e τ m (s 0) (s 1) (s 2) ht')

private theorem normal_evaluations_independent (e : Degree) (τ : UpperHalfPlane) (m : ℕ) :
    LinearIndependent ℂ (fun u : NormalExponent e m ↦ evaluate e τ (normalMonomial u)) := by
  let d : Data := ⟨baseDegree e, baseDegree_pos e, τ, τ.im_pos⟩
  let F (u : NormalExponent e m) : ThetaPiece d m :=
    ⟨evaluate e τ (normalMonomial u), evaluate_weighted_homogeneous τ _ _ _ (generators_mem e τ)
      (by simpa only [normalMonomial, u.property.2] using term_homogeneous e u.val.1 u.val.2.1 u.val.2.2)⟩
  have ho (u : NormalExponent e m) :
      meromorphicOrderAt (F u).val (pole τ) = ↑((baseDegree e*m : ℕ) - (2*(u.val.2.1 : ℤ)+3*u.val.2.2)) := by
    change meromorphicOrderAt (evaluate e τ (normalMonomial u)) (pole τ) = _
    rw [normalMonomial, term_evaluate e τ m _ _ _ u.property.2,
      monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
    have h := u.property.2
    cases e <;> dsimp only [baseDegree, xWeight, yWeight] at * <;> omega
  have hl := theta_linearIndependent_of_order F (pole τ)
    (fun u ↦ by rw [ho]; exact WithTop.coe_ne_top)
    (fun u v he ↦ by
      change meromorphicOrderAt (F u).val (pole τ) = meromorphicOrderAt (F v).val (pole τ) at he
      rw [ho, ho, WithTop.coe_inj] at he
      have hu := u.property
      have hv := v.property
      have hc : u.val.2.2 = v.val.2.2 := by omega
      have hb : u.val.2.1 = v.val.2.1 := by omega
      apply Subtype.ext
      exact Prod.ext (by rw [hb, hc] at hu; omega) (Prod.ext hb hc))
  exact hl.map' (ThetaPiece d m).subtype (by simp)

private theorem homogeneous_eq_zero (e : Degree) (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsWeightedHomogeneous (weights e) m) (he : evaluate e τ p = 0) : p ∈ relationIdeal e τ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (reduce_homogeneous e τ m p hp)
  have hue : evaluate e τ u = 0 := RingHom.mem_ker.mp (relationIdeal_le_ker e τ hu)
  have hve : evaluate e τ v = 0 := by simpa only [map_add, hue, zero_add] using he
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have hc : Finsupp.linearCombination ℂ (fun j : NormalExponent e m ↦ evaluate e τ (normalMonomial j)) c = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      MvPolynomial.eval₂Hom_smul, algebraMap_smul] using hve
  have hz : c = 0 := (linearIndependent_iff.mp (normal_evaluations_independent e τ m)) c hc
  change u + Finsupp.linearCombination ℂ _ c ∈ _
  rw [hz, map_zero, add_zero]
  exact hu

private theorem evaluation_kernel (e : Degree) (τ : UpperHalfPlane) :
    RingHom.ker (evaluate e τ) = Ideal.span {equation e τ} := by
  apply le_antisymm ?_ (relationIdeal_le_ker e τ)
  intro p hp
  let M := Finset.range (weightedTotalDegree (weights e) p+1)
  have he : ∑ m ∈ M, weightedHomogeneousComponent (weights e) m p = p := by
    conv_rhs => rw [← sum_weightedHomogeneousComponent (weights e) p]
    symm
    apply finsum_eq_sum_of_support_subset
    intro m hm
    simp only [M, Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (le_of_not_gt (fun h ↦ hm (weightedHomogeneousComponent_eq_zero m p h)))
  have hs : ∑ m ∈ M, evaluate e τ (weightedHomogeneousComponent (weights e) m p) = 0 := by
    rw [← map_sum, he]
    exact hp
  have hh := sum_theta_sections_eq_zero (baseDegree e) (baseDegree_pos e) τ M
    (fun m ↦ evaluate e τ (weightedHomogeneousComponent (weights e) m p))
    (fun m _ ↦ evaluate_weighted_homogeneous τ _ _ _ (generators_mem e τ)
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) hs
  rw [← he]
  exact Ideal.sum_mem _ (fun m hm ↦ homogeneous_eq_zero e τ m _
    (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (hh m hm))

/-- The order-one and order-two weighted Weierstrass presentations. -/
@[no_expose] def thetaCone (d : Data) (e : Degree) (he : d.n = baseDegree e) : ThetaCone d 3 1 := by
  let τ : UpperHalfPlane := ⟨d.τ, d.hτ⟩
  refine ⟨by decide, weights e, ?_, generators e τ, fun _ ↦ equation e τ, fun _ ↦ bPower e,
    fun _ ↦ homogeneous_equation e τ, ⟨?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact Nat.one_pos
    · exact xpos e
    · exact ypos e
  · rw [evaluation_kernel e τ]
    simp
  · intro m
    simpa [he] using image_weighted e τ m

theorem thetaCone_weights (d : Data) (e : Degree) (he : d.n = baseDegree e) :
    (d.n = 1 ∧ List.ofFn (thetaCone d e he).w = [1,2,3] ∧ List.ofFn (thetaCone d e he).e = [6]) ∨
    (d.n = 2 ∧ List.ofFn (thetaCone d e he).w = [1,1,2] ∧ List.ofFn (thetaCone d e he).e = [4]) := by
  cases e
  · exact Or.inl ⟨he,rfl,rfl⟩
  · exact Or.inr ⟨he,rfl,rfl⟩

theorem thetaCone_common_degree (d : Data) (e : Degree) (he : d.n = baseDegree e) (j : Fin 1) :
    (thetaCone d e he).e j = (thetaCone d e he).e 0 := by rfl

theorem thetaCone_coordinate_formulas (d : Data) (e : Degree) (he : d.n = baseDegree e) :
    let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
    (thetaCone d e he).w = weights e ∧
    (thetaCone d e he).x =
      ![(monomialSection τ (baseDegree e) 0 0 (by omega)).val,
        (monomialSection τ (baseDegree e * xWeight e) 1 0 (by cases e <;> decide)).val,
        (monomialSection τ (baseDegree e * yWeight e) 0 1 (by cases e <;> decide)).val] := by
  exact ⟨rfl,rfl⟩

theorem thetaCone_relation_eval (d : Data) (e : Degree) (he : d.n = baseDegree e) (y : Fin 3 → ℂ) :
    let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
    MvPolynomial.eval y ((thetaCone d e he).R 0) =
      y 2 ^ 2 - y 0 ^ (2*yWeight e - 3*xWeight e) * y 1 ^ 3 -
        cubicA τ * y 0 ^ (2*yWeight e - xWeight e) * y 1 -
        cubicB τ * y 0 ^ (2*yWeight e) := by
  cases e <;>
    simp [thetaCone,equation,term,xPower,aPower,bPower,xWeight,yWeight,mul_assoc]

theorem thetaCone_relations_independent (d : Data) (e : Degree) (he : d.n = baseDegree e) :
    LinearIndependent ℂ (thetaCone d e he).R := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hh := congrArg (eval (![0,0,1] : Fin 3 → ℂ)) ha
  have hev : eval (![0,0,1] : Fin 3 → ℂ) (equation e ⟨d.τ,d.hτ⟩) = 1 := by
    cases e <;> norm_num [equation,term,xPower,aPower,bPower,xWeight,yWeight]
  have hi : i = 0 := Subsingleton.elim _ _
  simpa [hi,Fin.sum_univ_one,thetaCone,← C_mul',hev] using hh

theorem exists_thetaCone_degree_one_or_two (d : Data) (hd : d.n = 1 ∨ d.n = 2) :
    Nonempty (ThetaCone d 3 1) := by
  rcases hd with h | h
  · exact ⟨thetaCone d .one h⟩
  · exact ⟨thetaCone d .two h⟩

theorem thetaCone_pderiv_at_theta_zero (d : Data) (e : Degree) (he : d.n = baseDegree e) (z : ℂ)
    (hz : thetaOne ⟨d.τ,d.hτ⟩ z = 0) :
    ∃ i : Fin 3, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) (thetaCone d e he).x
      (pderiv i ((thetaCone d e he).R 0)) z ≠ 0 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  have hNZ {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z) (ho : meromorphicOrderAt f z = 0) : f z ≠ 0 := by
    obtain ⟨a,ha,hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hf.meromorphicAt ho
    rwa [tendsto_nhds_unique hf.continuousAt.continuousWithinAt hl]
  cases e with
  | one =>
    refine ⟨2,?_⟩
    change evaluate .one τ (pderiv 2 (equation .one τ)) z ≠ 0
    rw [evaluate_functions_at]
    have h : eval (fun i ↦ generators .one τ i z) (pderiv 2 (equation .one τ)) =
        2 * generators .one τ 2 z := by
      norm_num [equation,term,xPower,aPower,bPower,xWeight,yWeight,pderiv_mul,Derivation.leibniz_pow]
    rw [h]
    apply mul_ne_zero two_ne_zero
    apply hNZ ((TauCeti.mem_thetaSections_iff.mp (generators_mem .one τ 2)).1.analyticAt z)
    change meromorphicOrderAt ((monomialSection τ 3 0 1 (by decide)).val) z = 0
    rw [monomialSection_order _ _ _ _ _ hz]
    norm_num
  | two =>
    refine ⟨0,?_⟩
    change evaluate .two τ (pderiv 0 (equation .two τ)) z ≠ 0
    rw [evaluate_functions_at]
    have hf : generators .two τ 0 z = 0 := by
      have h := monomialSection_order τ 2 0 0 (by decide) hz
      have hp : 0 < meromorphicOrderAt (generators .two τ 0) z := by
        change 0 < meromorphicOrderAt (monomialSection τ 2 0 0 (by decide)).val z
        rw [h]
        norm_num
      have hA := (TauCeti.mem_thetaSections_iff.mp (generators_mem .two τ 0)).1 z
      exact tendsto_nhds_unique hA.continuousAt.continuousWithinAt (tendsto_zero_of_meromorphicOrderAt_pos hp)
    have h : eval (fun i ↦ generators .two τ i z) (pderiv 0 (equation .two τ)) =
        -(generators .two τ 1 z)^3 := by
      norm_num [equation,term,xPower,aPower,bPower,xWeight,yWeight,pderiv_mul,Derivation.leibniz_pow,hf]
    rw [h,ne_eq,neg_eq_zero]
    apply pow_ne_zero
    apply hNZ ((TauCeti.mem_thetaSections_iff.mp (generators_mem .two τ 1)).1.analyticAt z)
    change meromorphicOrderAt ((monomialSection τ 2 1 0 (by decide)).val) z = 0
    rw [monomialSection_order _ _ _ _ _ hz]
    norm_num

end FormalNeighborhoods.WeierstrassPresentation
