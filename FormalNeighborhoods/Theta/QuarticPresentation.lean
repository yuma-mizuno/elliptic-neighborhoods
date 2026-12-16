module

public import FormalNeighborhoods.Theta.Presentation.Defs
public import FormalNeighborhoods.Theta.Bracket.SmallHeights
public import FormalNeighborhoods.Theta.Graded
public import FormalNeighborhoods.Theta.WeightedEvaluation
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.Complex.Theta.Vanishing

/-! # The two quadrics presenting the degree-four theta ring -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.QuarticPresentation

open MvPolynomial EllipticPoleBasis

/-- The polynomial ring in the four homogeneous coordinates of the quartic presentation. -/
abbrev Polynomial := MvPolynomial (Fin 4) ℂ

private def generators (τ : UpperHalfPlane) : Fin 4 → ℂ → ℂ :=
  ![(monomialSection τ 4 0 0 (by decide)).val, (monomialSection τ 4 1 0 (by decide)).val,
    (monomialSection τ 4 0 1 (by decide)).val, (monomialSection τ 4 2 0 (by decide)).val]

private theorem generators_mem (τ : UpperHalfPlane) (i : Fin 4) :
    generators τ i ∈ TauCeti.thetaSections 4 τ 0 0 := by
  fin_cases i
  · exact (monomialSection τ 4 0 0 (by decide)).property
  · exact (monomialSection τ 4 1 0 (by decide)).property
  · exact (monomialSection τ 4 0 1 (by decide)).property
  · exact (monomialSection τ 4 2 0 (by decide)).property

private abbrev evaluate (τ : UpperHalfPlane) :=
  eval₂Hom (algebraMap ℂ (ℂ → ℂ)) (generators τ)

private theorem differentiable_evaluate (τ : UpperHalfPlane) (p : Polynomial) :
    Differentiable ℂ (evaluate τ p) :=
  differentiable_eval_functions _ (fun i ↦ (TauCeti.mem_thetaSections_iff.mp (generators_mem τ i)).1) p

private def term (a b c d : ℕ) : Polynomial :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d

private theorem term_homogeneous (a b c d : ℕ) : (term a b c d).IsHomogeneous (a+b+c+d) := by
  unfold term
  exact (((isHomogeneous_X_pow (R := ℂ) (0 : Fin 4) a).mul
    (isHomogeneous_X_pow (R := ℂ) (1 : Fin 4) b)).mul
    (isHomogeneous_X_pow (R := ℂ) (2 : Fin 4) c)).mul (isHomogeneous_X_pow (R := ℂ) (3 : Fin 4) d)

private def firstEquation : Polynomial := term 0 2 0 0 - term 1 0 0 1

private def secondEquation (τ : UpperHalfPlane) : Polynomial :=
  term 0 0 2 0 - term 0 1 0 1 - C (cubicA τ) * term 1 1 0 0 - C (cubicB τ) * term 2 0 0 0

private def equations (τ : UpperHalfPlane) : Fin 2 → Polynomial :=
  ![firstEquation, secondEquation τ]

private theorem equations_homogeneous (τ : UpperHalfPlane) (i : Fin 2) :
    (equations τ i).IsHomogeneous 2 := by
  fin_cases i
  · exact (term_homogeneous 0 2 0 0).sub (term_homogeneous 1 0 0 1)
  · exact (((term_homogeneous 0 0 2 0).sub (term_homogeneous 0 1 0 1)).sub
      ((term_homogeneous 1 1 0 0).C_mul (cubicA τ))).sub
      ((term_homogeneous 2 0 0 0).C_mul (cubicB τ))

private theorem term_evaluate (τ : UpperHalfPlane) (m a b c d : ℕ)
    (ht : a+b+c+d = m) (hbc : 2*(b+2*d)+3*c ≤ 4*m) :
    evaluate τ (term a b c d) = (monomialSection τ (4*m) (b+2*d) c hbc).val := by
  apply EllipticPoleBasis.evaluate_eq_off τ (differentiable_evaluate τ _)
    (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
  intro z hz
  rw [evaluate_functions_at, monomialSection_apply _ _ _ _ _ hz]
  have h0 : generators τ 0 z = thetaOne τ z ^ 4 := by
    change (monomialSection τ 4 0 0 (by decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  have h1 : generators τ 1 z = thetaOne τ z ^ 4 * EllipticPoleBasis.X τ z := by
    change (monomialSection τ 4 1 0 (by decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  have h2 : generators τ 2 z = thetaOne τ z ^ 4 * Y τ z := by
    change (monomialSection τ 4 0 1 (by decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  have h3 : generators τ 3 z = thetaOne τ z ^ 4 * EllipticPoleBasis.X τ z ^ 2 := by
    change (monomialSection τ 4 2 0 (by decide)).val z = _
    simp [monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial]
  simp only [term, map_mul, map_pow, eval_X, h0, h1, h2, h3, EllipticPoleBasis.monomial,
    Pi.mul_apply, Pi.pow_apply, mul_pow]
  rw [← ht]
  simp only [Nat.mul_add, pow_add, pow_mul]
  ring

private theorem equations_evaluate (τ : UpperHalfPlane) (i : Fin 2) : evaluate τ (equations τ i) = 0 := by
  fin_cases i
  · change evaluate τ firstEquation = 0
    rw [firstEquation, map_sub, term_evaluate τ 2 0 2 0 0 (by decide) (by decide),
      term_evaluate τ 2 1 0 0 1 (by decide) (by decide)]
    exact sub_self _
  · change evaluate τ (secondEquation τ) = 0
    apply EllipticPoleBasis.evaluate_eq_off τ (differentiable_evaluate τ _) (differentiable_const 0)
    intro z hz
    simp only [secondEquation, map_sub, map_mul, eval₂Hom_C]
    rw [term_evaluate τ 2 0 0 2 0 (by decide) (by decide),
      term_evaluate τ 2 0 1 0 1 (by decide) (by decide),
      term_evaluate τ 2 1 1 0 0 (by decide) (by decide),
      term_evaluate τ 2 2 0 0 0 (by decide) (by decide)]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, monomialSection_apply _ _ _ _ _ hz, EllipticPoleBasis.monomial,
      pow_zero, Pi.pow_apply, Pi.one_apply, mul_one]
    linear_combination thetaOne τ z ^ 8 * cubic_equation τ hz

private theorem exponents_for_pole {m r : ℕ} (hr : r ≤ 4*m) (hr' : r ≠ 1) :
    ∃ a b c d : ℕ, b < 2 ∧ c < 2 ∧ a+b+c+d = m ∧ 2*b+3*c+4*d = r := by
  have hh : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 := by omega
  rcases hh with hh | hh | hh | hh
  · exact ⟨m-r/4, 0, 0, r/4, by decide, by decide, by omega, by omega⟩
  · exact ⟨m-(r-5)/4-2, 1, 1, (r-5)/4, by decide, by decide, by omega, by omega⟩
  · exact ⟨m-(r-2)/4-1, 1, 0, (r-2)/4, by decide, by decide, by omega, by omega⟩
  · exact ⟨m-(r-3)/4-1, 0, 1, (r-3)/4, by decide, by decide, by omega, by omega⟩

private theorem evaluate_mem (τ : UpperHalfPlane) {m : ℕ} {p : Polynomial}
    (hp : p.IsHomogeneous m) : evaluate τ p ∈ TauCeti.thetaSections (4*m) τ 0 0 :=
  evaluate_weighted_homogeneous τ 4 1 _ (fun i ↦ by simpa using generators_mem τ i) hp

private theorem image_homogeneous (τ : UpperHalfPlane) (m : ℕ) :
    evaluate τ '' (homogeneousSubmodule (Fin 4) ℂ m : Set _) =
      (TauCeti.thetaSections (4*m) τ 0 0 : Set _) := by
  classical
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact evaluate_mem τ hp
  · intro hf
    let d : Data := ⟨4, by decide, τ, τ.im_pos⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨q, rfl⟩ := (TauCeti.mem_thetaSections_zero_iff_const τ.im_pos.ne'
        ⟨0, Int.cast_zero⟩ ⟨0, Int.cast_zero⟩).mp hf
      exact ⟨C q, isHomogeneous_C (Fin 4) q, eval₂Hom_C _ _ q⟩
    let f' : ThetaPiece d m := ⟨f, hf⟩
    let T := thetaBasisByOrder d m hm
    have hpre (i : Fin (4*m)) : ∃ p : Polynomial, p.IsHomogeneous m ∧ evaluate τ p = (T i).val := by
      obtain ⟨a, b, c, k, hb, hc, hsum, hr⟩ := exponents_for_pole (poleIndex_le i) (poleIndex_ne_one i)
      have hbc : 2*(b+2*k)+3*c ≤ 4*m := by have := poleIndex_le i; omega
      refine ⟨term a b c k, hsum ▸ term_homogeneous a b c k, ?_⟩
      rw [term_evaluate τ m a b c k hsum hbc]
      apply EllipticPoleBasis.evaluate_eq_off τ
        (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
        (TauCeti.mem_thetaSections_iff.mp (T i).property).1
      intro z hz
      have he : T i = poleVector d m i := thetaBasisByOrder_apply d m hm i
      rw [he, poleVector, monomialSection_apply _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz]
      have h1 : poleExponentX (poleIndex i) = b+2*k := by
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


private def NormalExponent (m : ℕ) :=
  {u : ℕ × ℕ × ℕ × ℕ // u.2.1 < 2 ∧ u.2.2.1 < 2 ∧ u.1 + u.2.1 + u.2.2.1 + u.2.2.2 = m}

private instance normalExponentFintype (m : ℕ) : Fintype (NormalExponent m) :=
  Fintype.ofInjective
    (fun u ↦ ((⟨u.val.1, by have := u.property.2.2; omega⟩ : Fin (m+1)),
      (⟨u.val.2.1, u.property.1⟩ : Fin 2), (⟨u.val.2.2.1, u.property.2.1⟩ : Fin 2),
      (⟨u.val.2.2.2, by have := u.property.2.2; omega⟩ : Fin (m+1))))
    (by
      intro u v he
      apply Subtype.ext
      exact Prod.ext (congrArg (fun x ↦ x.1.val) he)
        (Prod.ext (congrArg (fun x ↦ x.2.1.val) he)
          (Prod.ext (congrArg (fun x ↦ x.2.2.1.val) he) (congrArg (fun x ↦ x.2.2.2.val) he))))

private def normalMonomial {m : ℕ} (u : NormalExponent m) : Polynomial :=
  term u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2

private def relationIdeal (τ : UpperHalfPlane) : Ideal Polynomial :=
  Ideal.span (Set.range (equations τ))

private theorem relationIdeal_le_ker (τ : UpperHalfPlane) : relationIdeal τ ≤ RingHom.ker (evaluate τ) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (equations_evaluate τ i)

private theorem reduce_term (τ : UpperHalfPlane) (m : ℕ) (a b c d : ℕ) (h : a+b+c+d = m) : term a b c d ∈
    (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m)) := by
  let S := (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m))
  suffices hh : ∀ k a b c d : ℕ, b+2*c = k → a+b+c+d = m → term a b c d ∈ S by
    exact hh _ _ _ _ _ rfl h
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a b c d hk ht
    by_cases hc : c < 2
    · by_cases hb : b < 2
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(a,b,c,d), hb, hc, ht⟩, rfl⟩)
      · have h₁ := ih ((b-2)+2*c) (by omega) (a+1) (b-2) c (d+1) rfl (by omega)
        have hR : term a (b-2) c d * firstEquation ∈ S := by
          apply Submodule.mem_sup_left
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(0 : Fin 2), rfl⟩)
        have he : term a b c d =
            term (a+1) (b-2) c (d+1) + term a (b-2) c d * firstEquation := by
          have hb' : (b-2)+2 = b := by omega
          unfold firstEquation term
          conv_lhs => rw [← hb']
          simp only [pow_add]
          ring
        rw [he]
        exact S.add_mem h₁ hR
    · have h₁ := ih ((b+1)+2*(c-2)) (by omega) a (b+1) (c-2) (d+1) rfl (by omega)
      have h₂ := ih ((b+1)+2*(c-2)) (by omega) (a+1) (b+1) (c-2) d rfl (by omega)
      have h₃ := ih (b+2*(c-2)) (by omega) (a+2) b (c-2) d rfl (by omega)
      have hR : term a b (c-2) d * secondEquation τ ∈ S := by
        apply Submodule.mem_sup_left
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(1 : Fin 2), rfl⟩)
      have he : term a b c d =
          term a (b+1) (c-2) (d+1) + cubicA τ • term (a+1) (b+1) (c-2) d +
            cubicB τ • term (a+2) b (c-2) d + term a b (c-2) d * secondEquation τ := by
        have hc' : (c-2)+2 = c := by omega
        unfold secondEquation term
        conv_lhs => rw [← hc']
        simp only [pow_add, Algebra.smul_def, algebraMap_eq]
        ring
      rw [he]
      exact S.add_mem (S.add_mem (S.add_mem h₁ (S.smul_mem _ h₂)) (S.smul_mem _ h₃)) hR

private theorem reduce_homogeneous (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsHomogeneous m) : p ∈
      (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m)) := by
  classical
  nth_rw 1 [← p.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro s hs
  have ht := hp.degree_eq_sum_deg_support hs
  rw [Finset.sum_subset (Finset.subset_univ s.support) (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj),
    Fin.sum_univ_four] at ht
  rw [monomial_eq]
  have hprod : (s.prod fun i n ↦ MvPolynomial.X i ^ n : Polynomial) =
      term (s 0) (s 1) (s 2) (s 3) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, term]
  rw [hprod, ← algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (reduce_term τ m (s 0) (s 1) (s 2) (s 3) ht.symm)

private theorem normal_evaluations_independent (τ : UpperHalfPlane) (m : ℕ) :
    LinearIndependent ℂ (fun u : NormalExponent m ↦ evaluate τ (normalMonomial u)) := by
  let d : Data := ⟨4, by decide, τ, τ.im_pos⟩
  let F (u : NormalExponent m) : ThetaPiece d m :=
    ⟨evaluate τ (normalMonomial u), evaluate_mem τ
      (by simpa only [normalMonomial, u.property.2.2] using
        term_homogeneous u.val.1 u.val.2.1 u.val.2.2.1 u.val.2.2.2)⟩
  have ho (u : NormalExponent m) :
      meromorphicOrderAt (F u).val (pole τ) = ↑((4*m : ℕ) - (2*(u.val.2.1 : ℤ)+3*u.val.2.2.1+4*u.val.2.2.2)) := by
    change meromorphicOrderAt (evaluate τ (normalMonomial u)) (pole τ) = _
    have h := u.property.2.2
    rw [normalMonomial, term_evaluate τ m _ _ _ _ h (by omega),
      monomialSection_order _ _ _ _ _ (pole_is_zero τ), WithTop.coe_inj]
    push_cast
    ring
  have hl := theta_linearIndependent_of_order F (pole τ)
    (fun u ↦ by rw [ho]; exact WithTop.coe_ne_top)
    (fun u v he ↦ by
      change meromorphicOrderAt (F u).val (pole τ) = meromorphicOrderAt (F v).val (pole τ) at he
      rw [ho, ho, WithTop.coe_inj] at he
      have hu := u.property
      have hv := v.property
      have hc : u.val.2.2.1 = v.val.2.2.1 := by omega
      have hb : u.val.2.1 = v.val.2.1 := by omega
      have hd : u.val.2.2.2 = v.val.2.2.2 := by omega
      apply Subtype.ext
      exact Prod.ext (by omega) (Prod.ext hb (Prod.ext hc hd)))
  exact hl.map' (ThetaPiece d m).subtype (by simp)

private theorem homogeneous_eq_zero (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsHomogeneous m) (he : evaluate τ p = 0) : p ∈ relationIdeal τ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (reduce_homogeneous τ m p hp)
  have hue : evaluate τ u = 0 := RingHom.mem_ker.mp (relationIdeal_le_ker τ hu)
  have hve : evaluate τ v = 0 := by simpa only [map_add, hue, zero_add] using he
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have hc : Finsupp.linearCombination ℂ (fun j : NormalExponent m ↦ evaluate τ (normalMonomial j)) c = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      MvPolynomial.eval₂Hom_smul, algebraMap_smul] using hve
  have hz : c = 0 := (linearIndependent_iff.mp (normal_evaluations_independent τ m)) c hc
  change u + Finsupp.linearCombination ℂ _ c ∈ _
  rw [hz, map_zero, add_zero]
  exact hu

private theorem evaluation_kernel (τ : UpperHalfPlane) :
    RingHom.ker (evaluate τ) = Ideal.span (Set.range (equations τ)) := by
  apply le_antisymm ?_ (relationIdeal_le_ker τ)
  intro p hp
  let M := Finset.range (p.totalDegree+1)
  have he : ∑ m ∈ M, homogeneousComponent m p = p := sum_homogeneousComponent p
  have hs : ∑ m ∈ M, evaluate τ (homogeneousComponent m p) = 0 := by
    rw [← map_sum, he]
    exact hp
  have hh := sum_theta_sections_eq_zero 4 (by decide) τ M
    (fun m ↦ evaluate τ (homogeneousComponent m p))
    (fun m _ ↦ evaluate_mem τ (homogeneousComponent_isHomogeneous _ _)) hs
  rw [← he]
  exact Ideal.sum_mem _ (fun m hm ↦ homogeneous_eq_zero τ m _
    (homogeneousComponent_isHomogeneous _ _) (hh m hm))

/-- The intersection of two quadrics in the order-four coordinates. -/
@[no_expose] def thetaCone (d : Data) (hn : d.n = 4) : ThetaCone d 4 2 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  refine ⟨by decide, 1, fun _ ↦ Nat.one_pos, generators τ, equations τ, fun _ ↦ 2,
    equations_homogeneous τ, ⟨evaluation_kernel τ, ?_⟩⟩
  intro m
  simpa [hn] using image_homogeneous τ m

theorem thetaCone_weights (d : Data) (hn : d.n = 4) :
    List.ofFn (thetaCone d hn).w = [1,1,1,1] ∧ List.ofFn (thetaCone d hn).e = [2,2] := ⟨rfl,rfl⟩

theorem thetaCone_common_degree (d : Data) (hn : d.n = 4) (j : Fin 2) :
    (thetaCone d hn).e j = 2 := by rfl

theorem thetaCone_coordinate_formulas (d : Data) (hn : d.n = 4) :
    let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
    (thetaCone d hn).w = 1 ∧
    (thetaCone d hn).x =
      ![(monomialSection τ 4 0 0 (by decide)).val, (monomialSection τ 4 1 0 (by decide)).val,
        (monomialSection τ 4 0 1 (by decide)).val, (monomialSection τ 4 2 0 (by decide)).val] := by
  exact ⟨rfl,rfl⟩

theorem thetaCone_relations_eval (d : Data) (hn : d.n = 4) (y : Fin 4 → ℂ) :
    let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
    MvPolynomial.eval y ((thetaCone d hn).R 0) = y 1 ^ 2 - y 0 * y 3 ∧
    MvPolynomial.eval y ((thetaCone d hn).R 1) =
      y 2 ^ 2 - y 1 * y 3 - cubicA τ * y 0 * y 1 - cubicB τ * y 0 ^ 2 := by
  exact ⟨by simp [thetaCone,equations,firstEquation,term],
    by simp [thetaCone,equations,secondEquation,term,mul_assoc]⟩

theorem thetaCone_relations_independent (d : Data) (hn : d.n = 4) :
    LinearIndependent ℂ (thetaCone d hn).R := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h₀ := congrArg (eval (![0,1,0,0] : Fin 4 → ℂ)) ha
  have h₁ := congrArg (eval (![0,0,1,0] : Fin 4 → ℂ)) ha
  fin_cases i
  · simpa [Fin.sum_univ_two,thetaCone,equations,firstEquation,secondEquation,term,← C_mul'] using h₀
  · simpa [Fin.sum_univ_two,thetaCone,equations,firstEquation,secondEquation,term,← C_mul'] using h₁

theorem exists_thetaCone_degree_four (d : Data) (hn : d.n = 4) : Nonempty (ThetaCone d 4 2) :=
  ⟨thetaCone d hn⟩

theorem thetaCone_pderiv_at_theta_zero (d : Data) (hn : d.n = 4) (z : ℂ)
    (hz : thetaOne ⟨d.τ,d.hτ⟩ z = 0) :
    let D := thetaCone d hn
    let J (j : Fin 2) (i : Fin 4) := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z
    J 0 0 * J 1 1 - J 0 1 * J 1 0 ≠ 0 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  have hZ (i : Fin 4) (hi : i ≠ 3) : generators τ i z = 0 := by
    have hOrd : 0 < meromorphicOrderAt (generators τ i) z := by
      fin_cases i
      · change 0 < meromorphicOrderAt (monomialSection τ 4 0 0 (by decide)).val z
        rw [monomialSection_order _ _ _ _ _ hz]; norm_num
      · change 0 < meromorphicOrderAt (monomialSection τ 4 1 0 (by decide)).val z
        rw [monomialSection_order _ _ _ _ _ hz]; norm_num
      · change 0 < meromorphicOrderAt (monomialSection τ 4 0 1 (by decide)).val z
        rw [monomialSection_order _ _ _ _ _ hz]; norm_num
      · exact (hi rfl).elim
    have hA := (TauCeti.mem_thetaSections_iff.mp (generators_mem τ i)).1 z
    exact tendsto_nhds_unique hA.continuousAt.continuousWithinAt (tendsto_zero_of_meromorphicOrderAt_pos hOrd)
  have hOrd : meromorphicOrderAt (generators τ 3) z = 0 := by
    change meromorphicOrderAt (monomialSection τ 4 2 0 (by decide)).val z = 0
    rw [monomialSection_order _ _ _ _ _ hz]; norm_num
  have h3 : generators τ 3 z ≠ 0 := by
    have hA := (TauCeti.mem_thetaSections_iff.mp (generators_mem τ 3)).1.analyticAt z
    obtain ⟨a,ha,hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hA.meromorphicAt hOrd
    rwa [tendsto_nhds_unique hA.continuousAt.continuousWithinAt hl]
  change evaluate τ (pderiv 0 (equations τ 0)) z * evaluate τ (pderiv 1 (equations τ 1)) z -
    evaluate τ (pderiv 1 (equations τ 0)) z * evaluate τ (pderiv 0 (equations τ 1)) z ≠ 0
  repeat rw [evaluate_functions_at]
  norm_num [equations,firstEquation,secondEquation,term,pderiv_mul,Derivation.leibniz_pow,hZ 0 (by decide),
    hZ 1 (by decide),hZ 2 (by decide)]
  exact h3

end FormalNeighborhoods.QuarticPresentation
