module

public import FormalNeighborhoods.Theta.Bracket.SmallHeights
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.Complex.Theta.Vanishing
import Mathlib.Algebra.Polynomial.Roots

/-! # The plane Weierstrass equation of the degree-three theta ring -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
namespace CubicPresentation

open EllipticPoleBasis Filter
open scoped Topology

/-- The polynomial ring in the three homogeneous coordinates of the cubic. -/
abbrev Polynomial := MvPolynomial (Fin 3) ℂ

/-- The order-three theta sections giving the projective coordinates on the cubic. -/
def sectionAt (τ : UpperHalfPlane) (i : Fin 3) : TauCeti.thetaSections 3 τ 0 0 :=
  ![monomialSection τ 3 0 0 (by decide), monomialSection τ 3 1 0 (by decide),
    monomialSection τ 3 0 1 (by decide)] i

/-- The scalar entire functions underlying the three order-three theta sections. -/
def coordinates (τ : UpperHalfPlane) (i : Fin 3) : ℂ → ℂ :=
  (sectionAt τ i).val

open MvPolynomial in
/-- The homogeneous equation in the order-three Weierstrass coordinates. -/
def equation (τ : UpperHalfPlane) : Polynomial :=
  X 0 * X 2 ^ 2 - X 1 ^ 3 - C (cubicA τ) * X 0 ^ 2 * X 1 - C (cubicB τ) * X 0 ^ 3

theorem equation_homogeneous (τ : UpperHalfPlane) : (equation τ).IsHomogeneous 3 := by
  unfold equation
  exact (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).mul
    ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow 2)).sub
    ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow 3)).sub
    (((MvPolynomial.isHomogeneous_C (Fin 3) (cubicA τ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 2)).mul
      (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3))) |>.sub
    ((MvPolynomial.isHomogeneous_C (Fin 3) (cubicB τ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow 3))

/-- Evaluate a polynomial in the cubic coordinates at the three order-three theta functions. -/
abbrev evaluate (τ : UpperHalfPlane) : Polynomial →+* (ℂ → ℂ) :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (ℂ → ℂ)) (coordinates τ)

theorem evaluate_at (τ : UpperHalfPlane) (p : Polynomial) (z : ℂ) :
    evaluate τ p z = MvPolynomial.eval (fun i ↦ coordinates τ i z) p := by
  let ez : (ℂ → ℂ) →+* ℂ := Pi.evalRingHom _ z
  change (ez.comp (evaluate τ)) p = _
  rw [MvPolynomial.comp_eval₂Hom]
  rfl

theorem differentiable_evaluate (τ : UpperHalfPlane) (p : Polynomial) :
    Differentiable ℂ (evaluate τ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval₂Hom_C]
    exact (differentiable_const c : Differentiable ℂ (fun _ : ℂ ↦ c))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hi := (TauCeti.mem_thetaSections_iff.mp (sectionAt τ i).property).1
    simpa only [map_mul, MvPolynomial.eval₂Hom_X', coordinates] using hp.mul hi

theorem evaluate_eq_off (τ : UpperHalfPlane) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (he : ∀ z, thetaOne τ z ≠ 0 → f z = g z) : f = g := by
  obtain ⟨w, hw⟩ := (thetaOne_eventually_ne_zero τ (pole τ)).exists
  have heq : f =ᶠ[𝓝 w] g := by
    filter_upwards [(thetaOne_analytic τ w).continuousAt.eventually_ne hw] with z hz
    exact he z hz
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  exact hfa.eq_of_eventuallyEq (fun z _ ↦ hg.analyticAt z) heq

theorem coordinates₀ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    coordinates τ 0 z = thetaOne τ z ^ 3 := by
  change (monomialSection τ 3 0 0 (by decide)).val z = _
  rw [monomialSection_apply τ 3 0 0 (by decide) hz]
  simp [monomial]

theorem coordinates₁ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    coordinates τ 1 z = thetaOne τ z ^ 3 * X τ z := by
  change (monomialSection τ 3 1 0 (by decide)).val z = _
  rw [monomialSection_apply τ 3 1 0 (by decide) hz]
  simp [monomial]

theorem coordinates₂ (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    coordinates τ 2 z = thetaOne τ z ^ 3 * Y τ z := by
  change (monomialSection τ 3 0 1 (by decide)).val z = _
  rw [monomialSection_apply τ 3 0 1 (by decide) hz]
  simp [monomial]

theorem evaluate_equation (τ : UpperHalfPlane) : evaluate τ (equation τ) = 0 := by
  apply evaluate_eq_off τ (differentiable_evaluate τ _) (differentiable_const 0)
  intro z hz
  rw [evaluate_at]
  simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    coordinates₀ τ hz, coordinates₁ τ hz, coordinates₂ τ hz]
  linear_combination thetaOne τ z ^ 9 * cubic_equation τ hz

theorem evaluate_mem_sections (τ : UpperHalfPlane) {p : Polynomial} {m : ℕ}
    (hp : p.IsHomogeneous m) : evaluate τ p ∈ TauCeti.thetaSections (3*m) τ 0 0 := by
  apply TauCeti.mem_thetaSections_iff.mpr
  refine ⟨differentiable_evaluate τ p, ?_, ?_⟩
  · intro z
    simp only [evaluate_at, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    congr 2
    funext j
    have hj := (TauCeti.mem_thetaSections_iff.mp (sectionAt τ j).property).2.1 z
    simpa [coordinates] using hj
  · intro z
    let a : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I * 3 * τ - 2*Real.pi*Complex.I*3*z)
    have hshift : (fun i ↦ coordinates τ i (z+τ)) = a • (fun i ↦ coordinates τ i z) := by
      funext i
      have hi := (TauCeti.mem_thetaSections_iff.mp (sectionAt τ i).property).2.2 z
      simpa [coordinates, a, neg_mul] using hi
    rw [evaluate_at, evaluate_at, hshift, hp.eval_smul]
    congr 1
    dsimp only [a]
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring

private def sectionMonomial (a b c : ℕ) : Polynomial :=
  MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c

private theorem sectionMonomial_homogeneous (a b c : ℕ) :
    (sectionMonomial a b c).IsHomogeneous (a+b+c) := by
  unfold sectionMonomial
  simpa only [one_mul] using
    (((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow a).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow b)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow c)

private theorem sectionMonomial_evaluate (τ : UpperHalfPlane) (a b c : ℕ) :
    evaluate τ (sectionMonomial a b c) =
      (monomialSection τ (3*(a+b+c)) b c (by omega)).val := by
  apply evaluate_eq_off τ (differentiable_evaluate τ _)
    (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
  intro z hz
  rw [evaluate_at, monomialSection_apply _ _ _ _ _ hz]
  simp only [sectionMonomial, map_mul, map_pow, MvPolynomial.eval_X,
    coordinates₀ τ hz, coordinates₁ τ hz, coordinates₂ τ hz, monomial, Pi.mul_apply, Pi.pow_apply,
    mul_pow, ← pow_mul, Nat.mul_add, pow_add]
  ring

/-- Every admissible pole order is realized by a monomial of the specified degree. -/
private theorem cubic_exponents {m r : ℕ} (hr : r ≤ 3*m) (hr' : r ≠ 1) :
    ∃ a b c : ℕ, b < 3 ∧ a+b+c = m ∧ 2*b+3*c = r := by
  let b := (3-r%3)%3
  let c := (r-2*b)/3
  refine ⟨m-b-c, b, c, ?_, ?_, ?_⟩ <;> dsimp only [b, c] <;> omega

/-- Evaluation of degree-m homogeneous polynomials is onto the level-3m theta sections. -/
theorem image_homogeneous (τ : UpperHalfPlane) (m : ℕ) :
    evaluate τ '' (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ m : Set _) =
      (TauCeti.thetaSections (3*m) τ 0 0 : Set _) := by
  classical
  ext f
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact evaluate_mem_sections τ hp
  · intro hf
    let d : Data := ⟨3, by decide, τ, τ.im_pos⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨q, rfl⟩ := (TauCeti.mem_thetaSections_zero_iff_const τ.im_pos.ne'
        ⟨0, Int.cast_zero⟩ ⟨0, Int.cast_zero⟩).mp hf
      exact ⟨MvPolynomial.C q, MvPolynomial.isHomogeneous_C (Fin 3) q, MvPolynomial.eval₂Hom_C _ _ q⟩
    let f' : ThetaPiece d m := ⟨f, hf⟩
    have hex (i : Fin (3*m)) : ∃ a b c : ℕ, b < 3 ∧ a+b+c = m ∧ 2*b+3*c = poleIndex i :=
      cubic_exponents (poleIndex_le i) (poleIndex_ne_one i)
    choose a b c hb hm' hi using hex
    let V (i : Fin (3*m)) : ThetaPiece d m :=
      monomialSection τ (3*m) (b i) (c i) ((hi i).trans_le (poleIndex_le i))
    have hord (i : Fin (3*m)) :
        meromorphicOrderAt (V i).val (pole τ) = ↑((3*m : ℕ) - (poleIndex i : ℤ)) := by
      dsimp only [V]
      rw [monomialSection_order _ _ _ _ _ (pole_is_zero τ), ← hi i]
      push_cast
      ring
    have hl := theta_linearIndependent_of_order V (pole τ)
      (fun i ↦ by rw [hord]; exact WithTop.coe_ne_top)
      (fun i j he ↦ by
        change meromorphicOrderAt (V i).val (pole τ) = meromorphicOrderAt (V j).val (pole τ) at he
        rw [hord, hord, WithTop.coe_inj] at he
        exact poleIndex_injective (by omega))
    have hn : 0 < 3*m := Nat.mul_pos (by decide) hm
    have : FiniteDimensional ℂ (ThetaPiece d m) :=
      Module.Finite.of_basis (TauCeti.thetaSectionsBasis hn τ.im_pos 0 0)
    let T := basisOfLinearIndependentOfCardEqFinrank' V hl
      (by simp [ThetaPiece, d, TauCeti.finrank_thetaSections hn τ.im_pos])
    have hT (i : Fin (3*m)) : T i = V i := by
      simp only [T, coe_basisOfLinearIndependentOfCardEqFinrank']
    let p (i : Fin (3*m)) := sectionMonomial (a i) (b i) (c i)
    have hph (i : Fin (3*m)) : (p i).IsHomogeneous m :=
      hm' i ▸ sectionMonomial_homogeneous (a i) (b i) (c i)
    have hpe (i : Fin (3*m)) : evaluate τ (p i) = (T i).val := by
      rw [hT]
      dsimp only [p]
      rw [sectionMonomial_evaluate]
      apply evaluate_eq_off τ
        (TauCeti.mem_thetaSections_iff.mp (monomialSection τ _ _ _ _).property).1
        (TauCeti.mem_thetaSections_iff.mp (V i).property).1
      intro z hz
      dsimp only [V]
      rw [monomialSection_apply _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz, hm' i]
    refine ⟨∑ i, T.repr f' i • p i, ?_, ?_⟩
    · apply Submodule.sum_mem
      intro i _
      exact Submodule.smul_mem _ _ (hph i)
    · simp only [map_sum, MvPolynomial.eval₂Hom_smul,
        algebraMap_smul, hpe]
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (T.sum_repr f')


private theorem thetaFactor_power (n m : ℕ) (τ : UpperHalfPlane) (k : ℤ) (z : ℂ) :
    TauCeti.thetaFactor ((n*m : ℕ) : ℤ) τ 0 0 0 k z =
      TauCeti.thetaFactor n τ 0 0 0 k z ^ m := by
  rw [TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, ← Complex.exp_natCast_mul]
  congr 1
  simp only [Int.cast_natCast, Complex.ofReal_zero, mul_zero, add_zero, zero_sub, Int.cast_mul, Nat.cast_mul]
  ring

private theorem thetaFactor_norm (n : ℕ) (τ : UpperHalfPlane) (k : ℕ) (z : ℂ) :
    ‖TauCeti.thetaFactor n τ 0 0 0 k z‖ =
      Real.exp (Real.pi * n * (k : ℝ)^2 * τ.im + 2*Real.pi*n*k*z.im) := by
  rw [TauCeti.thetaFactor_def, Complex.norm_exp]
  congr 1
  simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, pow_two]

private theorem thetaFactor_injective (n : ℕ) (hn : 0 < n) (τ : UpperHalfPlane) (z : ℂ)
    (hz : 0 < z.im) : Function.Injective (fun k : ℕ ↦ TauCeti.thetaFactor n τ 0 0 0 k z) := by
  suffices h : StrictMono (fun k : ℕ ↦ ‖TauCeti.thetaFactor n τ 0 0 0 k z‖) from
    fun _ _ he ↦ h.injective (congrArg norm he)
  intro k l hkl
  dsimp only
  rw [thetaFactor_norm, thetaFactor_norm, Real.exp_lt_exp]
  have hkl' : (k : ℝ) < l := by exact_mod_cast hkl
  have hkl'' : (k : ℝ)^2 ≤ (l : ℝ)^2 := by gcongr
  exact add_lt_add_of_le_of_lt (by gcongr) (by gcongr)

open scoped BigOperators in
/-- A finite sum of theta sections of distinct heights has a unique decomposition. -/
theorem sum_theta_sections_eq_zero (n : ℕ) (hn : 0 < n) (τ : UpperHalfPlane)
    (M : Finset ℕ) (f : ℕ → ℂ → ℂ)
    (hf : ∀ m ∈ M, f m ∈ TauCeti.thetaSections (n*m) τ 0 0)
    (hs : ∑ m ∈ M, f m = 0) : ∀ m ∈ M, f m = 0 := by
  have hsum (z : ℂ) (hz : 0 < z.im) (m : ℕ) (hm : m ∈ M) : f m z = 0 := by
    let P : _root_.Polynomial ℂ := ∑ m ∈ M, _root_.Polynomial.C (f m z) * _root_.Polynomial.X ^ m
    have hr (k : ℕ) : P.IsRoot (TauCeti.thetaFactor n τ 0 0 0 k z) := by
      rw [_root_.Polynomial.IsRoot]
      change _root_.Polynomial.evalRingHom (TauCeti.thetaFactor n τ 0 0 0 k z) P = 0
      simp only [P, map_sum, map_mul, map_pow, _root_.Polynomial.coe_evalRingHom, _root_.Polynomial.eval_C, _root_.Polynomial.eval_X]
      have h := congrFun hs (z+(k : ℂ)*τ)
      simp only [Finset.sum_apply, Pi.zero_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      calc
        _ = TauCeti.thetaFactor ((n*j : ℕ) : ℤ) τ 0 0 0 k z * f j z := by
          rw [thetaFactor_power]
          ring
        _ = _ := by
          simpa using (TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections (hf j hj) 0 (k : ℤ) z).symm
    have hP : P = 0 := _root_.Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.infinite_range_of_injective (thetaFactor_injective n hn τ z hz)).mono
        (by rintro _ ⟨k, rfl⟩; exact hr k))
    have hc : P.coeff m = f m z := by
      dsimp only [P]
      rw [_root_.Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
      · simp
      · intro j hj hjne
        simp [Ne.symm hjne]
      · simp [hm]
    rw [← hc, hP, _root_.Polynomial.coeff_zero]
  intro m hm
  let F : AnalyticOnNhd ℂ (f m) Set.univ := fun z _ ↦
    (TauCeti.mem_thetaSections_iff.mp (hf m hm)).1.analyticAt z
  have he : f m =ᶠ[𝓝 Complex.I] 0 := by
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds (show 0 < Complex.I.im by simp))]
      with z hz
    exact hsum z hz m hm
  exact F.eq_of_eventuallyEq (fun z _ ↦ analyticAt_const) he


private def NormalExponent (m : ℕ) :=
  {u : ℕ × ℕ × ℕ // u.2.1 < 3 ∧ u.1 + u.2.1 + u.2.2 = m}

private instance normalExponentFintype (m : ℕ) : Fintype (NormalExponent m) :=
  Fintype.ofInjective
    (fun u ↦ ((⟨u.val.1, by have := u.property.2; omega⟩ : Fin (m+1)),
      (⟨u.val.2.1, u.property.1⟩ : Fin 3),
      (⟨u.val.2.2, by have := u.property.2; omega⟩ : Fin (m+1))))
    (by
      intro u v he
      apply Subtype.ext
      exact Prod.ext (congrArg (fun x ↦ x.1.val) he)
        (Prod.ext (congrArg (fun x ↦ x.2.1.val) he) (congrArg (fun x ↦ x.2.2.val) he)))

private def normalMonomial {m : ℕ} (u : NormalExponent m) : Polynomial :=
  sectionMonomial u.val.1 u.val.2.1 u.val.2.2

private def relationIdeal (τ : UpperHalfPlane) : Ideal Polynomial :=
  Ideal.span {equation τ}

private theorem relationIdeal_le_ker (τ : UpperHalfPlane) :
    relationIdeal τ ≤ RingHom.ker (evaluate τ) :=
  Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (evaluate_equation τ)))

private theorem reduce_sectionMonomial (τ : UpperHalfPlane) (m : ℕ) (a b c : ℕ)
    (ht : a+b+c = m) : sectionMonomial a b c ∈
      (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m)) := by
  let S := (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m))
  change sectionMonomial a b c ∈ S
  induction b using Nat.strong_induction_on generalizing a c with
  | ind b ih =>
    by_cases hb : b < 3
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(a,b,c), hb, ht⟩, rfl⟩)
    · have h₁ := ih (b-3) (by omega) (a+1) (c+2) (by omega)
      have h₂ := ih (b-2) (by omega) (a+2) c (by omega)
      have h₃ := ih (b-3) (by omega) (a+3) c (by omega)
      have hR : sectionMonomial a (b-3) c * equation τ ∈ S := by
        apply Submodule.mem_sup_left
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      have he : sectionMonomial a b c =
          sectionMonomial (a+1) (b-3) (c+2) - cubicA τ • sectionMonomial (a+2) (b-2) c -
            cubicB τ • sectionMonomial (a+3) (b-3) c -
            sectionMonomial a (b-3) c * equation τ := by
        have hSub : b-2 = (b-3)+1 := by omega
        have hb' : (b-3)+3 = b := by omega
        unfold sectionMonomial equation
        conv_lhs => rw [← hb']
        simp only [hSub, pow_add, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        ring
      rw [he]
      exact S.sub_mem (S.sub_mem (S.sub_mem h₁ (S.smul_mem _ h₂)) (S.smul_mem _ h₃)) hR

private theorem reduce_homogeneous (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsHomogeneous m) : p ∈
      (relationIdeal τ).restrictScalars ℂ ⊔ Submodule.span ℂ (Set.range (@normalMonomial m)) := by
  classical
  nth_rw 1 [← p.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro s hs
  have ht := hp.degree_eq_sum_deg_support hs
  rw [Finset.sum_subset (Finset.subset_univ s.support) (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj),
    Fin.sum_univ_three] at ht
  rw [MvPolynomial.monomial_eq]
  have hprod : (s.prod fun i e ↦ MvPolynomial.X i ^ e : Polynomial) =
      sectionMonomial (s 0) (s 1) (s 2) := by
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three, sectionMonomial]
  rw [hprod, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (reduce_sectionMonomial τ m (s 0) (s 1) (s 2) ht.symm)

private theorem normalMonomial_evaluations_independent (τ : UpperHalfPlane) (m : ℕ) :
    LinearIndependent ℂ (fun u : NormalExponent m ↦ evaluate τ (normalMonomial u)) := by
  let d : Data := ⟨3, by decide, τ, τ.im_pos⟩
  let F (u : NormalExponent m) : ThetaPiece d m :=
    ⟨evaluate τ (normalMonomial u), evaluate_mem_sections τ
      (by simpa only [normalMonomial, u.property.2] using sectionMonomial_homogeneous u.val.1 u.val.2.1 u.val.2.2)⟩
  have ho (u : NormalExponent m) :
      meromorphicOrderAt (F u).val (pole τ) = ↑(3*(u.val.1 : ℤ)+(u.val.2.1 : ℤ)) := by
    change meromorphicOrderAt (evaluate τ (normalMonomial u)) (pole τ) = _
    rw [normalMonomial, sectionMonomial_evaluate,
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
      apply Subtype.ext
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  exact hl.map' (ThetaPiece d m).subtype (by simp)

private theorem evaluate_homogeneous_eq_zero (τ : UpperHalfPlane) (m : ℕ) (p : Polynomial)
    (hp : p.IsHomogeneous m) (he : evaluate τ p = 0) : p ∈ relationIdeal τ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (reduce_homogeneous τ m p hp)
  have hue : evaluate τ u = 0 := RingHom.mem_ker.mp (relationIdeal_le_ker τ hu)
  have hve : evaluate τ v = 0 := by simpa only [map_add, hue, zero_add] using he
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  have hc : Finsupp.linearCombination ℂ (fun j : NormalExponent m ↦ evaluate τ (normalMonomial j)) c = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      MvPolynomial.eval₂Hom_smul, algebraMap_smul] using hve
  have hz : c = 0 := (linearIndependent_iff.mp (normalMonomial_evaluations_independent τ m)) c hc
  change u + Finsupp.linearCombination ℂ _ c ∈ _
  rw [hz, map_zero, add_zero]
  exact hu


/-- The single Weierstrass equation generates the kernel of evaluation. -/
theorem evaluation_kernel (τ : UpperHalfPlane) :
    RingHom.ker (evaluate τ) = Ideal.span {equation τ} := by
  apply le_antisymm ?_ (relationIdeal_le_ker τ)
  intro p hp
  let M := Finset.range (p.totalDegree+1)
  have he : ∑ m ∈ M, MvPolynomial.homogeneousComponent m p = p := by
    exact MvPolynomial.sum_homogeneousComponent p
  have hs : ∑ m ∈ M, evaluate τ (MvPolynomial.homogeneousComponent m p) = 0 := by
    rw [← map_sum, he]
    exact hp
  have hh := sum_theta_sections_eq_zero 3 (by decide) τ M
    (fun m ↦ evaluate τ (MvPolynomial.homogeneousComponent m p))
    (fun m _ ↦ evaluate_mem_sections τ (MvPolynomial.homogeneousComponent_isHomogeneous _ _)) hs
  rw [← he]
  exact Ideal.sum_mem _ (fun m hm ↦ evaluate_homogeneous_eq_zero τ m _
    (MvPolynomial.homogeneousComponent_isHomogeneous _ _) (hh m hm))

/-- The cubic presentation in the order-three Weierstrass coordinates. -/
@[no_expose] def thetaCone (d : Data) (hn : d.n = 3) : ThetaCone d 3 1 := by
  let t : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  refine ⟨by decide, 1, fun _ ↦ Nat.one_pos, coordinates t, fun _ ↦ equation t,
    fun _ ↦ 3, fun _ ↦ equation_homogeneous t, ⟨?_,?_⟩⟩
  · rw [evaluation_kernel t]
    simp
  · intro m
    simpa [hn] using image_homogeneous t m

theorem thetaCone_weights (d : Data) (hn : d.n = 3) :
    List.ofFn (thetaCone d hn).w = [1,1,1] ∧ List.ofFn (thetaCone d hn).e = [3] := ⟨rfl,rfl⟩

theorem thetaCone_common_degree (d : Data) (hn : d.n = 3) (j : Fin 1) :
    (thetaCone d hn).e j = 3 := by rfl

theorem thetaCone_coordinates (d : Data) (hn : d.n = 3) :
    (thetaCone d hn).x = coordinates ⟨d.τ,d.hτ⟩ := by rfl

theorem thetaCone_equation (d : Data) (hn : d.n = 3) :
    (thetaCone d hn).R 0 = equation ⟨d.τ,d.hτ⟩ := by rfl

theorem thetaCone_relations_independent (d : Data) (hn : d.n = 3) :
    LinearIndependent ℂ (thetaCone d hn).R := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h₀ := congrArg (MvPolynomial.eval (![1,0,0] : Fin 3 → ℂ)) ha
  have h₁ := congrArg (MvPolynomial.eval (![1,0,1] : Fin 3 → ℂ)) ha
  simp only [Fin.sum_univ_one,thetaCone, ← MvPolynomial.C_mul', map_mul, MvPolynomial.eval_C,
    map_zero] at h₀ h₁
  have e₀ : MvPolynomial.eval (![1,0,0] : Fin 3 → ℂ) (equation ⟨d.τ,d.hτ⟩) =
      -cubicB ⟨d.τ,d.hτ⟩ := by norm_num [equation]
  have e₁ : MvPolynomial.eval (![1,0,1] : Fin 3 → ℂ) (equation ⟨d.τ,d.hτ⟩) =
      1-cubicB ⟨d.τ,d.hτ⟩ := by norm_num [equation]
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  linear_combination h₁-h₀

theorem exists_thetaCone_degree_three (d : Data) (hn : d.n = 3) : Nonempty (ThetaCone d 3 1) :=
  ⟨thetaCone d hn⟩

end CubicPresentation
end FormalNeighborhoods
