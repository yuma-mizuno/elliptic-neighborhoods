module

public import FormalNeighborhoods.DegreeNine.Shadow.Inversion
public import FormalNeighborhoods.DegreeNine.Modular.Translation
import FormalNeighborhoods.DegreeNine.Theta.Unary
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.Product
import TauCeti.NumberTheory.ModularForms.ThetaSeries.PrincipalCongruence
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cubic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality

/-!
# Scalar half-integral modularity of the unary theta kernels

Orthogonal sums with the degree-two lattice give the scalar automorphy law.
The orthogonal square gives boundedness at every cusp by taking square roots
of the weight-one bound.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open UpperHalfPlane CongruenceSubgroup ZLattice WithLp
open scoped Pointwise Manifold MatrixGroups ModularForm RealInnerProductSpace

private abbrev realBasis := OrthonormalBasis.singleton Unit ℝ
private abbrev realIntegers := Submodule.span ℤ (Set.range realBasis)
private abbrev rankOne (D : ℕ) := Real.sqrt D • realIntegers

private theorem sqrt_nat_ne_zero (D : ℕ) [NeZero D] : Real.sqrt D ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))

private instance sqrtNeZero (D : ℕ) [NeZero D] : NeZero (Real.sqrt D) := ⟨sqrt_nat_ne_zero D⟩

private def latticeEquivInt (D : ℕ) [NeZero D] : ℤ ≃ rankOne D :=
  (Equiv.funUnique Unit ℤ).symm.trans <| realBasis.latticeEquiv.toEquiv.trans <|
    (Submodule.equivMapOfInjective (DistribSMul.toLinearMap ℤ ℝ (Real.sqrt D))
      (smul_right_injective ℝ (sqrt_nat_ne_zero D)) realIntegers).toEquiv

private theorem latticeEquivInt_apply (D : ℕ) [NeZero D] (n : ℤ) :
    (latticeEquivInt D n : ℝ) = Real.sqrt D * n := by
  calc
    _ = Real.sqrt D * (realBasis.latticeEquiv (fun _ ↦ n) : ℝ) :=
      Submodule.coe_equivMapOfInjective_apply
        (DistribSMul.toLinearMap ℤ ℝ (Real.sqrt D))
        (smul_right_injective ℝ (sqrt_nat_ne_zero D)) realIntegers _
    _ = _ := by rw [OrthonormalBasis.coe_latticeEquiv]; simp

private abbrev shift (D : ℕ) (h : ℤ) : ℝ := h / Real.sqrt D

private theorem shift_mem_dual (D : ℕ) [NeZero D] (h : ℤ) : shift D h ∈ dual (rankOne D) := by
  rw [mem_dual]
  intro y hy
  obtain ⟨n, hn⟩ := (latticeEquivInt D).surjective ⟨y, hy⟩
  have he := congrArg Subtype.val hn
  rw [latticeEquivInt_apply] at he
  change Real.sqrt D * (n : ℝ) = y at he
  refine ⟨h*n, ?_⟩
  rw [← he]
  simp only [Real.inner_apply, shift, Int.cast_mul]
  field_simp [sqrt_nat_ne_zero D]

private theorem rankOne_even {D : ℕ} (hD : Even D) : IsEven (rankOne D) :=
  (isUnimodular_span_orthonormalBasis realBasis).isIntegral.isEven_sqrt_smul hD

private theorem rankTwo_finrank : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 * 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod]
  simp

private theorem thetaCoset_rankOne (D : ℕ) [NeZero D] (h : ℤ) (τ : ℍ) :
    thetaCoset (rankOne D) (shift D h) τ =
      ∑' n : ℤ, Function.Periodic.qParam 1 ((τ : ℂ) * ((h : ℂ) + D*n)^2 / (2*D)) := by
  rw [thetaCoset_apply, ← (latticeEquivInt D).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [latticeEquivInt_apply, Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (by positivity)
  have he : (shift D h + Real.sqrt D * n)^2 = (((h : ℝ) + D*n)^2 / D) := by
    calc
      _ = (((h : ℝ) + Real.sqrt D ^ 2 * n) / Real.sqrt D)^2 := by
        congr 1
        field_simp [sqrt_nat_ne_zero D]
      _ = _ := by rw [div_pow, hs]
  rw [he]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  congr 1
  ring

private theorem theta_two (τ : ℍ) :
    thetaSeries (rankOne 2) τ = jacobiTheta (2 * (τ : ℂ)) := by
  rw [thetaSeries_smul_span_orthonormalBasis _ (sqrt_nat_ne_zero 2) τ]
  norm_num [Real.sq_sqrt]

private theorem automorphy_sq_principal {N : ℕ} {A : SL(2, ℤ)} (hA : A ∈ Gamma (4*N)) (τ : ℍ) :
    TauCeti.thetaAutomorphy A τ ^ 2 = denom A τ := by
  have h4 : A ∈ Gamma 4 := Gamma_le_Gamma_of_dvd (dvd_mul_right 4 N) hA
  have hd := (Gamma_mem.mp h4).2.2.2
  rw [TauCeti.thetaAutomorphy_sq_of_mem_Gamma0 (Gamma_le_Gamma0 4 h4), hd]
  simp [ModularGroup.denom_apply]

private theorem rankOne_law (D : ℕ) [NeZero D] (hD : Even D) (h : ℤ)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma (4 * level (orthSum (rankOne D) (rankOne 2)))) (τ : ℍ) :
    thetaCoset (rankOne D) (shift D h) (A • τ) * jacobiTheta (2 * (τ : ℂ)) =
      jacobiTheta (2 * ((A • τ : ℍ) : ℂ)) * thetaCoset (rankOne D) (shift D h) τ := by
  let L := orthSum (rankOne D) (rankOne 2)
  let γ : WithLp 2 (ℝ × ℝ) := toLp 2 (shift D h, 0)
  have he : IsEven L := isEven_orthSum_iff.mpr ⟨rankOne_even hD, rankOne_even (by decide)⟩
  have hm : γ ∈ dual L := by
    simpa [L, γ, dual_orthSum, mem_orthSum] using shift_mem_dual D h
  have hA' : A ∈ Gamma (level L) := Gamma_le_Gamma_of_dvd (dvd_mul_left _ 4) hA
  have hs := congrFun (he.thetaCoset_slash_of_mem_Gamma rankTwo_finrank hm hA') τ
  simp [ModularForm.SL_slash_apply, L, γ, theta_two] at hs
  have hh := (mul_inv_eq_iff_eq_mul₀ (denom_ne_zero A τ)).mp hs
  change thetaCoset (rankOne D) (shift D h) (A • τ) * jacobiTheta (2 * ((A • τ : ℍ) : ℂ)) =
    thetaCoset (rankOne D) (shift D h) τ * jacobiTheta (2 * (τ : ℂ)) * denom A τ at hh
  rw [TauCeti.jacobiTheta_two_mul_smul] at hh ⊢
  rw [← automorphy_sq_principal hA τ] at hh
  have hc : TauCeti.thetaAutomorphy A τ * jacobiTheta (2 * (τ : ℂ)) ≠ 0 :=
    mul_ne_zero (TauCeti.thetaAutomorphy_ne_zero _ _) (TauCeti.jacobiTheta_two_mul_ne_zero _)
  apply mul_right_cancel₀ hc
  linear_combination jacobiTheta (2 * (τ : ℂ)) * hh

private theorem rankOne_bounded (D : ℕ) [NeZero D] (hD : Even D) (h : ℤ) :
    TauCeti.HalfIntegralForm.BoundedAtCusps 0 (thetaCoset (rankOne D) (shift D h)) := by
  apply TauCeti.HalfIntegralForm.boundedAtCusps_iff.mpr
  intro A
  let L := orthSum (rankOne D) (rankOne D)
  let γ : WithLp 2 (ℝ × ℝ) := toLp 2 (shift D h, shift D h)
  have he : IsEven L := isEven_orthSum_iff.mpr ⟨rankOne_even hD, rankOne_even hD⟩
  have hm : γ ∈ dual L := by
    simpa [L, γ, dual_orthSum, mem_orthSum] using
      And.intro (shift_mem_dual D h) (shift_mem_dual D h)
  obtain ⟨M, y, hM⟩ := isBoundedAtImInfty_iff.mp
    (he.isBoundedAtImInfty_thetaCoset_slash rankTwo_finrank hm A)
  refine isBoundedAtImInfty_iff.mpr ⟨Real.sqrt M, y, fun z hz ↦ Real.abs_le_sqrt ?_⟩
  rw [Nat.cast_zero, mul_zero, zero_add, ← Real.sqrt_eq_rpow]
  simpa [ModularForm.SL_slash_apply, L, γ, thetaCoset_orthSum, norm_mul, div_eq_mul_inv,
    ← pow_two, Real.sq_sqrt (norm_nonneg _), mul_pow] using hM z hz

private def rankOneForm (D : ℕ) [NeZero D] (hD : Even D) (h : ℤ) :
    TauCeti.HalfIntegralForm 0 (Gamma (4 * level (orthSum (rankOne D) (rankOne 2)))) where
  toFun := thetaCoset (rankOne D) (shift D h)
  holo' := mdifferentiable_thetaCoset _ _
  law' := by
    intro A hA τ
    simpa using rankOne_law D hD h hA τ
  bdd' := rankOne_bounded D hD h

private theorem discriminant_even (a b : ℕ) : Even (a*b*(a+b)) := by
  by_cases ha : Even a
  · exact (ha.mul_right b).mul_right (a+b)
  by_cases hb : Even b
  · exact (hb.mul_left a).mul_right (a+b)
  exact ((Nat.even_add).mpr (iff_of_false ha hb)).mul_left (a*b)

private abbrev chosenResidue {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) (r : Fin (a*b)) :
    Prop :=
  (r.val : ℤ) ≡ i.val [ZMOD a] ∧ (k.val : ℤ) - r.val ≡ j.val [ZMOD b]

private theorem kernel_residue_split {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b))
    (τ : ℍ) [NeZero (a*b*(a+b))] :
    kernel (τ : ℂ) i j k =
      ∑ r : Fin (a*b), if chosenResidue i j k r then
        thetaCoset (rankOne (a*b*(a+b)))
          (shift (a*b*(a+b)) (((a+b : ℕ) : ℤ)*r.val - (a : ℤ)*k.val)) τ else 0 := by
  classical
  let e := Function.Periodic.qParam 1
  let f (l : ℤ) :=
    if l ≡ i.val [ZMOD a] ∧ (k.val : ℤ) - l ≡ j.val [ZMOD b] then
      e ((τ : ℂ) * (((a : ℂ) + b)*l - a*(k.val : ℂ))^2 / (2*a*b*((a : ℂ)+b)))
    else 0
  have hs : HasSum f (kernel (τ : ℂ) i j k) := unary_theta τ τ.im_pos i j k
  rw [← hs.tsum_eq, tsum_int_residues (Nat.mul_pos i.pos j.pos) hs.summable]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hmod (n : ℤ) :
      ((r.val : ℤ) + ((a*b : ℕ) : ℤ)*n ≡ i.val [ZMOD a] ∧
        (k.val : ℤ) - ((r.val : ℤ) + ((a*b : ℕ) : ℤ)*n) ≡ j.val [ZMOD b]) ↔
          chosenResidue i j k r := by
    simp only [chosenResidue, Int.ModEq, Nat.cast_mul]
    rw [show (r.val : ℤ) + (a : ℤ) * b * n = (r.val : ℤ) + (a : ℤ)*(b*n) by ring,
      Int.add_mul_emod_self_left,
      show (k.val : ℤ) - ((r.val : ℤ) + (a : ℤ)*(b*n)) =
        (k.val : ℤ) - r.val + (b : ℤ)*(-(a : ℤ)*n) by ring,
      Int.add_mul_emod_self_left]
  simp only [f, hmod]
  split_ifs with hr
  · rw [thetaCoset_rankOne]
    apply tsum_congr
    intro n
    congr 1
    push_cast
    ring
  · exact tsum_zero

/-- All entries of the shadow at a fixed pair of degrees share a principal level. -/
theorem shadow_common_level (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ N : ℕ, 0 < N ∧ ∀ (i : Fin a) (j : Fin b) (k : Fin (a+b)),
      ∃ f : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N)),
        ∀ τ : UpperHalfPlane, f τ = kernel τ i j k :=
 by
  classical
  let D := a*b*(a+b)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos ha hb) (Nat.add_pos_left ha b)
  have : NeZero D := ⟨hD.ne'⟩
  let N := level (orthSum (rankOne D) (rankOne 2))
  have he : IsEven (orthSum (rankOne D) (rankOne 2)) :=
    isEven_orthSum_iff.mpr ⟨rankOne_even (discriminant_even a b), rankOne_even (by decide)⟩
  refine ⟨N, he.isIntegral.level_pos, fun i j k ↦ ?_⟩
  let terms (r : Fin (a*b)) : TauCeti.HalfIntegralForm 0 (Gamma (4*N)) :=
    if chosenResidue i j k r then
      rankOneForm D (discriminant_even a b) (((a+b : ℕ) : ℤ)*r.val - (a : ℤ)*k.val)
    else 0
  refine ⟨∑ r, terms r, fun τ ↦ ?_⟩
  rw [kernel_residue_split i j k τ]
  have heval (s : Finset (Fin (a*b))) : (∑ r ∈ s, terms r) τ = ∑ r ∈ s, terms r τ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih => simp [Finset.sum_insert hr, ih]
  rw [heval]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [terms]
  split_ifs <;> simp [rankOneForm, D]

/-- Each unary theta shadow entry is a half-integral modular form on some principal
congruence subgroup of level divisible by four. -/
theorem shadow_entry {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    ∃ N : ℕ, 0 < N ∧ ∃ f : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N)),
      ∀ τ : UpperHalfPlane, f τ = kernel τ i j k := by
  obtain ⟨N, hN, hf⟩ := shadow_common_level a b (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt)
  exact ⟨N, hN, hf i j k⟩

end DegreeNine
