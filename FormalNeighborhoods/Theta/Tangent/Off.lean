module

public import FormalNeighborhoods.Theta.Tangent.Minor
public import FormalNeighborhoods.Theta.Jacobian.Kernel
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Tangent comparison for theta presentations

Away from the zeros of the basic theta section, the generators are expressed in Weierstrass coordinates. This identifies the tangent space and relates the Jacobians of different presentations.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial Filter
open scoped PeriodPair Topology

variable {d : Data} {r k : ℕ}

namespace ThetaCone

variable (D : ThetaCone d r k) (z : ℂ)

private abbrev E := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x

private def grad (v : Fin r → ℂ) (p : MvPolynomial (Fin r) ℂ) : ℂ :=
  ∑ i, D.E (pderiv i p) z * v i

private theorem grad_as_evaluated (v : Fin r → ℂ) (p : MvPolynomial (Fin r) ℂ) :
    grad D z v p = evaluatedGradient D.x (fun i _ ↦ v i) p z := by
  simp only [grad, evaluatedGradient, Finset.sum_apply, Pi.mul_apply]

private theorem grad_C (v : Fin r → ℂ) (a : ℂ) : grad D z v (C a) = 0 := by simp [grad]

private theorem grad_add (v : Fin r → ℂ) (p q : MvPolynomial (Fin r) ℂ) :
    grad D z v (p+q) = grad D z v p + grad D z v q := by
  simp only [grad, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem grad_sub (v : Fin r → ℂ) (p q : MvPolynomial (Fin r) ℂ) :
    grad D z v (p-q) = grad D z v p - grad D z v q := by
  simp only [grad, map_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem grad_mul (v : Fin r → ℂ) (p q : MvPolynomial (Fin r) ℂ) :
    grad D z v (p*q) = D.E p z * grad D z v q + D.E q z * grad D z v p := by
  simp only [grad_as_evaluated, evaluatedGradient_mul, Pi.add_apply, Pi.mul_apply]

private theorem grad_pow (v : Fin r → ℂ) (p : MvPolynomial (Fin r) ℂ) (j : ℕ) :
    grad D z v (p^j) = (j : ℂ) * (D.E p z)^(j-1) * grad D z v p := by
  cases j with
  | zero => simp [grad]
  | succ j =>
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ p, grad_mul, ih]
      simp only [map_pow, Pi.pow_apply, Nat.cast_succ, Nat.add_sub_cancel]
      rw [pow_succ (D.E p z) j]
      ring

private theorem grad_sum {ι : Type*} (v : Fin r → ℂ) (s : Finset ι) (p : ι → MvPolynomial (Fin r) ℂ) :
    grad D z v (∑ i ∈ s, p i) = ∑ i ∈ s, grad D z v (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grad]
  | insert i s hi ih => simp only [Finset.sum_insert hi, grad_add, ih]

private theorem grad_zero_of_evaluation_zero (v : Fin r → ℂ)
    (hv : ∀ j, grad D z v (D.R j) = 0) {p : MvPolynomial (Fin r) ℂ} (hp : D.E p = 0) :
    grad D z v p = 0 := by
  let I : Ideal (MvPolynomial (Fin r) ℂ) :=
    { carrier := {p | D.E p = 0 ∧ grad D z v p = 0}
      zero_mem' := by simp [grad]
      add_mem' := fun {p q} hp hq ↦ by
        change D.E p = 0 ∧ grad D z v p = 0 at hp
        change D.E q = 0 ∧ grad D z v q = 0 at hq
        change D.E (p+q) = 0 ∧ grad D z v (p+q) = 0
        simp [map_add, grad_add, hp.1, hp.2, hq.1, hq.2]
      smul_mem' := fun a p hp ↦ by
        change D.E p = 0 ∧ grad D z v p = 0 at hp
        change D.E (a*p) = 0 ∧ grad D z v (a*p) = 0
        simp [map_mul, grad_mul, hp.1, hp.2] }
  have leI : Ideal.span (Set.range D.R) ≤ I := Ideal.span_le.mpr (by
    rintro _ ⟨j,rfl⟩
    refine ⟨?_, hv j⟩
    apply RingHom.mem_ker.mp
    rw [D.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self _))
  have hp' : p ∈ Ideal.span (Set.range D.R) := by
    rw [← D.presentation.1]
    exact RingHom.mem_ker.mpr hp
  exact (leI hp').2

private theorem grad_of_evaluation_eq (v : Fin r → ℂ)
    (hv : ∀ j, grad D z v (D.R j) = 0) {p q : MvPolynomial (Fin r) ℂ} (hp : D.E p = D.E q) :
    grad D z v p = grad D z v q := by
  have he : D.E (p-q) = 0 := by rw [map_sub,hp,sub_self]
  simpa only [grad_sub,sub_eq_zero] using grad_zero_of_evaluation_zero D z v hv he

private theorem grad_correct (v : Fin r → ℂ) (a b : ℂ)
    {p : MvPolynomial (Fin r) ℂ} {m : ℕ} (hp : p.IsWeightedHomogeneous D.w m) :
    grad D z (fun i ↦ v i - a * ((D.w i : ℂ) * D.x i z) - b * deriv (D.x i) z) p =
      grad D z v p - a * ((m : ℂ) * D.E p z) - b * deriv (D.E p) z := by
  have hd := congrFun (deriv_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) p) z
  change deriv (D.E p) z = _ at hd
  rw [hd, ← evaluatedEuler D.x hp z]
  simp only [grad, evaluatedGradient, Finset.sum_apply, Pi.mul_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1 <;> first | (apply Finset.sum_congr rfl; intro i _; ring) |
    (congr 1; apply Finset.sum_congr rfl; intro i _; ring)

/-- Away from the zeros of the basic theta function, the Jacobian kernel is spanned by the Euler
and base derivative vectors. -/
theorem tangent_of_nonzero_theta (D : ThetaCone d r k) (z : ℂ)
    (ht : EllipticPoleBasis.thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) (v : Fin r → ℂ)
    (hv : ∀ j, ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z * v i = 0) :
    ∃ (a b : ℂ), ∀ i, v i = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let t := EllipticPoleBasis.thetaOne τ
  let x := EllipticPoleBasis.X τ
  let y := EllipticPoleBasis.Y τ
  let u : ThetaPiece d 1 := EllipticPoleBasis.monomialSection τ (d.n*1) 0 0 (by omega)
  let x₃ : ThetaPiece d 3 := EllipticPoleBasis.monomialSection τ (d.n*3) 1 0 (by have := d.hn; omega)
  let y₃ : ThetaPiece d 3 := EllipticPoleBasis.monomialSection τ (d.n*3) 0 1 (by have := d.hn; omega)
  obtain ⟨U,hU,hUe⟩ := (D.presentation.2 1).ge u.property
  obtain ⟨X₃,hX₃,hX₃e⟩ := (D.presentation.2 3).ge x₃.property
  obtain ⟨Y₃,hY₃,hY₃e⟩ := (D.presentation.2 3).ge y₃.property
  change D.E U = u.val at hUe
  change D.E X₃ = x₃.val at hX₃e
  change D.E Y₃ = y₃.val at hY₃e
  have hUval (w : ℂ) (hw : t w ≠ 0) : D.E U w = t w ^ d.n := by
    rw [hUe]
    simp only [u, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw,
      EllipticPoleBasis.monomial, Pi.mul_apply, pow_zero, Pi.one_apply, mul_one, t]
  have hXval (w : ℂ) (hw : t w ≠ 0) : D.E X₃ w = D.E U w ^ 3 * x w := by
    rw [hX₃e, hUval w hw, ← pow_mul]
    simp only [x₃, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw, EllipticPoleBasis.monomial,
      Pi.mul_apply, pow_zero, pow_one, Pi.one_apply, mul_one, x, t]
  have hYval (w : ℂ) (hw : t w ≠ 0) : D.E Y₃ w = D.E U w ^ 3 * y w := by
    rw [hY₃e, hUval w hw, ← pow_mul]
    simp only [y₃, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw, EllipticPoleBasis.monomial,
      Pi.mul_apply, pow_zero, pow_one, Pi.one_apply, one_mul, y, t]
  have hU0 : D.E U z ≠ 0 := by rw [hUval z ht]; exact pow_ne_zero _ ht
  have hθ : ∀ᶠ w in 𝓝 z, t w ≠ 0 := (EllipticPoleBasis.thetaOne_analytic τ z).continuousAt.eventually_ne ht
  have hxD : DifferentiableAt ℂ x z := (EllipticPoleBasis.X_analytic_off τ ht).differentiableAt
  have hyD : DifferentiableAt ℂ y z := (EllipticPoleBasis.Y_analytic_off τ ht).differentiableAt
  have eU : Differentiable ℂ (D.E U) :=
    differentiable_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) U
  have eU3 : DifferentiableAt ℂ (fun w ↦ D.E U w ^ 3) z := (eU z).pow 3
  have hXe : D.E X₃ =ᶠ[𝓝 z] fun w ↦ D.E U w ^ 3 * x w := hθ.mono fun w hw ↦ hXval w hw
  have hYe : D.E Y₃ =ᶠ[𝓝 z] fun w ↦ D.E U w ^ 3 * y w := hθ.mono fun w hw ↦ hYval w hw
  have dX : deriv (D.E X₃) z =
      3 * (D.E U z)^2 * deriv (D.E U) z * x z + (D.E U z)^3 * deriv x z := by
    rw [hXe.deriv_eq, deriv_fun_mul eU3 hxD,
      deriv_fun_pow (eU z)]
    norm_num
  have dY : deriv (D.E Y₃) z =
      3 * (D.E U z)^2 * deriv (D.E U) z * y z + (D.E U z)^3 * deriv y z := by
    rw [hYe.deriv_eq, deriv_fun_mul eU3 hyD,
      deriv_fun_pow (eU z)]
    norm_num
  have hrel : D.E (U^3 * Y₃^2) = D.E (X₃^3 + C (cubicA τ) * U^6 * X₃ + C (cubicB τ) * U^9) := by
    apply CubicPresentation.evaluate_eq_off τ
      (differentiable_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) _)
      (differentiable_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) _)
    intro w hw
    simp only [map_add, map_mul, map_pow, eval₂Hom_C, Pi.pow_apply, Pi.mul_apply, Pi.add_apply,
      Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [hXval w hw, hYval w hw]
    linear_combination (D.E U w)^9 * cubic_equation τ hw
  have hrel' (v' : Fin r → ℂ) (hv' : ∀ j, grad D z v' (D.R j) = 0)
      (hu' : grad D z v' U = 0) :
      2 * y z * grad D z v' Y₃ = (3*x z^2 + cubicA τ) * grad D z v' X₃ := by
    have hh := grad_of_evaluation_eq D z v' hv' hrel
    simp only [grad_add, grad_mul, grad_pow, grad_C, hu', mul_zero, add_zero,
      map_mul, map_pow, eval₂Hom_C, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
      Algebra.algebraMap_self_apply] at hh
    rw [hXval z ht, hYval z ht] at hh
    apply mul_left_cancel₀ (pow_ne_zero 6 hU0)
    linear_combination hh
  let bₓ := if y z = 0 then
    (grad D z v Y₃ - 3 * (D.E U z)^2 * grad D z v U * y z) /
      ((D.E U z)^3 * deriv y z)
    else (grad D z v X₃ - 3 * (D.E U z)^2 * grad D z v U * x z) /
      ((D.E U z)^3 * deriv x z)
  let aₓ := (grad D z v U - bₓ * deriv (D.E U) z) / D.E U z
  let v' (i : Fin r) := v i - aₓ * ((D.w i : ℂ) * D.x i z) - bₓ * deriv (D.x i) z
  have hall (j : Fin k) : D.E (D.R j) = 0 := by
    apply RingHom.mem_ker.mp
    rw [D.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hv' (j : Fin k) : grad D z v' (D.R j) = 0 := by
    have h := hv j
    change grad D z v (D.R j) = 0 at h
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ (D.homogeneous j), h, hall, deriv_zero]
    simp
  have hu' : grad D z v' U = 0 := by
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ hU]
    have ha : aₓ * D.E U z = grad D z v U - bₓ * deriv (D.E U) z := div_mul_cancel₀ _ hU0
    rw [Nat.cast_one, one_mul, ha]
    ring
  have heux : grad D z v' X₃ =
      grad D z v X₃ - 3 * (D.E U z)^2 * grad D z v U * x z -
        bₓ * ((D.E U z)^3 * deriv x z) := by
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ hX₃, hXval z ht, dX]
    have hu := hu'
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ hU] at hu
    push_cast at hu ⊢
    linear_combination (3 * (D.E U z)^2 * x z) * hu
  have heuy : grad D z v' Y₃ =
      grad D z v Y₃ - 3 * (D.E U z)^2 * grad D z v U * y z -
        bₓ * ((D.E U z)^3 * deriv y z) := by
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ hY₃, hYval z ht, dY]
    have hu := hu'
    rw [show v' = _ from rfl, grad_correct D z v aₓ bₓ hU] at hu
    push_cast at hu ⊢
    linear_combination (3 * (D.E U z)^2 * y z) * hu
  have hvXY : grad D z v' X₃ = 0 ∧ grad D z v' Y₃ = 0 := by
    have hh := hrel' v' hv' hu'
    by_cases hz : y z = 0
    · have hdy : deriv y z ≠ 0 := by
        intro he
        rw [show deriv y z = 3*x z^2+cubicA τ from deriv_Y τ ht] at he
        have hA : cubicA τ = -3*x z^2 := by linear_combination he
        have hC := cubic_equation τ ht
        change y z ^ 2 = x z ^ 3 + cubicA τ * x z + cubicB τ at hC
        rw [hz,hA] at hC
        have hB : cubicB τ = 2*x z^3 := by linear_combination -hC
        apply cubic_discriminant τ
        rw [hA,hB]
        ring
      have hy' : grad D z v' Y₃ = 0 := by
        rw [heuy, show bₓ = _ from ite_eq_left hz,
          div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 3 hU0) hdy), sub_self]
      rw [hy', mul_zero, eq_comm, ← show deriv y z = 3*x z^2 + cubicA τ from deriv_Y τ ht] at hh
      exact ⟨(mul_eq_zero.mp hh).resolve_left hdy,hy'⟩
    · have hdx : deriv x z ≠ 0 := by
        rw [show deriv x z = 2*y z from deriv_X τ ht]
        exact mul_ne_zero two_ne_zero hz
      have hx' : grad D z v' X₃ = 0 := by
        rw [heux, show bₓ = _ from ite_eq_right hz,
          div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 3 hU0) hdx), sub_self]
      rw [hx', mul_zero] at hh
      exact ⟨hx',(mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero hz)⟩
  refine ⟨aₓ,bₓ,fun i ↦ ?_⟩
  let f : ThetaPiece d (D.w i) := ⟨D.x i,D.generator_mem i⟩
  let B := thetaBasisByOrder d (D.w i) (D.positive i)
  let a (j : Fin (d.n*D.w i)) := poleExponentX (poleIndex j)
  let b (j : Fin (d.n*D.w i)) := poleExponentY (poleIndex j)
  let L := d.n*D.w i
  have hL (j : Fin (d.n*D.w i)) : a j + b j ≤ L := by
    have e := (poleExponents_weight (poleIndex j) (poleIndex_ne_one j)).le.trans (poleIndex_le j)
    dsimp [a,b,L]
    omega
  let p (j : Fin (d.n*D.w i)) :=
    C (B.repr f j) * (U ^ (3*(L-(a j+b j))) * X₃^(a j) * Y₃^(b j))
  have hpeq : D.E (U^(3*L) * X i) = D.E (U^(D.w i) * ∑ j, p j) := by
    apply CubicPresentation.evaluate_eq_off τ
      (differentiable_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) _)
      (differentiable_eval_functions D.x (fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).1) _)
    intro w hw
    have hrep := congrFun (congrArg Subtype.val (B.sum_repr f)) w
    change (∑ j, B.repr f j • B j).val w = D.x i w at hrep
    have hterm (j : Fin (d.n*D.w i)) : (B j).val w =
        D.E U w ^ D.w i * (x w ^ a j * y w ^ b j) := by
      rw [thetaBasisByOrder_apply, poleVector, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw,
        hUval w hw, ← pow_mul]
      simp only [EllipticPoleBasis.monomial, Pi.mul_apply, Pi.pow_apply, x,y,a,b,t]
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at hrep
    simp only [map_mul, map_sum, map_pow, eval₂Hom_X', Pi.mul_apply, Finset.sum_apply, Pi.pow_apply,
      ← hrep, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hterm]
    simp only [p, map_mul, map_pow, eval₂Hom_C, Pi.mul_apply, Pi.pow_apply, hXval w hw,hYval w hw,
      Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
    have he : 3*(L-(a j+b j)) + 3*a j + 3*b j = 3*L := by
      linarith [Nat.sub_add_cancel (hL j)]
    conv_rhs =>
      rw [show D.E U w ^ D.w i *
        (B.repr f j * (D.E U w ^ (3*(L-(a j+b j))) * (D.E U w ^ (3*a j) * x w ^ a j) *
          (D.E U w ^ (3*b j) * y w ^ b j))) =
        (D.E U w ^ (3*(L-(a j+b j))) * D.E U w ^ (3*a j) * D.E U w ^ (3*b j)) *
          (B.repr f j * (D.E U w ^ D.w i * (x w ^ a j * y w ^ b j))) by
        ring]
    rw [← pow_add, ← pow_add, he]
  have hd := grad_of_evaluation_eq D z v' hv' hpeq
  simp only [grad_mul, grad_pow, grad_sum, hu', mul_zero, add_zero, map_pow, Pi.pow_apply] at hd
  have hP (j : Fin (d.n*D.w i)) : grad D z v' (p j) = 0 := by
    simp [p, grad_mul, grad_pow, grad_C, hu', hvXY.1, hvXY.2]
  simp only [hP,Finset.sum_const_zero,mul_zero] at hd
  have hz0 : grad D z v' (X i) = 0 := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ hU0)
  rw [grad_as_evaluated, evaluatedGradient_X] at hz0
  dsimp only [v'] at hz0
  linear_combination hz0

theorem jacobian_injective (D : ThetaCone d r k) (m : ℕ) (hm : 0 < m) :
    Function.Injective (D.jacobian m) := by
  apply D.jacobian_injective_of_tangent m hm D.tangent_minor
  intro v hv z
  let E (i : Fin r) (w : ℂ) := (D.w i : ℂ) * D.x i w
  let F (i : Fin r) := deriv (D.x i)
  obtain ⟨i,j,hij⟩ := D.tangent_minor z
  let Δ (w : ℂ) := E i w * F j w - E j w * F i w
  let A (w : ℂ) := (v.val i w * F j w - v.val j w * F i w) / Δ w
  let B (w : ℂ) := (E i w * v.val j w - E j w * v.val i w) / Δ w
  have heX (i : Fin r) := thetaPiece_mem_iff.mp (D.generator_mem i)
  have heE (i : Fin r) : Continuous (E i) := (heX i).1.continuous.const_mul _
  have heF (i : Fin r) : Continuous (F i) := by
    have h : Differentiable ℂ (F i) := fun w ↦ ((heX i).1.analyticAt w).deriv.differentiableAt
    exact h.continuous
  have heV (i : Fin r) : Continuous (v.val i) := by
    have hh := v.property i (Set.mem_univ _)
    change v.val i ∈ shiftedPiece d m (D.w i) at hh
    by_cases h : m ≤ D.w i
    · rw [shiftedPiece, ite_eq_left h] at hh
      exact (thetaPiece_mem_iff.mp hh).1.continuous
    · have hZ : v.val i = 0 := by simpa [shiftedPiece, h] using hh
      rw [hZ]
      exact continuous_const
  have cΔ : Continuous Δ := ((heE i).mul (heF j)).sub ((heE j).mul (heF i))
  have Δnz : Δ z ≠ 0 := hij
  have cA : ContinuousAt A z := (((heV i).mul (heF j)).sub
    ((heV j).mul (heF i))).continuousAt.div cΔ.continuousAt Δnz
  have cB : ContinuousAt B z := (((heE i).mul (heV j)).sub
    ((heE j).mul (heV i))).continuousAt.div cΔ.continuousAt Δnz
  refine ⟨A z,B z,fun l ↦ ?_⟩
  have he : (v.val l) =ᶠ[𝓝[≠] z] fun w ↦ A w * E l w + B w * F l w := by
    filter_upwards [EllipticPoleBasis.thetaOne_eventually_ne_zero ⟨d.τ,d.hτ⟩ z,
      (cΔ.continuousAt.eventually_ne Δnz).filter_mono nhdsWithin_le_nhds] with w hw hdw
    have huv (j : Fin k) : ∑ i, D.E (pderiv i (D.R j)) w * v.val i w = 0 := by
      have hh := congrFun (congrFun (congrArg Subtype.val hv) j) w
      simpa only [D.jacobian_apply, Finset.sum_apply, Pi.mul_apply, Submodule.coe_zero, Pi.zero_apply] using hh
    obtain ⟨a,b,hab⟩ := D.tangent_of_nonzero_theta w hw (fun i ↦ v.val i w) huv
    have ha : A w = a := by
      apply (div_eq_iff hdw).mpr
      rw [hab i,hab j]
      dsimp only [Δ]
      ring
    have hb : B w = b := by
      apply (div_eq_iff hdw).mpr
      rw [hab i,hab j]
      dsimp only [Δ]
      ring
    simpa only [ha,hb] using hab l
  have hC : ContinuousAt (fun w ↦ A w * E l w + B w * F l w) z :=
    (cA.mul (heE l).continuousAt).add (cB.mul (heF l).continuousAt)
  exact tendsto_nhds_unique (heV l).continuousAt.continuousWithinAt
    (hC.continuousWithinAt.congr' he.symm)

/-- A tangent-space description for one theta presentation gives the same description in a second
presentation. -/
theorem tangent_transfer {r' k' : ℕ} (D₀ : ThetaCone d r' k') (z : ℂ)
    (htangent : ∀ v₀ : Fin r' → ℂ,
      (∀ j, ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D₀.x (pderiv i (D₀.R j)) z * v₀ i = 0) →
      ∃ (a b : ℂ), ∀ i, v₀ i = a * ((D₀.w i : ℂ) * D₀.x i z) + b * deriv (D₀.x i) z)
    (D : ThetaCone d r k) (v : Fin r → ℂ)
    (hv : ∀ j, ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (pderiv i (D.R j)) z * v i = 0) :
    ∃ (a b : ℂ), ∀ i, v i = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z := by
  have refs (i : Fin r') : ∃ P : MvPolynomial (Fin r) ℂ,
      P.IsWeightedHomogeneous D.w (D₀.w i) ∧ D.E P = D₀.x i :=
    (D.presentation.2 (D₀.w i)).ge (D₀.generator_mem i)
  choose P hP hPe using refs
  have refs' (i : Fin r) : ∃ Q : MvPolynomial (Fin r') ℂ,
      Q.IsWeightedHomogeneous D₀.w (D.w i) ∧ D₀.E Q = D.x i :=
    (D₀.presentation.2 (D.w i)).ge (D.generator_mem i)
  choose Q hQ hQe using refs'
  let A : MvPolynomial (Fin r') ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ := aeval P
  have hAmap (p : MvPolynomial (Fin r') ℂ) : D.E (A p) = D₀.E p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [A]
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp, show A (X i) = P i by simp [A], hPe i, eval₂Hom_X']
  let v₀ (i : Fin r') := grad D z v (P i)
  have hAgrad (p : MvPolynomial (Fin r') ℂ) : grad D z v (A p) = grad D₀ z v₀ p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [A,grad_C]
    | add p q hp hq => simp [grad_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,grad_mul,grad_mul,hp,hAmap]
      simp only [A,aeval_X,hPe,eval₂Hom_X']
      rw [grad_as_evaluated D₀ z v₀ (X i), evaluatedGradient_X]
  have hD₀ (j : Fin k') : D₀.E (D₀.R j) = 0 := by
    apply RingHom.mem_ker.mp
    rw [D₀.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hJ (j : Fin k') : grad D₀ z v₀ (D₀.R j) = 0 :=
    (hAgrad _).symm.trans (grad_zero_of_evaluation_zero D z v hv ((hAmap _).trans (hD₀ j)))
  obtain ⟨a,b,hab⟩ := htangent v₀ hJ
  refine ⟨a,b,fun i ↦ ?_⟩
  have hi : grad D z v (X i) = grad D z v (A (Q i)) :=
    grad_of_evaluation_eq D z v hv (by rw [hAmap,hQe,eval₂Hom_X'])
  have hi' : v i = grad D₀ z v₀ (Q i) := by
    rw [← hAgrad, ← hi, grad_as_evaluated, evaluatedGradient_X]
  let v' (j : Fin r') := v₀ j - a * ((D₀.w j : ℂ) * D₀.x j z) - b * deriv (D₀.x j) z
  have hv' : v' = 0 := funext fun j ↦ by
    dsimp only [v']
    rw [hab j]
    rw [add_sub_cancel_left, sub_self]
    rfl
  have hh := grad_correct D₀ z v₀ a b (hQ i)
  change grad D₀ z v' (Q i) = _ at hh
  rw [hv', hQe, ← hi'] at hh
  simp only [grad, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hh
  linear_combination -hh

end ThetaCone
end FormalNeighborhoods
