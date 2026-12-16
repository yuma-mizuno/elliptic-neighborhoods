module

public import FormalNeighborhoods.Theta.Bracket.Basic
public import FormalNeighborhoods.Theta.Jacobian.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Euler fields and the theta bracket

The weighted Euler condition on a vector of shifted theta sections is compatible with contraction against the derivatives of the generators. The resulting sections span the theta bracket space.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

/-- The contraction of the polynomial gradient, evaluated on theta generators `x`, with a vector
`v` of variations. -/
def evaluatedGradient {ι : Type*} [Fintype ι] (x v : ι → ℂ → ℂ)
    (p : MvPolynomial ι ℂ) : ℂ → ℂ :=
  ∑ i, eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x (pderiv i p) * v i

theorem evaluatedGradient_X {ι : Type*} [Fintype ι] (x v : ι → ℂ → ℂ) (i : ι) :
    evaluatedGradient x v (X i) = v i := by
  classical
  unfold evaluatedGradient
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm, map_zero, zero_mul]
  · simp

theorem evaluatedGradient_mul {ι : Type*} [Fintype ι] (x v : ι → ℂ → ℂ)
    (p q : MvPolynomial ι ℂ) :
    evaluatedGradient x v (p*q) =
      eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p * evaluatedGradient x v q +
      eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x q * evaluatedGradient x v p := by
  rw [add_comm]
  simp only [evaluatedGradient, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

theorem deriv_eval_functions {ι : Type*} [Fintype ι] (x : ι → ℂ → ℂ)
    (hx : ∀ i, Differentiable ℂ (x i)) (p : MvPolynomial ι ℂ) :
    deriv (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p) = evaluatedGradient x (fun i ↦ deriv (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [evaluatedGradient, eval₂Hom_C]
    change deriv (fun _ : ℂ ↦ c) = 0
    exact deriv_const' _
  | add p q hp hq =>
    funext z
    rw [map_add, deriv_add ((differentiable_eval_functions x hx p) z)
      ((differentiable_eval_functions x hx q) z), ← Pi.add_apply, hp, hq]
    simp only [evaluatedGradient, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    funext z
    rw [map_mul, eval₂Hom_X', deriv_mul ((differentiable_eval_functions x hx p) z) (hx i z),
      hp, evaluatedGradient_mul, evaluatedGradient_X, eval₂Hom_X', Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
    ring

theorem evaluatedEuler {ι : Type*} [Fintype ι] (x : ι → ℂ → ℂ)
    {w : ι → ℕ} {a : ℕ} {p : MvPolynomial ι ℂ} (ha : p.IsWeightedHomogeneous w a) (z : ℂ) :
    ∑ i, (w i : ℂ) * x i z * eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x (pderiv i p) z =
      (a : ℂ) * eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x p z := by
  have he := congrFun (congrArg (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) x) ha.sum_weight_X_mul_pderiv) z
  simpa only [map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast,
    Pi.natCast_apply, eval₂Hom_X', Pi.mul_apply, mul_assoc] using he

/-- The coefficients of the differential expression for a bracket of positive heights can be
chosen in the kernel of the weighted Euler map. -/
theorem ThetaCone.bracket_from_euler_kernel (D : ThetaCone d r k) {a b : ℕ}
    (f : ThetaPiece d a) (g : ThetaPiece d b) :
    ∃ v : Fin r → (ℂ → ℂ),
      (∀ i, v i ∈ ThetaCone.shiftedPiece d (D.w i) (a+b)) ∧
      (∀ z, ∑ i, (D.w i : ℂ) * D.x i z * v i z = 0) ∧
      ∀ z, ∑ i, v i z * deriv (D.x i) z = kappa * thetaBracket a b f.val g.val z := by
  let ev := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
  have hf := D.presentation.2 a
  have hg := D.presentation.2 b
  obtain ⟨p,hp,hpf⟩ := hf.ge f.property
  obtain ⟨q,hq,hqg⟩ := hg.ge g.property
  let v (i : Fin r) : ℂ → ℂ :=
    (b : ℂ) • (ev (q * pderiv i p)) - (a : ℂ) • (ev (p * pderiv i q))
  have hterm (a b : ℕ) {p q : MvPolynomial (Fin r) ℂ}
      (hp : p.IsWeightedHomogeneous D.w a) (hq : q.IsWeightedHomogeneous D.w b) (i : Fin r) :
      ev (q * pderiv i p) ∈ ThetaCone.shiftedPiece d (D.w i) (a+b) := by
    by_cases hi : D.w i ≤ a
    · have hDeg : a-D.w i + D.w i = a := Nat.sub_add_cancel hi
      have hh := hq.mul (hp.pderiv (i := i) hDeg)
      rw [ThetaCone.shiftedPiece, ite_eq_left (show D.w i ≤ a+b by omega)]
      rw [show a+b-D.w i = b+(a-D.w i) by omega]
      exact evaluate_weighted_homogeneous (⟨d.τ,d.hτ⟩ : UpperHalfPlane) d.n D.w D.x
        D.generator_mem hh
    · rw [pderiv_eq_zero_of_degree_lt hp i (lt_of_not_ge hi), mul_zero, ev.map_zero]
      exact Submodule.zero_mem _
  refine ⟨v,fun i ↦ Submodule.sub_mem _ (Submodule.smul_mem _ _ (hterm a b hp hq i))
    (Submodule.smul_mem _ _ (by simpa only [add_comm b a] using hterm b a hq hp i)), ?_, ?_⟩
  · intro z
    have hu := evaluatedEuler D.x hp z
    have hw := evaluatedEuler D.x hq z
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ev.map_mul, Pi.mul_apply, mul_sub,
      Finset.sum_sub_distrib]
    conv_lhs =>
      congr
      · enter [2,i]
        rw [show (D.w i : ℂ) * D.x i z * ((b : ℂ) * (ev q z * ev (pderiv i p) z)) =
          ((b : ℂ) * ev q z) * ((D.w i : ℂ) * D.x i z * ev (pderiv i p) z) by ring]
      · enter [2,i]
        rw [show (D.w i : ℂ) * D.x i z * ((a : ℂ) * (ev p z * ev (pderiv i q) z)) =
          ((a : ℂ) * ev p z) * ((D.w i : ℂ) * D.x i z * ev (pderiv i q) z) by ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change _ = _ at hu hw
    rw [hu, hw]
    ring
  · intro z
    have hD (i : Fin r) := (TauCeti.mem_thetaSections_iff.mp (D.generator_mem i)).1
    have hdP := congrFun (deriv_eval_functions D.x hD p) z
    have hdQ := congrFun (deriv_eval_functions D.x hD q) z
    simp only [evaluatedGradient, Finset.sum_apply, Pi.mul_apply] at hdP hdQ
    change ev p = f.val at hpf
    change ev q = g.val at hqg
    change deriv (ev p) z = _ at hdP
    change deriv (ev q) z = _ at hdQ
    rw [hpf] at hdP
    rw [hqg] at hdQ
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ev.map_mul, Pi.mul_apply, sub_mul,
      Finset.sum_sub_distrib]
    conv_lhs =>
      congr
      · enter [2,i]
        rw [show (b : ℂ) * (ev q z * ev (pderiv i p) z) * deriv (D.x i) z =
          ((b : ℂ) * ev q z) * (ev (pderiv i p) z * deriv (D.x i) z) by ring]
      · enter [2,i]
        rw [show (a : ℂ) * (ev p z * ev (pderiv i q) z) * deriv (D.x i) z =
          ((a : ℂ) * ev p z) * (ev (pderiv i q) z * deriv (D.x i) z) by ring]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hdP, ← hdQ, hpf, hqg]
    have hNZ : kappa ≠ 0 := by
      unfold kappa
      exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    rw [thetaBracket, mul_comm kappa, div_mul_cancel₀ _ hNZ]

/-- Euler-horizontal tuples induce precisely combinations of theta brackets.
Their derivative expression has the expected height by the same calculation. -/
theorem ThetaCone.euler_kernel_in_bracket (D : ThetaCone d r k) {m : ℕ} (hm : 0 < m)
    (v : Fin r → (ℂ → ℂ)) (hv : ∀ i, v i ∈ ThetaCone.shiftedPiece d (D.w i) m)
    (he : ∀ z, ∑ i, (D.w i : ℂ) * D.x i z * v i z = 0) :
    ∃ B : ThetaPiece d m, B ∈ thetaBracketSpan d m ∧
      ∀ z, ∑ i, v i z * deriv (D.x i) z = kappa * B.val z := by
  classical
  have hx (i : Fin r) : Differentiable ℂ (D.x i) := (thetaPiece_mem_iff.mp (D.generator_mem i)).1
  have ev (i : Fin r) : Differentiable ℂ (v i) := by
    by_cases h : D.w i ≤ m
    · have h' := hv i
      rw [ThetaCone.shiftedPiece, ite_eq_left h] at h'
      exact (thetaPiece_mem_iff.mp h').1
    · have he' : v i = 0 := by simpa [ThetaCone.shiftedPiece,h] using hv i
      rw [he']
      exact differentiable_const _
  have hvzero (i : Fin r) (h : ¬ D.w i ≤ m) : v i = 0 := by
    simpa [ThetaCone.shiftedPiece,h] using hv i
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hterm (i : Fin r) : ∃ f : ThetaPiece d m, f ∈ thetaBracketSpan d m ∧
      f.val = thetaBracket (D.w i) (m-D.w i) (D.x i) (v i) := by
    by_cases h : D.w i ≤ m
    · let f : ThetaPiece d (D.w i) := ⟨D.x i,D.generator_mem i⟩
      have hv' := hv i
      rw [ThetaCone.shiftedPiece, ite_eq_left h] at hv'
      let g : ThetaPiece d (m-D.w i) := ⟨v i,hv'⟩
      have hm' : D.w i + (m-D.w i) = m := by omega
      have hf : thetaBracket (D.w i) (m-D.w i) f.val g.val ∈ ThetaPiece d m := by
        have hh := thetaBracket_mem f g
        rwa [hm'] at hh
      refine ⟨⟨_,hf⟩, ?_, rfl⟩
      by_cases hw : 0 < m-D.w i
      · exact Submodule.subset_span ⟨D.w i,m-D.w i,f,g,D.positive i,hw,hm',rfl⟩
      · have h0 : m-D.w i = 0 := by omega
        have hvc : v i ∈ TauCeti.thetaSections 0 d.τ 0 0 := by simpa [h0, ThetaPiece] using hv'
        obtain ⟨c,hc⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne'
          ⟨0, by simp⟩ ⟨0, by simp⟩).mp hvc
        have hZ : thetaBracket (D.w i) (m-D.w i) f.val g.val = 0 := by
          change thetaBracket (D.w i) (m-D.w i) (D.x i) (v i) = 0
          rw [hc, h0]
          funext z
          simp [thetaBracket]
        have e : (⟨_,hf⟩ : ThetaPiece d m) = 0 := Subtype.ext hZ
        rw [e]
        exact Submodule.zero_mem _
    · refine ⟨0,Submodule.zero_mem _,?_⟩
      funext z
      simp [thetaBracket, hvzero i h]
  choose f hf hform using hterm
  let B : ThetaPiece d m := ((m : ℂ)⁻¹) • ∑ i, f i
  refine ⟨B, Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun i _ ↦ hf i)), ?_⟩
  intro z
  have hD (i : Fin r) : HasDerivAt (fun z ↦ (D.w i : ℂ) * (D.x i z * v i z))
      ((D.w i : ℂ) * (deriv (D.x i) z * v i z + D.x i z * deriv (v i) z)) z := by
    exact (((hx i z).hasDerivAt).mul ((ev i z).hasDerivAt)).const_mul (D.w i : ℂ)
  have hSum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hD i).deriv
  have hzero : (fun z ↦ ∑ i, (D.w i : ℂ) * (D.x i z * v i z)) = 0 := by
    funext z
    simpa only [← mul_assoc, Pi.zero_apply] using he z
  rw [hzero, deriv_zero, Pi.zero_apply] at hSum
  have hcalc (i : Fin r) :
        kappa * (f i).val z =
          (m : ℂ) * (v i z * deriv (D.x i) z) -
            (D.w i : ℂ) * (deriv (D.x i) z * v i z + D.x i z * deriv (v i) z) := by
    rw [hform, thetaBracket, mul_comm kappa, div_mul_cancel₀ _ hk]
    by_cases h : D.w i ≤ m
    · rw [Nat.cast_sub h]
      ring
    · simp [hvzero i h]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  calc
    _ = (m : ℂ)⁻¹ * ((m : ℂ) * ∑ i, v i z * deriv (D.x i) z) := by rw [← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
    _ = (m : ℂ)⁻¹ * ∑ i, kappa * (f i).val z := by
      congr 1
      simp_rw [hcalc]
      rw [Finset.sum_sub_distrib, ← hSum, sub_zero, Finset.mul_sum]
    _ = _ := by
      simp only [B, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Finset.sum_apply,
        ← Finset.mul_sum]
      ring

end FormalNeighborhoods
