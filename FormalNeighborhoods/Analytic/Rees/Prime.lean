module

public import FormalNeighborhoods.Analytic.Boundary.Jets
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Maps

/-!
# Primality of the weighted equation ideal

A pole Rees presentation realizes the weighted equations as the kernel of evaluation in a
domain. In particular its ideal is prime and does not contain the normal generator.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Filter MvPolynomial
open scoped Topology

private theorem analyticFunctions_mul_ne_zero {f g : ℂ → ℂ}
    (ef : ∀ z, AnalyticAt ℂ f z) (eg : ∀ z, AnalyticAt ℂ g z) (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := by
  intro hfg
  obtain ⟨z,hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  have he : ∀ᶠ w in 𝓝 z, f w ≠ 0 := (ef z).continuousAt.eventually_ne hz
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ ↦ eg z
  exact hg (hga.eq_of_eventuallyEq analyticOnNhd_const (he.mono fun w hw ↦
    (mul_eq_zero.mp (congrFun hfg w)).resolve_left hw))

private theorem series_mul_ne_zero {F H : Series} (eF : Entire F) (eH : Entire H)
    (hF : F ≠ 0) (hH : H ≠ 0) : F * H ≠ 0 := by
  let a := F.order.toNat
  let b := H.order.toNat
  have he : coeff (a+b) (F * H) = coeff a F * coeff b H := by
    rw [PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (a,b) (Finset.mem_antidiagonal.mpr rfl)]
    intro p hp hne
    have hp' := Finset.mem_antidiagonal.mp hp
    have hlt : p.1 < a ∨ p.2 < b := by
      by_contra! hh
      exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with ht | ht
    · rw [PowerSeries.coeff_of_lt_order_toNat _ ht,zero_mul]
    · rw [PowerSeries.coeff_of_lt_order_toNat _ ht,mul_zero]
  intro h
  rw [h,map_zero] at he
  exact analyticFunctions_mul_ne_zero (eF a) (eH b) (PowerSeries.coeff_order hF)
    (PowerSeries.coeff_order hH) he.symm

private def reesEntire : Subalgebra ℂ Series where
  carrier := {F | Entire F}
  zero_mem' := fun j z ↦ by rw [map_zero]; exact analyticAt_const
  one_mem' := fun j z ↦ by
    rw [PowerSeries.coeff_one]
    split_ifs <;> exact analyticAt_const
  add_mem' := fun hF hH j z ↦ by rw [map_add]; exact (hF j z).add (hH j z)
  mul_mem' := Entire.mul
  algebraMap_mem' := fun c j z ↦ by
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
    split_ifs <;> exact analyticAt_const

private theorem reesEntire_noZeroDivisors : NoZeroDivisors reesEntire where
  eq_zero_or_eq_zero_of_mul_eq_zero {F H} h := by
    by_contra! hh
    exact series_mul_ne_zero (F := F.val) (H := H.val) F.property H.property
      (fun he ↦ hh.1 (Subtype.ext he)) (fun he ↦ hh.2 (Subtype.ext he))
      (congrArg Subtype.val h)

variable {d : Data} {h : Walls d} {μ : ℝ} {r k : ℕ} {w : Fin r → ℕ}
  {x : Fin r → ℂ → ℂ} {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}

namespace PoleReesPresentation

private def entireCoordinates (P : PoleReesPresentation h μ w x G) :
    Unit ⊕ Fin r → reesEntire :=
  Sum.elim (fun _ ↦ ⟨PowerSeries.X, Entire.X⟩) (fun i ↦ ⟨P.lifts i, (P.lift_spec i).2.1⟩)

private def reesEval (P : PoleReesPresentation h μ w x G) :
    MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] Polynomial reesEntire :=
  aeval (fun i ↦ Polynomial.X ^ coneWeights w i * Polynomial.C (P.entireCoordinates i))

private theorem entireCoordinates_eval (P : PoleReesPresentation h μ w x G)
    (p : MvPolynomial (Unit ⊕ Fin r) ℂ) :
    (aeval P.entireCoordinates p : reesEntire).val = poleNumeratorEval P.lifts p := by
  have he : reesEntire.val.comp (aeval P.entireCoordinates) =
      aeval (Sum.elim (fun _ : Unit ↦ PowerSeries.X) P.lifts) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [entireCoordinates]
  exact congrArg (fun F : MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] Series ↦ F p) he

private theorem reesEval_homogeneous (P : PoleReesPresentation h μ w x G)
    {p : MvPolynomial (Unit ⊕ Fin r) ℂ} {n : ℕ} (hp : p.IsWeightedHomogeneous (coneWeights w) n) :
    P.reesEval p = Polynomial.C (aeval P.entireCoordinates p) * Polynomial.X ^ n := by
  unfold reesEval
  rw [aeval_weighted_scale hp, mul_comm]
  have he : aeval (fun i ↦ Polynomial.C (P.entireCoordinates i)) =
      (Polynomial.CAlgHom : reesEntire →ₐ[ℂ] Polynomial reesEntire).comp (aeval P.entireCoordinates) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [he]
  rfl

private theorem reesEval_kernel (P : PoleReesPresentation h μ w x G) {e : Fin k → ℕ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights w) (e j)) :
    RingHom.ker P.reesEval.toRingHom = Ideal.span (Set.range G) := by
  classical
  apply le_antisymm
  · intro p hp
    have hp₀ : P.reesEval p = 0 := RingHom.mem_ker.mp hp
    let c (n : ℕ) := weightedHomogeneousComponent (coneWeights w) n p
    let S := (weightedHomogeneousComponent_finsupp (w := coneWeights w) p).toFinset
    have hS : ∑ n ∈ S, c n = p := by
      change ∑ n ∈ _, weightedHomogeneousComponent (coneWeights w) n p = p
      rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p), sum_weightedHomogeneousComponent]
    have hC (n : ℕ) : (c n).IsWeightedHomogeneous (coneWeights w) n :=
      weightedHomogeneousComponent_isWeightedHomogeneous n p
    have hJ (n : ℕ) (hn : n ∈ S) : c n ∈ Ideal.span (Set.range G) := by
      have he := congrArg (Polynomial.lcoeff reesEntire n) hp₀
      rw [← hS, map_sum] at he
      simp_rw [map_sum, LinearMap.map_zero, P.reesEval_homogeneous (hC _),
        Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at he
      rw [Finset.sum_eq_single_of_mem n hn] at he
      · exact (P.kernel_eq n (c n) (hC n)).mp (by
          rw [← P.entireCoordinates_eval]
          have h₀ : aeval P.entireCoordinates (c n) = 0 := by simpa using he
          exact congrArg Subtype.val h₀)
      · intro l _ hl
        simp only [ite_eq_right hl.symm]
    rw [← hS]
    exact Ideal.sum_mem _ hJ
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply RingHom.mem_ker.mpr
    change P.reesEval (G j) = 0
    rw [P.reesEval_homogeneous (hg j)]
    have hJ := (P.kernel_eq _ _ (hg j)).mpr (Ideal.subset_span (Set.mem_range_self j))
    have h₀ : aeval P.entireCoordinates (G j) = 0 :=
      Subtype.ext ((P.entireCoordinates_eval _).trans hJ)
    rw [h₀, Polynomial.C_0, zero_mul]

/-- The ideal of a weighted pole Rees presentation is prime and its normal variable survives in the
quotient. -/
theorem ideal_isPrime_and_normal_not_mem (P : PoleReesPresentation h μ w x G) {e : Fin k → ℕ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights w) (e j)) :
    (Ideal.span (Set.range G)).IsPrime ∧ X (Sum.inl ()) ∉ Ideal.span (Set.range G) := by
  have := reesEntire_noZeroDivisors
  rw [← P.reesEval_kernel hg]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  intro h
  have he : P.reesEval (X (Sum.inl ())) = 0 := RingHom.mem_ker.mp h
  simp only [reesEval,aeval_X,coneWeights,Sum.elim_inl,pow_one,mul_eq_zero,
    Polynomial.X_ne_zero,false_or,Polynomial.C_eq_zero] at he
  have hh : (PowerSeries.X : Series) = 0 :=
    congrArg Subtype.val he
  exact PowerSeries.X_ne_zero hh

end PoleReesPresentation
end FormalNeighborhoods
