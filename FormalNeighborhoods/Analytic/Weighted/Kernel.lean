module

public import FormalNeighborhoods.Analytic.Weighted.Transport
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div

/-!
# The homogeneous kernel of pole evaluation

When the lifted generators have the prescribed boundary values, the lifted weighted relations
describe every homogeneous relation in the pole evaluation. This gives the kernel condition of a
pole Rees presentation.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {d : Data} {r k : ℕ}

private theorem component_mul_homogeneous {ι : Type*} (w : ι → ℕ)
    {q : MvPolynomial ι ℂ} {e : ℕ} (hq : q.IsWeightedHomogeneous w e)
    (p : MvPolynomial ι ℂ) (m : ℕ) :
    weightedHomogeneousComponent w m (p*q) =
      if e ≤ m then weightedHomogeneousComponent w (m-e) p * q else 0 := by
  classical
  let c (n : ℕ) := weightedHomogeneousComponent w n p
  let F := (weightedHomogeneousComponent_finsupp (w := w) p).toFinset
  have hF : ∑ n ∈ F, c n = p := by
    change ∑ n ∈ _, weightedHomogeneousComponent w n p = p
    rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p),sum_weightedHomogeneousComponent]
  have hC (n : ℕ) : (c n).IsWeightedHomogeneous w n :=
    weightedHomogeneousComponent_isWeightedHomogeneous n p
  have ht (n : ℕ) : (c n * q).IsWeightedHomogeneous w (n+e) := (hC n).mul hq
  have he (n : ℕ) : weightedHomogeneousComponent w m (c n * q) =
      if n+e=m then c n*q else 0 := by
    by_cases h : n+e=m
    · rw [ite_eq_left h,← h,(ht n).weightedHomogeneousComponent_same]
    · exact (ht n).weightedHomogeneousComponent_ne m (Ne.symm h) |>.trans (ite_eq_right h).symm
  nth_rw 1 [← hF]
  rw [Finset.sum_mul,map_sum]
  simp_rw [he]
  by_cases hm : e ≤ m
  · rw [ite_eq_left hm,Finset.sum_eq_single (m-e)]
    · rw [ite_eq_left (Nat.sub_add_cancel hm)]
    · intro n _ hn
      rw [ite_eq_right (by omega)]
    · intro hn
      have h : c (m-e) = 0 := by
        by_contra hb
        change m-e ∉ (weightedHomogeneousComponent_finsupp (w := w) p).toFinset at hn
        exact hn ((weightedHomogeneousComponent_finsupp (w := w) p).mem_toFinset.mpr hb)
      simp [h]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun n _ ↦ ite_eq_right (by omega)

private theorem aeval_isWeightedHomogeneous {ι κ : Type*} [Fintype ι]
    {w : ι → ℕ} {u : κ → ℕ} {F : ι → MvPolynomial κ ℂ}
    (hF : ∀ i, (F i).IsWeightedHomogeneous u (w i))
    {m : ℕ} {p : MvPolynomial ι ℂ} (hp : p.IsWeightedHomogeneous w m) :
    (aeval F p).IsWeightedHomogeneous u m := by
  classical
  have hProd (a : ι →₀ ℕ) (s : Finset ι) :
      (∏ i ∈ s, F i ^ a i : MvPolynomial κ ℂ).IsWeightedHomogeneous u (∑ i ∈ s, a i * w i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using isWeightedHomogeneous_one ℂ u
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact ((hF i).pow (a i)).mul ih
  rw [aeval_def,eval₂_eq']
  apply Submodule.sum_mem (weightedHomogeneousSubmodule ℂ u m)
  intro a ha
  have hw := hp (mem_support_iff.mp ha)
  rw [Finsupp.weight_eq_sum] at hw
  change (∑ i, a i * w i) = m at hw
  have he := (isWeightedHomogeneous_C (σ := κ) u (p.coeff a)).mul (hProd a Finset.univ)
  change IsWeightedHomogeneous u _ m
  simpa only [zero_add,hw,algebraMap_eq] using he

namespace ThetaCone

private theorem specializeNormal_homogeneous (w : Fin r → ℕ)
    {p : MvPolynomial (Unit ⊕ Fin r) ℂ} {m : ℕ} (hp : p.IsWeightedHomogeneous (coneWeights w) m) :
    (specializeNormal r p).IsWeightedHomogeneous w m := by
  apply aeval_isWeightedHomogeneous (w := coneWeights w) _ hp
  rintro (_|i)
  · exact isWeightedHomogeneous_zero _ _ _
  · exact isWeightedHomogeneous_X _ _ _

private theorem normal_dvd_of_specialize_zero (p : MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hp : specializeNormal r p = 0) : X (Sum.inl ()) ∣ p := by
  let e : Unit ⊕ Fin r ≃ Option (Fin r) :=
    ⟨Sum.elim (fun _ ↦ none) some, fun x ↦ x.elim (Sum.inl ()) Sum.inr,
      (by rintro (⟨⟩|i) <;> rfl), (by rintro (_|i) <;> rfl)⟩
  let φ := (renameEquiv ℂ e).trans (optionEquivLeft ℂ (Fin r))
  have hex : φ (X (Sum.inl ())) = Polynomial.X := by
    change optionEquivLeft ℂ (Fin r) (rename e (X (Sum.inl ()))) = _
    rw [rename_X,show e (Sum.inl ()) = none from rfl,optionEquivLeft_X_none]
  have hSpec : ∀ q, (φ q).coeff 0 = specializeNormal r q := by
    have hC : ∀ c : ℂ, Polynomial.constantCoeff (algebraMap ℂ (Polynomial (MvPolynomial (Fin r) ℂ)) c) =
        algebraMap ℂ (MvPolynomial (Fin r) ℂ) c := by intro c; simp [Polynomial.algebraMap_apply,Polynomial.constantCoeff]
    let c : Polynomial (MvPolynomial (Fin r) ℂ) →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
      { toRingHom := Polynomial.constantCoeff, commutes' := hC }
    have he : c.comp φ.toAlgHom = specializeNormal r := by
      apply MvPolynomial.algHom_ext
      rintro (_|i)
      · change Polynomial.constantCoeff (φ (X (Sum.inl ()))) = _
        rw [hex]
        simp [specializeNormal,Polynomial.constantCoeff]
      · change Polynomial.constantCoeff (optionEquivLeft ℂ (Fin r) (rename e (X (Sum.inr i)))) = _
        rw [rename_X,show e (Sum.inr i) = some i from rfl,optionEquivLeft_X_some]
        simp [specializeNormal,Polynomial.constantCoeff]
    intro q
    exact congrArg (fun h : MvPolynomial (Unit ⊕ Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ ↦ h q) he
  have hdiv : Polynomial.X ∣ φ p := Polynomial.X_dvd_iff.mpr ((hSpec p).trans hp)
  obtain ⟨q,hq⟩ := hdiv
  exact ⟨φ.symm q,φ.injective (by rw [map_mul,hex,AlgEquiv.apply_symm_apply,hq])⟩

private theorem specializeNormal_eq_of_eval_zero (D : ThetaCone d r k) {Y : Fin r → Series}
    (hY : ∀ i, PowerSeries.coeff 0 (Y i) = D.x i)
    {p : MvPolynomial (Unit ⊕ Fin r) ℂ} (hp : poleNumeratorEval Y p = 0) :
    specializeNormal r p ∈ Ideal.span (Set.range D.R) := by
  rw [← D.presentation.1]
  apply RingHom.mem_ker.mpr
  let F : Unit ⊕ Fin r → Series := Sum.elim (fun _ ↦ PowerSeries.X) Y
  have hF : (fun l ↦ PowerSeries.coeff 0 (F l)) = Sum.elim (fun _ ↦ 0) D.x := by
    funext l
    cases l with
    | inl l => change PowerSeries.coeff 0 (PowerSeries.X : Series) = _; simp
    | inr i => exact hY i
  have he : aeval F p = 0 := hp
  have hh := congrArg (PowerSeries.coeff 0) he
  rw [map_zero,coeff_zero_polyEval,hF,specializeNormal_eval] at hh
  exact hh

private theorem exists_homogeneous_relation_sum (D : ThetaCone d r k)
    {m : ℕ} {p : MvPolynomial (Fin r) ℂ} (hp : p.IsWeightedHomogeneous D.w m)
    (h : p ∈ Ideal.span (Set.range D.R)) :
    ∃ B : Fin k → MvPolynomial (Fin r) ℂ,
      (∀ j, (D.e j ≤ m ∧ (B j).IsWeightedHomogeneous D.w (m-D.e j)) ∨ B j = 0) ∧
      ∑ j, B j * D.R j = p := by
  classical
  obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
  let B (j : Fin k) := if D.e j ≤ m then weightedHomogeneousComponent D.w (m-D.e j) (b j) else 0
  refine ⟨B,fun j ↦ ?_,?_⟩
  · by_cases hj : D.e j ≤ m
    · exact Or.inl ⟨hj,by dsimp only [B]; rw [ite_eq_left hj]; exact weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
    · exact Or.inr (ite_eq_right hj)
  · have hh := congrArg (weightedHomogeneousComponent D.w m) hb
    simp only [map_sum,hp.weightedHomogeneousComponent_same] at hh
    rw [← hh]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [component_mul_homogeneous D.w (D.homogeneous j)]
    by_cases hj : D.e j ≤ m <;> simp [B,hj]

/-- In each weight, a polynomial vanishes on the lifted generators precisely when it belongs to the
ideal of the weighted equations. -/
theorem kernel_eq_of_equations (D : ThetaCone d r k)
    {Y : Fin r → Series} (hY : ∀ i, PowerSeries.coeff 0 (Y i) = D.x i)
    {G : Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hg : ∀ j, (G j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ j, specializeNormal r (G j) = D.R j)
    (hG : ∀ j, poleNumeratorEval Y (G j) = 0)
    (m : ℕ) (p : MvPolynomial (Unit ⊕ Fin r) ℂ)
    (hp : p.IsWeightedHomogeneous (coneWeights D.w) m) :
    poleNumeratorEval Y p = 0 ↔ p ∈ Ideal.span (Set.range G) := by
  classical
  refine ⟨?_,fun h ↦ RingHom.mem_ker.mp ((Ideal.span_le.mpr
    (by rintro _ ⟨j,rfl⟩; exact RingHom.mem_ker.mpr (hG j))) h)⟩
  intro he
  induction m generalizing p with
  | zero =>
    have hnt : NonTorsionWeight (coneWeights D.w) := nonTorsionWeight_of (fun l ↦ by cases l with
      | inl l => exact one_ne_zero
      | inr i => exact (D.positive i).ne')
    have h₀ : p = C (p.coeff 0) := hp.eq_monomial_of_unique_weight fun a ha ↦
      Finsupp.ext fun l ↦ (weightedDegree_eq_zero_iff hnt).mp ha l
    have hc : p.coeff 0 = 0 := by
      rw [h₀] at he
      change MvPolynomial.aeval (Sum.elim (fun _ ↦ PowerSeries.X) Y) (C (p.coeff 0)) = 0 at he
      rw [aeval_C] at he
      exact (algebraMap ℂ Series).injective (he.trans (map_zero _).symm)
    rw [h₀,hc,map_zero]
    exact Ideal.zero_mem _
  | succ m ih =>
    have hsp := D.specializeNormal_eq_of_eval_zero hY he
    obtain ⟨B,hB,hSum⟩ := D.exists_homogeneous_relation_sum
      (specializeNormal_homogeneous D.w hp) hsp
    let v := ∑ j, rename Sum.inr (B j) * G j
    have hV : v ∈ Ideal.span (Set.range G) :=
      Ideal.sum_mem _ (fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))
    have hVw : v.IsWeightedHomogeneous (coneWeights D.w) (m+1) := by
      apply IsWeightedHomogeneous.sum
      intro j _
      rcases hB j with ⟨hle,hw⟩ | hz
      · have hh : (rename Sum.inr (B j)).IsWeightedHomogeneous (coneWeights D.w) (m+1-D.e j) :=
          rename_weighted Sum.inr_injective hw
        simpa only [Nat.sub_add_cancel hle] using hh.mul (hg j)
      · rw [hz,map_zero,zero_mul]
        exact isWeightedHomogeneous_zero _ _ _
    have hm : specializeNormal r (p-v) = 0 := by
      rw [map_sub]
      dsimp only [v]
      simp only [map_sum,map_mul,aeval_rename,specializeNormal,Function.comp_def,Sum.elim_inr,
        aeval_X_left,AlgHom.id_apply]
      change specializeNormal r p - ∑ j, B j * specializeNormal r (G j) = 0
      simp_rw [hg₀,hSum,sub_self]
    obtain ⟨q,hq⟩ := normal_dvd_of_specialize_zero _ hm
    let s : MvPolynomial (Unit ⊕ Fin r) ℂ := X (Sum.inl ())
    have hs : s.IsWeightedHomogeneous (coneWeights D.w) 1 :=
      MvPolynomial.isWeightedHomogeneous_X _ _ _
    let q' := weightedHomogeneousComponent (coneWeights D.w) m q
    have eq : p-v = q'*s := by
      rw [← (hp.sub hVw).weightedHomogeneousComponent_same,hq,mul_comm,
        component_mul_homogeneous _ hs,ite_eq_left (by omega)]
      rfl
    have hp' : poleNumeratorEval Y q' = 0 := by
      have h0 : poleNumeratorEval Y v = 0 := by
        simp only [v,map_sum,map_mul,hG,mul_zero,Finset.sum_const_zero]
      have hh := congrArg (poleNumeratorEval Y) eq
      rw [map_sub,map_mul,he,h0,sub_self] at hh
      have hSX : poleNumeratorEval Y s = PowerSeries.X := eval₂Hom_X' _ _ _
      rw [hSX,mul_comm,← mul_zero (PowerSeries.X : Series)] at hh
      exact (PowerSeries.X_mul_injective hh).symm
    have hI := ih q' (weightedHomogeneousComponent_isWeightedHomogeneous _ _) hp'
    have hh : p = q'*s+v := (sub_eq_iff_eq_add).mp eq
    rw [hh]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hI) hV

end ThetaCone
end FormalNeighborhoods
