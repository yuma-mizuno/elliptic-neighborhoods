module

public import FormalNeighborhoods.Theta.HighDegreeRelations
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Trace
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Comparison of weighted theta presentations

A reference presentation with independent relations of common weight determines the difference between the multisets of relation and generator weights. The standard low-degree presentations also restrict the possible degree of a theta cone.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial

variable {L R : Type*}

private def graphEquations (P : L → MvPolynomial R ℂ) (i : L) : MvPolynomial (L ⊕ R) ℂ :=
  X (Sum.inl i) - rename Sum.inr (P i)

private def specialize (P : L → MvPolynomial R ℂ) :
    MvPolynomial (L ⊕ R) ℂ →ₐ[ℂ] MvPolynomial R ℂ :=
  aeval (Sum.elim P X)

private theorem specialize_rename (P : L → MvPolynomial R ℂ) (q : MvPolynomial R ℂ) :
    specialize P (rename Sum.inr q) = q := by
  rw [specialize, aeval_rename]
  exact aeval_X_left_apply _

private theorem sub_specialize_mem_graph (P : L → MvPolynomial R ℂ) (p : MvPolynomial (L ⊕ R) ℂ) :
    p - rename Sum.inr (specialize P p) ∈ Ideal.span (Set.range (graphEquations P)) := by
  let I := Ideal.span (Set.range (graphEquations P))
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [specialize]
  | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem hp hq
  | mul_X p i hp =>
      have hi : X i - rename Sum.inr (specialize P (X i)) ∈ I := by
        cases i with
        | inl i =>
          have he : X (Sum.inl i) - rename Sum.inr (specialize P (X (Sum.inl i))) = graphEquations P i := by
            simp [specialize,graphEquations]
          rw [he]
          exact Ideal.subset_span (Set.mem_range_self _)
        | inr i =>
          simp [specialize,I]
      simp only [map_mul]
      rw [show p * X i - rename Sum.inr (specialize P p) * rename Sum.inr (specialize P (X i)) =
        X i * (p - rename Sum.inr (specialize P p)) +
          rename Sum.inr (specialize P p) * (X i - rename Sum.inr (specialize P (X i))) by ring]
      exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hi)

private theorem specialize_weight {w : L → ℕ} {u : R → ℕ}
    {P : L → MvPolynomial R ℂ} (hP : ∀ i, (P i).IsWeightedHomogeneous u (w i))
    {m : ℕ} {p : MvPolynomial (L ⊕ R) ℂ} (hp : p.IsWeightedHomogeneous (Sum.elim w u) m) :
    (specialize P p).IsWeightedHomogeneous u m := by
  apply hp.aeval
  intro i
  cases i with
  | inl i => exact hP i
  | inr i => exact isWeightedHomogeneous_X ℂ u i

private theorem constantCoeff_of_positive {ι : Type*} {w : ι → ℕ} {m : ℕ}
    {p : MvPolynomial ι ℂ} (hp : p.IsWeightedHomogeneous w m) (hm : 0 < m) :
    constantCoeff p = 0 := by
  change p.coeff 0 = 0
  by_contra hp'
  have he := hp hp'
  simp at he
  omega

private theorem component_zero_eq_C {ι : Type*} {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    (p : MvPolynomial ι ℂ) :
    weightedHomogeneousComponent w 0 p = C (constantCoeff p) := by
  classical
  ext s
  rw [coeff_weightedHomogeneousComponent, coeff_C]
  by_cases hs : s = 0
  · subst s; simp [constantCoeff_eq]
  · have hw' : Finsupp.weight w s ≠ 0 := by
      intro h
      obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hs
      have hmem : i ∈ s.support := by simpa using hi
      rw [Finsupp.weight_apply, Finsupp.sum] at h
      simp only [smul_eq_mul] at h
      have hle : s i * w i ≤ ∑ j ∈ s.support, s j * w j :=
        Finset.single_le_sum (f := fun j ↦ s j * w j) (fun _ _ ↦ Nat.zero_le _) hmem
      have := Nat.mul_pos (Nat.pos_of_ne_zero (by simpa using hi)) (hw i)
      omega
    simp [Ne.symm hs,hw']

private theorem evaluation_ker_join
    {K : Type*} [CommRing K] [Algebra ℂ K] (x : L → K) (y : R → K)
    (P : L → MvPolynomial R ℂ) (hP : ∀ i, aeval y (P i) = x i)
    {J : Type*} (q : J → MvPolynomial R ℂ) (hq : RingHom.ker (aeval y : MvPolynomial R ℂ →ₐ[ℂ] K).toRingHom =
      Ideal.span (Set.range q)) :
    RingHom.ker (aeval (Sum.elim x y) : MvPolynomial (L ⊕ R) ℂ →ₐ[ℂ] K).toRingHom =
      Ideal.span (Set.range (Sum.elim (graphEquations P) (fun j ↦ rename Sum.inr (q j)) : L ⊕ J → _)) := by
  let ev : MvPolynomial (L ⊕ R) ℂ →ₐ[ℂ] K := aeval (Sum.elim x y)
  let rels : L ⊕ J → MvPolynomial (L ⊕ R) ℂ :=
    Sum.elim (graphEquations P) (fun j ↦ rename Sum.inr (q j))
  have h0 (p : MvPolynomial (L ⊕ R) ℂ) : aeval y (specialize P p) = ev p := by
    have e : (aeval y).comp (specialize P) = ev := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inl i => simpa [specialize,ev] using hP i
      | inr i => simp [specialize,ev]
    exact congrArg (fun f : MvPolynomial (L ⊕ R) ℂ →ₐ[ℂ] K ↦ f p) e
  apply le_antisymm
  · intro p hp
    have hG := sub_specialize_mem_graph P p
    have hIncl : Ideal.span (Set.range (graphEquations P)) ≤ Ideal.span (Set.range rels) := by
      apply Ideal.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨Sum.inl i,rfl⟩
    have hS : specialize P p ∈ Ideal.span (Set.range q) := by
      apply hq.le
      exact RingHom.mem_ker.mpr ((h0 p).trans (RingHom.mem_ker.mp hp))
    have hS' : rename Sum.inr (specialize P p) ∈ Ideal.span (Set.range rels) := by
      have hMap := Ideal.mem_map_of_mem (rename (R := ℂ) (Sum.inr : R → L ⊕ R)).toRingHom hS
      rw [Ideal.map_span] at hMap
      apply Ideal.span_mono ?_ hMap
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨Sum.inr j,rfl⟩
    simpa only [sub_add_cancel] using (Ideal.span (Set.range rels)).add_mem (hIncl hG) hS'
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    cases i with
    | inl i =>
      change ev (X (Sum.inl i) - rename Sum.inr (P i)) = 0
      rw [map_sub, aeval_X, aeval_rename]
      exact sub_eq_zero.mpr (hP i).symm
    | inr i =>
      change ev (rename Sum.inr (q i)) = 0
      rw [aeval_rename]
      exact RingHom.mem_ker.mp (hq.ge (Ideal.subset_span (Set.mem_range_self i)))

private theorem component_mul_of_common_weight {ι σ : Type*}
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {q : σ → MvPolynomial ι ℂ}
    {e : ℕ} (hq : ∀ i, (q i).IsWeightedHomogeneous w e) {a p : MvPolynomial ι ℂ}
    (hp : p ∈ Ideal.span (Set.range q)) :
    weightedHomogeneousComponent w e (a*p) =
      (constantCoeff a) • weightedHomogeneousComponent w e p := by
  classical
  obtain ⟨g,rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hp
  simp only [Finsupp.sum,Finset.mul_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, (hq i).weightedHomogeneousComponent_mul_right,
    (hq i).weightedHomogeneousComponent_mul_right]
  simp only [le_rfl, ite_true, Nat.sub_self, component_zero_eq_C hw, map_mul, mul_assoc]
  rw [C_mul']

private def coeffDeriv {ι : Type*} (i : ι) : MvPolynomial ι ℂ →ₗ[ℂ] ℂ where
  toFun p := constantCoeff (pderiv i p)
  map_add' p q := by simp
  map_smul' c p := by simp [← C_mul']

private theorem coeffDeriv_mul {ι : Type*} (i : ι) (p q : MvPolynomial ι ℂ)
    (hq : constantCoeff q = 0) : coeffDeriv i (p*q) = constantCoeff p * coeffDeriv i q := by
  simp [coeffDeriv, hq]

private theorem coeffDeriv_weight {ι : Type*} {w : ι → ℕ} {m : ℕ}
    (i : ι) {p : MvPolynomial ι ℂ} (hp : p.IsWeightedHomogeneous w m) (h : w i ≠ m) :
    coeffDeriv i p = 0 := by
  by_cases hi : w i ≤ m
  · have hh := hp.pderiv (i := i) (Nat.sub_add_cancel hi)
    exact constantCoeff_of_positive hh (by omega)
  · simp [coeffDeriv, pderiv_eq_zero_of_degree_lt hp i (lt_of_not_ge hi)]

private def weightsDiagonal {ι : Type*} (w : ι → ℕ) (f : ℕ → ℂ) :
    (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x i := f (w i) * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' t x := by funext i; simp [mul_left_comm]

private theorem trace_weightsDiagonal {ι : Type*} [Fintype ι] (w : ι → ℕ) (f : ℕ → ℂ) :
    LinearMap.trace ℂ (ι → ℂ) (weightsDiagonal w f) = ∑ i, f (w i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
  simp [Matrix.trace, weightsDiagonal]

private theorem weight_sum_eq_of_spanning {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℕ) (w' : κ → ℕ) (u : ι → κ → ℂ)
    (hs : Submodule.span ℂ (Set.range u) = ⊤)
    (hcard : Fintype.card ι = Fintype.card κ)
    (h : ∀ i j, w i ≠ w' j → u i j = 0) (f : ℕ → ℂ) :
    (∑ i, f (w i)) = ∑ j, f (w' j) := by
  let T := Fintype.linearCombination ℂ u
  have hT : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  have hinj : Function.Injective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := T) (by simpa only [Module.finrank_pi] using hcard)).mpr hT
  let isom := LinearEquiv.ofBijective T ⟨hinj,hT⟩
  have he : isom.conj (weightsDiagonal w f) = weightsDiagonal w' f := by
    apply LinearMap.ext
    intro x
    funext j
    let y := isom.symm x
    have hx : T y = x := isom.apply_symm_apply x
    change T (weightsDiagonal w f y) j = _
    rw [← hx]
    change (Fintype.linearCombination ℂ u (fun i ↦ f (w i) * y i)) j = f (w' j) * (T y) j
    simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hw : w i = w' j
    · rw [hw]
      ring
    · simp [h i j hw]
  rw [← trace_weightsDiagonal w f, ← trace_weightsDiagonal w' f, ← he, LinearMap.trace_conj']

private def graphEquationsOther (P : L → MvPolynomial R ℂ) (i : L) : MvPolynomial (R ⊕ L) ℂ :=
  X (Sum.inr i) - rename Sum.inl (P i)

private def specializeOther (P : L → MvPolynomial R ℂ) :
    MvPolynomial (R ⊕ L) ℂ →ₐ[ℂ] MvPolynomial R ℂ :=
  aeval (Sum.elim X P)

private theorem specializeOther_rename (P : L → MvPolynomial R ℂ) (q : MvPolynomial R ℂ) :
    specializeOther P (rename Sum.inl q) = q := by
  rw [specializeOther, aeval_rename]
  exact aeval_X_left_apply _

private theorem sub_specializeOther_mem_graph (P : L → MvPolynomial R ℂ) (p : MvPolynomial (R ⊕ L) ℂ) :
    p - rename Sum.inl (specializeOther P p) ∈ Ideal.span (Set.range (graphEquationsOther P)) := by
  let I := Ideal.span (Set.range (graphEquationsOther P))
  induction p using MvPolynomial.induction_on with
  | C a =>
      simp [specializeOther]
  | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact I.add_mem hp hq
  | mul_X p i hp =>
      have hi : X i - rename Sum.inl (specializeOther P (X i)) ∈ I := by
        cases i with
        | inr i =>
          have he : X (Sum.inr i) - rename Sum.inl (specializeOther P (X (Sum.inr i))) = graphEquationsOther P i := by
            simp [specializeOther,graphEquationsOther]
          rw [he]
          exact Ideal.subset_span (Set.mem_range_self _)
        | inl i =>
          simp [specializeOther,I]
      simp only [map_mul]
      rw [show p * X i - rename Sum.inl (specializeOther P p) * rename Sum.inl (specializeOther P (X i)) =
        X i * (p - rename Sum.inl (specializeOther P p)) +
          rename Sum.inl (specializeOther P p) * (X i - rename Sum.inl (specializeOther P (X i))) by ring]
      exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hi)

private theorem evaluation_ker_join_other
    {K : Type*} [CommRing K] [Algebra ℂ K] (x : L → K) (y : R → K)
    (P : L → MvPolynomial R ℂ) (hP : ∀ i, aeval y (P i) = x i)
    {J : Type*} (q : J → MvPolynomial R ℂ) (hq : RingHom.ker (aeval y : MvPolynomial R ℂ →ₐ[ℂ] K).toRingHom =
      Ideal.span (Set.range q)) :
    RingHom.ker (aeval (Sum.elim y x) : MvPolynomial (R ⊕ L) ℂ →ₐ[ℂ] K).toRingHom =
      Ideal.span (Set.range (Sum.elim (fun j ↦ rename Sum.inl (q j)) (graphEquationsOther P) : J ⊕ L → _)) := by
  let ev : MvPolynomial (R ⊕ L) ℂ →ₐ[ℂ] K := aeval (Sum.elim y x)
  let rels : J ⊕ L → MvPolynomial (R ⊕ L) ℂ :=
    Sum.elim (fun j ↦ rename Sum.inl (q j)) (graphEquationsOther P)
  have h0 (p : MvPolynomial (R ⊕ L) ℂ) : aeval y (specializeOther P p) = ev p := by
    have e : (aeval y).comp (specializeOther P) = ev := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inr i => simpa [specializeOther,ev] using hP i
      | inl i => simp [specializeOther,ev]
    exact congrArg (fun f : MvPolynomial (R ⊕ L) ℂ →ₐ[ℂ] K ↦ f p) e
  apply le_antisymm
  · intro p hp
    have hG := sub_specializeOther_mem_graph P p
    have hIncl : Ideal.span (Set.range (graphEquationsOther P)) ≤ Ideal.span (Set.range rels) := by
      apply Ideal.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨Sum.inr i,rfl⟩
    have hS : specializeOther P p ∈ Ideal.span (Set.range q) := by
      apply hq.le
      exact RingHom.mem_ker.mpr ((h0 p).trans (RingHom.mem_ker.mp hp))
    have hS' : rename Sum.inl (specializeOther P p) ∈ Ideal.span (Set.range rels) := by
      have hMap := Ideal.mem_map_of_mem (rename (R := ℂ) (Sum.inl : R → R ⊕ L)).toRingHom hS
      rw [Ideal.map_span] at hMap
      apply Ideal.span_mono ?_ hMap
      rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨Sum.inl j,rfl⟩
    simpa only [sub_add_cancel] using (Ideal.span (Set.range rels)).add_mem (hIncl hG) hS'
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    cases i with
    | inr i =>
      change ev (X (Sum.inr i) - rename Sum.inl (P i)) = 0
      rw [map_sub, aeval_X, aeval_rename]
      exact sub_eq_zero.mpr (hP i).symm
    | inl i =>
      change ev (rename Sum.inl (q i)) = 0
      rw [aeval_rename]
      exact RingHom.mem_ker.mp (hq.ge (Ideal.subset_span (Set.mem_range_self i)))

variable {d : Data} {r k r' k' : ℕ}

private theorem ThetaCone.relation_constantCoeff (D : ThetaCone d r k) (j : Fin k) :
    constantCoeff (D.R j) = 0 := by
  by_cases hj : 0 < D.e j
  · exact constantCoeff_of_positive (D.homogeneous j) hj
  · have h0 : D.e j = 0 := by omega
    have hh := D.homogeneous j
    rw [h0] at hh
    have hC := (weightedHomogeneousComponent_eq_self hh).symm.trans (component_zero_eq_C D.positive _)
    have hJ : eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (D.R j) = 0 := by
      apply RingHom.mem_ker.mp
      rw [D.presentation.1]
      exact Ideal.subset_span (Set.mem_range_self _)
    rw [hC, eval₂Hom_C] at hJ
    exact (algebraMap ℂ (ℂ → ℂ)).injective (hJ.trans (map_zero _).symm)

/-- A presentation with independent relations of one common weight determines the signed generator
and relation weight counts of any presentation of the same theta ring. -/
theorem ThetaCone.sums_of_weights_eq_of_reference (D : ThetaCone d r k) (D₀ : ThetaCone d r' k')
    (e : ℕ) (he : ∀ j, D₀.e j = e) (hInd : LinearIndependent ℂ D₀.R) (f : ℕ → ℂ) :
    (∑ j, f (D.e j)) + ∑ i, f (D₀.w i) = (∑ i, f (D.w i)) + ∑ j, f (D₀.e j) := by
  classical
  have refs (i : Fin r) : ∃ P : MvPolynomial (Fin r') ℂ,
      P.IsWeightedHomogeneous D₀.w (D.w i) ∧ aeval D₀.x P = D.x i :=
    (D₀.presentation.2 (D.w i)).ge (D.generator_mem i)
  choose P hP hPe using refs
  have refs' (i : Fin r') : ∃ Q : MvPolynomial (Fin r) ℂ,
      Q.IsWeightedHomogeneous D.w (D₀.w i) ∧ aeval D.x Q = D₀.x i :=
    (D.presentation.2 (D₀.w i)).ge (D₀.generator_mem i)
  choose Q hQ hQe using refs'
  let I := RingHom.ker (aeval (Sum.elim D.x D₀.x) :
    MvPolynomial (Fin r ⊕ Fin r') ℂ →ₐ[ℂ] (ℂ → ℂ)).toRingHom
  let G : Fin r ⊕ Fin k' → MvPolynomial (Fin r ⊕ Fin r') ℂ :=
    Sum.elim (graphEquations P) (fun j ↦ rename Sum.inr (D₀.R j))
  let H : Fin k ⊕ Fin r' → MvPolynomial (Fin r ⊕ Fin r') ℂ :=
    Sum.elim (fun j ↦ rename Sum.inl (D.R j)) (graphEquationsOther Q)
  have hIG : I = Ideal.span (Set.range G) :=
    evaluation_ker_join D.x D₀.x P hPe D₀.R D₀.presentation.1
  have hIH : I = Ideal.span (Set.range H) :=
    evaluation_ker_join_other D₀.x D.x Q hQe D.R D.presentation.1
  have hPI (p : MvPolynomial (Fin r ⊕ Fin r') ℂ) (hp : p ∈ I) :
      specialize P p ∈ Ideal.span (Set.range D₀.R) := by
    have heq : (aeval D₀.x).comp (specialize P) = aeval (Sum.elim D.x D₀.x) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i with
      | inl i => simpa [specialize] using hPe i
      | inr i => simp [specialize]
    apply D₀.presentation.1.le
    exact RingHom.mem_ker.mpr ((congrArg (fun F : MvPolynomial (Fin r ⊕ Fin r') ℂ →ₐ[ℂ] (ℂ → ℂ)
      ↦ F p) heq).trans (RingHom.mem_ker.mp hp))
  have hD₀ (j : Fin k') : (D₀.R j).IsWeightedHomogeneous D₀.w e := by
    simpa only [he j] using D₀.homogeneous j
  have hConstG (i : Fin r ⊕ Fin k') : constantCoeff (G i) = 0 := by
    cases i with
    | inl i =>
      simp [G,graphEquations, constantCoeff_of_positive (hP i) (D.positive i)]
    | inr j => simp [G,D₀.relation_constantCoeff]
  have hConst {p : MvPolynomial (Fin r ⊕ Fin r') ℂ} (hp : p ∈ I) : constantCoeff p = 0 := by
    rw [hIG] at hp
    obtain ⟨a,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    simp [hConstG]
  have hConstP (p : MvPolynomial (Fin r ⊕ Fin r') ℂ) : constantCoeff (specialize P p) = constantCoeff p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [specialize]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp]
      cases i with
      | inl i => simp [specialize,constantCoeff_of_positive (hP i) (D.positive i)]
      | inr i => simp [specialize]
  let L₀ := Fintype.linearCombination ℂ D₀.R
  have hL₀ : Function.Injective L₀ := by
    exact hInd.fintypeLinearCombination_injective
  obtain ⟨l₀,hl₀⟩ := LinearMap.exists_leftInverse_of_injective L₀ (LinearMap.ker_eq_bot.mpr hL₀)
  let Φ : MvPolynomial (Fin r ⊕ Fin r') ℂ →ₗ[ℂ] (Fin r ⊕ Fin k' → ℂ) :=
    { toFun := fun p ↦ Sum.elim (fun i ↦ coeffDeriv (Sum.inl i) p)
        (l₀ (weightedHomogeneousComponent D₀.w e (specialize P p)))
      map_add' := fun p q ↦ by funext i; cases i <;> simp
      map_smul' := fun t p ↦ by funext i; cases i <;> simp }
  have hΦmul (a p : MvPolynomial (Fin r ⊕ Fin r') ℂ) (hp : p ∈ I) :
      Φ (a*p) = constantCoeff a • Φ p := by
    funext j
    cases j with
    | inl i => exact coeffDeriv_mul _ _ _ (hConst hp)
    | inr i =>
      change l₀ (weightedHomogeneousComponent D₀.w e (specialize P (a*p))) i =
        constantCoeff a * l₀ (weightedHomogeneousComponent D₀.w e (specialize P p)) i
      rw [map_mul, component_mul_of_common_weight D₀.w D₀.positive hD₀ (hPI p hp),
        hConstP, map_smul, Pi.smul_apply, smul_eq_mul]
  have hD (q : MvPolynomial (Fin r') ℂ) (i : Fin r) : coeffDeriv (Sum.inl i) (rename Sum.inr q) = 0 := by
    have hh : pderiv (Sum.inl i) (rename Sum.inr q) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact Sum.inl_ne_inr hj.symm
    simp [coeffDeriv,hh]
  have hΦG (i : Fin r ⊕ Fin k') : Φ (G i) = Pi.single i 1 := by
    funext j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change coeffDeriv (Sum.inl j) (X (Sum.inl i) - rename Sum.inr (P i)) =
          (Pi.single (Sum.inl i) (1 : ℂ) : Fin r ⊕ Fin k' → ℂ) (Sum.inl j)
        simp only [map_sub,hD,sub_zero]
        by_cases hij : i = j
        · subst j
          simp [coeffDeriv]
        · have hh : pderiv (Sum.inl j) (X (Sum.inl i) : MvPolynomial (Fin r ⊕ Fin r') ℂ) = 0 :=
            pderiv_X_of_ne (Sum.inl_injective.ne hij)
          simp [coeffDeriv,hh,Pi.single_eq_of_ne (Sum.inl_injective.ne (Ne.symm hij))]
      | inr j =>
        change l₀ (weightedHomogeneousComponent D₀.w e
          (specialize P (X (Sum.inl i) - rename Sum.inr (P i)))) j = _
        rw [map_sub, specialize_rename, show specialize P (X (Sum.inl i)) = P i by simp [specialize]]
        simp
    | inr i =>
      cases j with
      | inl j =>
        change coeffDeriv (Sum.inl j) (rename Sum.inr (D₀.R i)) = _
        simp [hD]
      | inr j =>
        change l₀ (weightedHomogeneousComponent D₀.w e (specialize P (rename Sum.inr (D₀.R i)))) j = _
        rw [specialize_rename, weightedHomogeneousComponent_eq_self (hD₀ i)]
        have hh := LinearMap.congr_fun hl₀ (Pi.single i (1 : ℂ))
        simp only [LinearMap.comp_apply, L₀,Fintype.linearCombination_apply_single, one_smul,
          LinearMap.id_coe,id_eq] at hh
        rw [hh]
        by_cases hij : i = j
        · subst j; simp
        · simp [Pi.single_eq_of_ne (Ne.symm hij), Pi.single_eq_of_ne (Sum.inr_injective.ne (Ne.symm hij))]
  have hSpan : Submodule.span ℂ (Set.range (Φ ∘ H)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro x
    let p : MvPolynomial (Fin r ⊕ Fin r') ℂ := ∑ i, x i • G i
    have hp : p ∈ I := by
      rw [hIG]
      exact Ideal.sum_mem _ (fun i _ ↦ by
        rw [← C_mul']
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
    have hx : Φ p = x := by
      simp only [p,map_sum,map_smul,hΦG]
      funext j
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · simp
    rw [← hx]
    have hp' : p ∈ Ideal.span (Set.range H) := hIH ▸ hp
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp'
    rw [← ha,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [hΦmul _ _ (hIH.ge (Ideal.subset_span (Set.mem_range_self i)))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hH (i : Fin k ⊕ Fin r') : (H i).IsWeightedHomogeneous (Sum.elim D.w D₀.w) (Sum.elim D.e D₀.w i) := by
    cases i with
    | inl i => exact (D.homogeneous i).rename Sum.inl (fun _ ↦ rfl)
    | inr i =>
      change (X (Sum.inr i) - rename Sum.inl (Q i)).IsWeightedHomogeneous (Sum.elim D.w D₀.w) (D₀.w i)
      exact (isWeightedHomogeneous_X ℂ (Sum.elim D.w D₀.w) (Sum.inr i)).sub
        ((hQ i).rename Sum.inl (fun _ ↦ rfl))
  have hWt (i : Fin k ⊕ Fin r') (j : Fin r ⊕ Fin k')
      (hh : Sum.elim D.e D₀.w i ≠ Sum.elim D.w D₀.e j) : Φ (H i) j = 0 := by
    cases j with
    | inl j => exact coeffDeriv_weight _ (hH i) hh.symm
    | inr j =>
      have hN : Sum.elim D.e D₀.w i ≠ e := by simpa [he j] using hh
      have hh := specialize_weight hP (hH i)
      have hC : weightedHomogeneousComponent D₀.w e (specialize P (H i)) = 0 := by
        ext u
        rw [coeff_weightedHomogeneousComponent]
        by_cases hu : Finsupp.weight D₀.w u = e
        · have hZ : (specialize P (H i)).coeff u = 0 := by
            by_contra hn
            exact hN ((hh hn).symm.trans hu)
          simp [hu,hZ]
        · simp [hu]
      change l₀ (weightedHomogeneousComponent D₀.w e (specialize P (H i))) j = 0
      rw [hC,map_zero]
      rfl
  have hCard : Fintype.card (Fin k ⊕ Fin r') = Fintype.card (Fin r ⊕ Fin k') := by
    simp only [Fintype.card_sum,Fintype.card_fin,D.codim,D₀.codim]
    omega
  have hFinal := weight_sum_eq_of_spanning (Sum.elim D.e D₀.w) (Sum.elim D.w D₀.e) (Φ ∘ H)
    hSpan hCard hWt f
  simpa only [Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inl, Sum.elim_inr] using hFinal

private theorem degreeOne_component_eval_zero (d : Data) {p : MvPolynomial (Fin d.n) ℂ}
    (hp : degreeOneEval d p = 0) (m : ℕ) :
    degreeOneEval d (homogeneousComponent m p) = 0 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let S := Finset.range (p.totalDegree+1)
  have he (j : ℕ) : degreeOneEval d (homogeneousComponent j p) ∈ ThetaPiece d j :=
    evaluate_weighted_homogeneous τ d.n 1 (fun i ↦ (degreeOneSections d i).val)
      (fun i ↦ by simpa only [Pi.one_apply,Nat.mul_one,ThetaPiece] using (degreeOneSections d i).property)
      (homogeneousComponent_isHomogeneous _ _)
  have hs : ∑ j ∈ S, degreeOneEval d (homogeneousComponent j p) = 0 := by
    rw [← map_sum]
    change degreeOneEval d (∑ j ∈ Finset.range (p.totalDegree+1), homogeneousComponent j p) = 0
    rw [sum_homogeneousComponent,hp]
  have h := CubicPresentation.sum_theta_sections_eq_zero d.n d.hn τ S
    (fun j ↦ degreeOneEval d (homogeneousComponent j p)) (fun j _ ↦ he j) hs
  by_cases hm : m ∈ S
  · exact h m hm
  · have hm' : p.totalDegree < m := by dsimp [S] at hm; simp only [Finset.mem_range] at hm; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero (n := m) (φ := p) hm',map_zero]

private theorem degreeOneEval_injective_degreeOne (d : Data) {p : MvPolynomial (Fin d.n) ℂ}
    (h : p.IsHomogeneous 1) (hp : degreeOneEval d p = 0) : p = 0 := by
  classical
  have hspan : p ∈ Submodule.span ℂ (Set.range (X : Fin d.n → MvPolynomial (Fin d.n) ℂ)) :=
    homogeneousSubmodule_one_eq_span_X.le h
  rw [← Fintype.range_linearCombination] at hspan
  obtain ⟨a,ha⟩ := hspan
  rw [Fintype.linearCombination_apply] at ha
  have hLi : LinearIndependent ℂ (fun i ↦ (degreeOneSections d i).val) :=
    LinearIndependent.map' ((thetaBasisByOrder d 1 (by decide)).linearIndependent.comp
      (fun i ↦ Fin.cast (Nat.mul_one d.n).symm i) (finCongr (Nat.mul_one d.n).symm).injective)
      (ThetaPiece d 1).subtype (Submodule.ker_subtype _)
  have hh := hp
  conv_lhs at hh => rw [← ha,map_sum]
  simp only [map_smul,degreeOneEval_X] at hh
  have h0 := (Fintype.linearIndependent_iff.mp hLi) _ hh
  rw [← ha]
  simp only [h0,zero_smul,Finset.sum_const_zero]

private theorem const_and_linear_eq_zero_of_degreeOne_eval (d : Data)
    {p : MvPolynomial (Fin d.n) ℂ} (hp : degreeOneEval d p = 0) :
    constantCoeff p = 0 ∧ homogeneousComponent 1 p = 0 := by
  constructor
  · have h := degreeOne_component_eval_zero d hp 0
    rw [homogeneousComponent_zero, degreeOneEval, aeval_C] at h
    exact (algebraMap ℂ (ℂ → ℂ)).injective (h.trans (map_zero _).symm)
  · exact degreeOneEval_injective_degreeOne d (homogeneousComponent_isHomogeneous _ _)
      (degreeOne_component_eval_zero d hp 1)

private def quadraticEvaluation (d : Data) :
    homogeneousSubmodule (Fin d.n) ℂ 2 →ₗ[ℂ] ThetaPiece d 2 where
  toFun p := ⟨degreeOneEval d p.val,
    evaluate_weighted_homogeneous ⟨d.τ,d.hτ⟩ d.n 1 _ (fun i ↦ by
      simpa only [Pi.one_apply,Nat.mul_one,ThetaPiece] using (degreeOneSections d i).property)
      p.property⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' t p := Subtype.ext (map_smul _ _ _)

private theorem quadraticEvaluation_surjective (d : Data) (hn : 3 ≤ d.n) :
    Function.Surjective (quadraticEvaluation d) := by
  intro f
  obtain ⟨p,hp,he⟩ := theta_degree_one_generates d hn 2 f
  exact ⟨⟨p,hp⟩,Subtype.ext he⟩

private def hc₂ {ι : Type*} : MvPolynomial ι ℂ →ₗ[ℂ] homogeneousSubmodule ι ℂ 2 :=
  (homogeneousComponent 2).codRestrict _ (fun _ ↦ homogeneousComponent_isHomogeneous _ _)

private theorem hc₂_mul {ι : Type*} (p q : MvPolynomial ι ℂ)
    (hq₀ : constantCoeff q = 0) (hq₁ : homogeneousComponent 1 q = 0) :
    hc₂ (p*q) = constantCoeff p • hc₂ q := by
  apply Subtype.ext
  change homogeneousComponent 2 (p*q) = constantCoeff p • homogeneousComponent 2 q
  rw [homogeneousComponent_two_mul, hq₁, ← constantCoeff_eq q, hq₀, mul_zero, zero_smul, add_zero, add_zero]
  rfl

/-- A theta ring admitting a cone presentation of this form has degree at most four. -/
theorem ThetaCone.degree_le_four (D : ThetaCone d r k) : d.n ≤ 4 := by
  classical
  by_contra! h
  have hn : 3 ≤ d.n := by omega
  have hA (i : Fin r) : ∃ p : MvPolynomial (Fin d.n) ℂ, p.IsHomogeneous (D.w i) ∧ degreeOneEval d p = D.x i :=
    theta_degree_one_generates d hn _ ⟨D.x i,D.generator_mem i⟩
  choose P hP hPe using hA
  have hB (i : Fin d.n) : ∃ q : MvPolynomial (Fin r) ℂ, q.IsWeightedHomogeneous D.w 1 ∧ aeval D.x q = (degreeOneSections d i).val :=
    (D.presentation.2 1).ge (degreeOneSections d i).property
  choose Q hQ hQe using hB
  let E : MvPolynomial (Fin r ⊕ Fin d.n) ℂ →ₐ[ℂ] (ℂ → ℂ) := aeval (Sum.elim D.x (fun i ↦ (degreeOneSections d i).val))
  let I := RingHom.ker E.toRingHom
  let H : Fin k ⊕ Fin d.n → MvPolynomial (Fin r ⊕ Fin d.n) ℂ :=
    Sum.elim (fun j ↦ rename Sum.inl (D.R j)) (graphEquationsOther Q)
  have hIH : I = Ideal.span (Set.range H) :=
    evaluation_ker_join_other (fun i ↦ (degreeOneSections d i).val) D.x Q hQe D.R D.presentation.1
  have hPev : (degreeOneEval d).comp (specialize P) = E := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i with
    | inl i => simpa [specialize,E] using hPe i
    | inr i => simp [specialize,E,degreeOneEval_X]
  have hPI (p : MvPolynomial (Fin r ⊕ Fin d.n) ℂ) (hp : p ∈ I) : degreeOneEval d (specialize P p) = 0 := by
    rw [← AlgHom.comp_apply,hPev]
    exact RingHom.mem_ker.mp hp
  have hConstP (p : MvPolynomial (Fin r ⊕ Fin d.n) ℂ) : constantCoeff (specialize P p) = constantCoeff p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [specialize]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,map_mul,hp]
      cases i with
      | inl i => simp [specialize,constantCoeff_of_positive (hP i) (D.positive i)]
      | inr i => simp [specialize]
  let V := LinearMap.ker (quadraticEvaluation d)
  let inc : V →ₗ[ℂ] homogeneousSubmodule (Fin d.n) ℂ 2 := V.subtype
  have hinc : LinearMap.ker inc = ⊥ := Submodule.ker_subtype V
  have hleft : ∃ L : homogeneousSubmodule (Fin d.n) ℂ 2 →ₗ[ℂ] V,
      L.comp inc = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K := ℂ) (V := ↥V)
      (V' := ↥(homogeneousSubmodule (Fin d.n) ℂ 2)) inc hinc
  obtain ⟨L,hL⟩ := hleft
  let Φ : MvPolynomial (Fin r ⊕ Fin d.n) ℂ →ₗ[ℂ] (Fin r → ℂ) × V :=
    { toFun := fun p ↦ (fun i ↦ coeffDeriv (Sum.inl i) p, L (hc₂ (specialize P p)))
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun a p ↦ by ext <;> simp }
  have hΦmul (a p : MvPolynomial (Fin r ⊕ Fin d.n) ℂ) (hp : p ∈ I) :
      Φ (a*p) = constantCoeff a • Φ p := by
    obtain ⟨hp0,hp1⟩ := const_and_linear_eq_zero_of_degreeOne_eval d (hPI p hp)
    refine Prod.ext (funext fun i ↦ coeffDeriv_mul _ _ _ ((hConstP p).symm.trans hp0)) ?_
    change L (hc₂ (specialize P (a*p))) = constantCoeff a • L (hc₂ (specialize P p))
    rw [map_mul,hc₂_mul _ _ hp0 hp1,hConstP,map_smul]
  have hD (q : MvPolynomial (Fin d.n) ℂ) (i : Fin r) : coeffDeriv (Sum.inl i) (rename Sum.inr q) = 0 := by
    have hh : pderiv (Sum.inl i) (rename Sum.inr q) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact Sum.inl_ne_inr hj.symm
    simp [coeffDeriv,hh]
  have gGraph (i : Fin r) : graphEquations P i ∈ I := by
    apply RingHom.mem_ker.mpr
    change aeval (Sum.elim D.x (fun i ↦ (degreeOneSections d i).val))
      (X (Sum.inl i) - rename Sum.inr (P i)) = 0
    rw [map_sub,aeval_X,aeval_rename]
    exact sub_eq_zero.mpr (hPe i).symm
  have hFg (i : Fin r) : Φ (graphEquations P i) = (Pi.single i 1,0) := by
    apply Prod.ext
    · funext j
      change coeffDeriv (Sum.inl j) (X (Sum.inl i) - rename Sum.inr (P i)) = _
      rw [map_sub,hD,sub_zero]
      by_cases hij : i = j
      · subst j; simp [coeffDeriv]
      · simp [coeffDeriv, pderiv_X_of_ne (Sum.inl_injective.ne hij), Pi.single_eq_of_ne (Ne.symm hij)]
    · change L (hc₂ (specialize P (X (Sum.inl i) - rename Sum.inr (P i)))) = 0
      rw [map_sub,specialize_rename,show specialize P (X (Sum.inl i)) = P i by simp [specialize],sub_self,
        map_zero,map_zero]
  have hFq (v : V) : Φ (rename Sum.inr v.val.val) = (0,v) := by
    apply Prod.ext
    · exact funext fun i ↦ hD _ _
    · change L (hc₂ (specialize P (rename Sum.inr v.val.val))) = v
      rw [specialize_rename]
      have hHC : hc₂ v.val.val = v.val := Subtype.ext (homogeneousComponent_eq_self v.val.property)
      rw [hHC]
      exact LinearMap.congr_fun hL v
  have hSpan : Submodule.span ℂ (Set.range (Φ ∘ H)) = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    rintro ⟨x,v⟩
    let p : MvPolynomial (Fin r ⊕ Fin d.n) ℂ :=
      (∑ i, x i • graphEquations P i) + rename Sum.inr v.val.val
    have hv : rename Sum.inr v.val.val ∈ I := by
      apply RingHom.mem_ker.mpr
      change aeval (Sum.elim D.x (fun i ↦ (degreeOneSections d i).val)) (rename Sum.inr v.val.val) = 0
      rw [aeval_rename]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp v.property)
    have hp : p ∈ I := I.add_mem (I.sum_mem (fun i _ ↦ by
      rw [← C_mul']
      exact I.mul_mem_left _ (gGraph i))) hv
    have hxp : Φ p = (x,v) := by
      simp only [p,map_add,map_sum,map_smul,hFg,hFq,Prod.smul_mk,smul_zero]
      let incl := LinearMap.inl ℂ (Fin r → ℂ) V
      have he : ∑ i, (x i • Pi.single i (1 : ℂ), (0 : V)) =
          incl (∑ i, x i • Pi.single i (1 : ℂ)) := by rw [map_sum]; rfl
      have hx : ∑ i, x i • Pi.single i (1 : ℂ) = x := by
        funext i
        rw [Finset.sum_apply,Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · simp
      rw [he,hx]
      simp [incl]
    rw [← hxp]
    have hp' : p ∈ Ideal.span (Set.range H) := hIH ▸ hp
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp'
    rw [← ha,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [hΦmul _ _ (hIH.ge (Ideal.subset_span (Set.mem_range_self i)))]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hs : Function.Surjective (Fintype.linearCombination ℂ (Φ ∘ H)) := by
    rw [← LinearMap.range_eq_top,Fintype.range_linearCombination,hSpan]
  have hdim := LinearMap.finrank_le_finrank_of_surjective hs
  have : Module.Free ℂ ↥V := Module.Free.of_divisionRing ℂ ↥V
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_fin,D.codim] at hdim
  have hV := LinearMap.finrank_range_add_finrank_ker (quadraticEvaluation d)
  rw [LinearMap.range_eq_top.mpr (quadraticEvaluation_surjective d hn),finrank_top,thetaPiece_finrank,
    ite_eq_right (by decide : (2 : ℕ) ≠ 0),TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,
    Nat.multichoose_eq, show d.n+2-1 = d.n+1 by omega,Nat.choose_two_right,
    Nat.add_sub_cancel d.n 1] at hV
  change k+2 + Module.finrank ℂ V ≤ k+d.n at hdim
  change d.n*2 + Module.finrank ℂ V = (d.n+1)*d.n/2 at hV
  have hM : d.n * 6 ≤ (d.n+1)*d.n := by nlinarith
  omega

end FormalNeighborhoods
