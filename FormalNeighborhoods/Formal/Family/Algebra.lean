module

public import FormalNeighborhoods.Formal.Family.Calculus
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Algebra of jointly analytic coefficient families

Jointly analytic coefficient families are closed under finite algebraic operations, differentiation in the base variable, and fixed polynomial evaluation. A relative polynomial in an additional variable admits coefficients analytic near the parameter.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Filter WallConstantTerm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P}

theorem JointAnalyticAt.const {F : Series} (eF : Entire F) :
    JointAnalyticAt (fun _ : P ↦ F) p :=
  fun j z ↦ (eF j z).comp_of_eq analyticAt_snd rfl

theorem JointAnalyticAt.monomial {m : ℕ} {a : P → ℂ → ℂ}
    (ha : ∀ z, AnalyticAt ℂ (fun q : P × ℂ ↦ a q.1 q.2) (p,z)) :
    JointAnalyticAt (fun t ↦ monomial m (a t)) p := by
  intro j z
  simp only [coeff_monomial]
  by_cases hj : j = m
  · simp only [ite_eq_left hj]
    exact ha z
  · simp only [ite_eq_right hj, Pi.zero_apply]
    exact analyticAt_const

theorem JointAnalyticAt.C {a : P → ℂ → ℂ}
    (ha : ∀ z, AnalyticAt ℂ (fun q : P × ℂ ↦ a q.1 q.2) (p,z)) :
    JointAnalyticAt (fun t ↦ C (a t)) p := by
  intro j z
  simp only [coeff_C]
  by_cases hj : j = 0
  · simpa only [ite_eq_left hj] using ha z
  · simp only [ite_eq_right hj, Pi.zero_apply]
    exact analyticAt_const

theorem JointAnalyticAt.scalar {a : P → ℂ} (ha : AnalyticAt ℂ a p) :
    JointAnalyticAt (fun t ↦ algebraMap ℂ Series (a t)) p := by
  simp only [PowerSeries.algebraMap_apply]
  exact .C (fun z ↦ ha.comp_of_eq analyticAt_fst rfl)

theorem JointAnalyticAt.add {F G : P → Series}
    (hF : JointAnalyticAt F p) (hG : JointAnalyticAt G p) :
    JointAnalyticAt (fun t ↦ F t + G t) p := fun j z ↦ by
  exact ((hF j z).add (hG j z)).congr (Eventually.of_forall fun q ↦ by simp [Pi.add_apply])

theorem JointAnalyticAt.sum {ι : Type*} {F : ι → P → Series} (s : Finset ι)
    (hF : ∀ i ∈ s, JointAnalyticAt (F i) p) :
    JointAnalyticAt (fun t ↦ ∑ i ∈ s, F i t) p := fun j z ↦ by
  simpa only [map_sum,Finset.sum_apply] using
    analyticAt_finset_sum_apply s (fun i hi ↦ hF i hi j z)

theorem JointAnalyticAt.prod {ι : Type*} {F : ι → P → Series} (s : Finset ι)
    (hF : ∀ i ∈ s, JointAnalyticAt (F i) p) :
    JointAnalyticAt (fun t ↦ ∏ i ∈ s, F i t) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using one p
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

theorem JointAnalyticAt.dz {F : P → Series} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ FormalNeighborhoods.dz (F t)) p := fun j z ↦ by
  simpa only [coeff_dz] using analyticAt_partial_deriv (hF j z)

theorem JointAnalyticAt.euler_op {F : P → Series} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ FormalNeighborhoods.euler (F t)) p := fun j z ↦ by
  exact ((analyticAt_const (v := (j : ℂ))).mul (hF j z)).congr
    (Eventually.of_forall fun q ↦ by simp [coeff_euler])

theorem JointAnalyticAt.det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : P → Matrix ι ι Series}
    (hF : ∀ i j, JointAnalyticAt (fun t ↦ F t i j) p) :
    JointAnalyticAt (fun t ↦ (F t).det) p := by
  simp only [Matrix.det_apply']
  apply JointAnalyticAt.sum
  intro σ _
  apply JointAnalyticAt.mul _ (JointAnalyticAt.prod _ (fun i _ ↦ hF (σ i) i))
  exact JointAnalyticAt.const (by
    intro j z
    rw [← map_intCast (PowerSeries.C : (ℂ → ℂ) →+* Series), coeff_C]
    split_ifs <;> exact analyticAt_const)

theorem JointAnalyticAt.aeval_fixed {ι : Type*} {F : P → ι → Series}
    (hF : ∀ i, JointAnalyticAt (fun t ↦ F t i) p) (g : MvPolynomial ι ℂ) :
    JointAnalyticAt (fun t ↦ MvPolynomial.aeval (F t) g) p := by
  induction g using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.aeval_C] using
      (JointAnalyticAt.scalar (p := p) (analyticAt_const (v := a)))
  | add g h hg hh => simpa only [map_add] using hg.add hh
  | mul_X g i hg => simpa only [map_mul,MvPolynomial.aeval_X] using hg.mul (hF i)

/-- Polynomial dependence in the evaluation variables, with a fixed finite set of
monomials and analytic dependence of their coefficients on the parameters. -/
def AnalyticPolynomialAt {ι : Type*} (G : P → MvPolynomial ι ℂ) (p : P) : Prop :=
  ∃ s : Finset (ι →₀ ℕ), (∀ t, (G t).support ⊆ s) ∧
    ∀ a ∈ s, AnalyticAt ℂ (fun t ↦ (G t).coeff a) p

theorem AnalyticPolynomialAt.of_linear_combination {ι α : Type*} {s : Finset α}
    {c : α → P → ℂ} (hc : ∀ j ∈ s, AnalyticAt ℂ (c j) p) (g : α → MvPolynomial ι ℂ) :
    AnalyticPolynomialAt (fun t ↦ ∑ j ∈ s, MvPolynomial.C (c j t) * g j) p := by
  classical
  refine ⟨s.biUnion fun j ↦ (g j).support, fun t a ha ↦ ?_, fun a _ ↦ ?_⟩
  · by_contra h
    exact MvPolynomial.mem_support_iff.mp ha (by
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [MvPolynomial.coeff_C_mul,
        MvPolynomial.notMem_support_iff.mp (fun h' ↦ h (Finset.mem_biUnion.mpr ⟨j,hj,h'⟩)),
        mul_zero])
  · simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul] using
      analyticAt_finset_sum_apply s (f := fun j t ↦ c j t * (g j).coeff a) (fun j hj ↦
        ((hc j hj).mul (analyticAt_const (v := (g j).coeff a))).congr
          (Eventually.of_forall fun _ ↦ rfl))

theorem AnalyticPolynomialAt.exists_expansion {ι : Type*}
    {G : P → MvPolynomial ι ℂ} (hG : AnalyticPolynomialAt G p) :
    ∃ (s : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → P → ℂ),
      (∀ a ∈ s, AnalyticAt ℂ (c a) p) ∧ ∀ t,
      G t = ∑ a ∈ s, MvPolynomial.C (c a t) * MvPolynomial.monomial a 1 := by
  classical
  obtain ⟨s,hs,hc⟩ := hG
  refine ⟨s, fun a t ↦ (G t).coeff a, hc, fun t ↦ ?_⟩
  calc
    G t = ∑ a ∈ (G t).support, MvPolynomial.monomial a ((G t).coeff a) := (G t).as_sum
    _ = ∑ a ∈ s, MvPolynomial.monomial a ((G t).coeff a) := by
      apply Finset.sum_subset (hs t)
      intro a _ ha
      simp [MvPolynomial.notMem_support_iff.mp ha]
    _ = _ := by simp [MvPolynomial.C_mul_monomial]

theorem AnalyticPolynomialAt.pderiv {ι : Type*} [DecidableEq ι]
    {G : P → MvPolynomial ι ℂ} (hG : AnalyticPolynomialAt G p) (i : ι) :
    AnalyticPolynomialAt (fun t ↦ MvPolynomial.pderiv i (G t)) p := by
  obtain ⟨s,c,hc,h⟩ := hG.exists_expansion
  simp_rw [h, map_sum, MvPolynomial.pderiv_C_mul]
  exact of_linear_combination hc _

theorem JointAnalyticAt.aeval {ι : Type*} {F : P → ι → Series}
    (hF : ∀ i, JointAnalyticAt (fun t ↦ F t i) p)
    {G : P → MvPolynomial ι ℂ} (hG : AnalyticPolynomialAt G p) :
    JointAnalyticAt (fun t ↦ MvPolynomial.aeval (F t) (G t)) p := by
  obtain ⟨s,c,hc,h⟩ := hG.exists_expansion
  simp_rw [h, map_sum, map_mul, MvPolynomial.aeval_C]
  exact JointAnalyticAt.sum s fun a ha ↦ (JointAnalyticAt.scalar (hc a ha)).mul
    (aeval_fixed hF _)

end FormalNeighborhoods
