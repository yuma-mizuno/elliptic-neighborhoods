module

public import FormalNeighborhoods.Analytic.Equation.Volume.Algebra
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Log volumes for analytic families

For an analytic family of lifted weighted equations and deck charts, the invariant normalized
log density can be chosen jointly analytically in the parameters and the base.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries
open scoped Matrix

variable {d : Data} {r k : ℕ}

namespace ThetaCone

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P}

private theorem joint_inverse {F : P → Series} (eF : JointAnalyticAt F p) (hF : ∀ t, IsUnit (F t)) :
    JointAnalyticAt (fun t ↦ (↑(hF t).unit⁻¹ : Series)) p := by
  let g (t : P) : Series := ↑(hF t).unit⁻¹
  have hU (t : P) : F t * g t = 1 := (hF t).mul_val_inv
  have h₀ (t : P) (z : ℂ) : coeff 0 (F t) z ≠ 0 := by
    have h := hF t
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, Pi.isUnit_iff] at h
    exact (h z).ne_zero
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro z
    let R (q : P × ℂ) := ∑ l ∈ Finset.range j, coeff l (g q.1) q.2 * coeff (j-l) (F q.1) q.2
    have eR : AnalyticAt ℂ R (p,z) :=
      analyticAt_finset_sum_apply _ fun l hl ↦ (ih l (Finset.mem_range.mp hl) z).mul (eF (j-l) z)
    have eOne := JointAnalyticAt.one p j z
    refine ((eOne.sub eR).div (eF 0 z) (h₀ p z)).congr ?_
    apply Filter.Eventually.of_forall
    intro q
    change (coeff j (1 : Series) q.2 - R q) / coeff 0 (F q.1) q.2 = coeff j (g q.1) q.2
    apply (div_eq_iff (h₀ q.1 q.2)).2
    have hh := congrArg (fun U : Series ↦ coeff j U q.2) (hU q.1)
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
      Nat.sub_self,Pi.add_apply,Finset.sum_apply] at hh
    change R q + coeff j (g q.1) q.2 * coeff 0 (F q.1) q.2 = coeff j (1 : Series) q.2 at hh
    exact sub_eq_of_eq_add' hh.symm

private theorem joint_matrix_product {ι α β : Type*} [Fintype ι]
    {A : P → Matrix α ι Series} {B : P → Matrix ι β Series}
    (hA : ∀ i j, JointAnalyticAt (fun t ↦ A t i j) p)
    (hB : ∀ i j, JointAnalyticAt (fun t ↦ B t i j) p) (i : α) (j : β) :
    JointAnalyticAt (fun t ↦ (A t * B t) i j) p := by
  simp only [Matrix.mul_apply]
  exact JointAnalyticAt.sum _ fun l _ ↦ (hA i l).mul (hB l j)

private theorem joint_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : P → Matrix ι ι Series}
    (hA : ∀ i j, JointAnalyticAt (fun t ↦ A t i j) p) (i j : ι) :
    JointAnalyticAt (fun t ↦ (A t).adjugate i j) p := by
  simp only [Matrix.adjugate_apply]
  apply JointAnalyticAt.det
  intro l m
  by_cases hl : l = j
  · subst l
    simp only [Matrix.updateRow_self]
    by_cases hm : m = i
    · subst m
      simpa only [Pi.single_eq_same] using JointAnalyticAt.one p
    · simpa only [Pi.single_eq_of_ne hm] using
        (JointAnalyticAt.const (p := p) Entire.zero)
  · simpa only [Matrix.updateRow_ne hl] using hA l m

private theorem joint_equationJacobian {L : P → Fin r → Series}
    (hL : ∀ i, JointAnalyticAt (fun t ↦ L t i) p)
    {G : P → Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ}
    (hG : ∀ j, AnalyticPolynomialAt (fun t ↦ G t j) p) (j : Fin k) (i : Fin r) :
    JointAnalyticAt (fun t ↦ equationJacobian (G t) (L t) j i) p := by
  classical
  apply JointAnalyticAt.aeval _ ((hG j).pderiv (Sum.inr i))
  rintro (_|i)
  · exact JointAnalyticAt.X p
  · exact hL i

private theorem joint_rightInverseFromFrame {A : P → Matrix (Fin k) (Fin r) Series}
    (hA : ∀ i j, JointAnalyticAt (fun t ↦ A t i j) p)
    {B₀ : Matrix (Fin r) (Fin k) Series} (hB₀ : ∀ i j, Entire (B₀ i j))
    (hU : ∀ t, IsUnit (A t * B₀).det) (i : Fin r) (j : Fin k) :
    JointAnalyticAt (fun t ↦ rightInverseFromFrame (A t) B₀ (hU t) i j) p := by
  have hQ (i j : Fin k) : JointAnalyticAt (fun t ↦ (A t * B₀) i j) p :=
    joint_matrix_product (A := A) (B := fun _ ↦ B₀) hA
      (fun i j ↦ JointAnalyticAt.const (hB₀ i j)) i j
  have hI : JointAnalyticAt (fun t ↦ (↑(hU t).unit⁻¹ : Series)) p :=
    joint_inverse (JointAnalyticAt.det hQ) hU
  exact joint_matrix_product (A := fun _ ↦ B₀) (B := fun t ↦
    (↑(hU t).unit⁻¹ : Series) • (A t * B₀).adjugate)
    (fun i j ↦ JointAnalyticAt.const (hB₀ i j))
    (fun i j ↦ hI.mul (joint_adjugate hQ i j)) i j

private theorem joint_volumeDensity (D : ThetaCone d r k) {L : P → Fin r → Series}
    (hL : ∀ i, JointAnalyticAt (fun t ↦ L t i) p)
    {B : P → Matrix (Fin r) (Fin k) Series} (hB : ∀ i j, JointAnalyticAt (fun t ↦ B t i j) p) :
    JointAnalyticAt (fun t ↦ equationVolumeDensity D (L t) (B t)) p := by
  apply JointAnalyticAt.det
  intro i j
  cases j with
  | inl j =>
    fin_cases j
    · exact ((JointAnalyticAt.const (entire_natCast _)).mul (hL (D.volumeIndex i))).sub
        (hL (D.volumeIndex i)).euler_op
    · exact (hL (D.volumeIndex i)).dz
  | inr j => exact hB (D.volumeIndex i) j

private theorem joint_normalizeVolumeDensity {U : P → Series} (eU : JointAnalyticAt U p)
    (hU : coeff 0 (U p) 0 ≠ 0) : JointAnalyticAt (fun t ↦ normalizeVolumeDensity (U t)) p := by
  have harg : AnalyticAt ℂ (fun t : P ↦ (t,(0 : ℂ))) p := analyticAt_id.prod analyticAt_const
  have ez : AnalyticAt ℂ (fun q : P × ℂ ↦ coeff 0 (U q.1) q.2) (p,0) := eU 0 0
  have ea : AnalyticAt ℂ (fun t ↦ coeff 0 (U t) 0) p :=
    AnalyticAt.comp (x := p) (f := fun t : P ↦ (t,(0 : ℂ))) ez harg
  exact (JointAnalyticAt.scalar (ea.inv hU)).mul eU

/-- In a jointly analytic family of weighted equations and their lifts, the normalized
complete-intersection volume can be chosen jointly analytic in every coefficient. -/
theorem exists_equationVolume_family (D : ThetaCone d r k)
    (L : P → Fin r → Series) (eL : ∀ p i, JointAnalyticAt (fun t ↦ L t i) p)
    (pL : ∀ t i, PeriodicSeries (L t i)) (hL : ∀ t i, coeff 0 (L t i) = D.x i)
    (G : P → Fin k → MvPolynomial (Unit ⊕ Fin r) ℂ)
    (eG : ∀ p j, AnalyticPolynomialAt (fun t ↦ G t j) p)
    (hg : ∀ t j, (G t j).IsWeightedHomogeneous (coneWeights D.w) (D.e j))
    (hg₀ : ∀ t j, specializeNormal r (G t j) = D.R j)
    (hLG : ∀ t j, poleNumeratorEval (L t) (G t j) = 0)
    (T : P → ChartMap) (eZ : ∀ t, Entire (T t).Z) (eR : ∀ t, Entire (T t).R)
    (hZ : ∀ t, coeff 0 (T t).Z = fun z ↦ z + d.τ)
    (hR : ∀ t z, coeff 0 (T t).R z ≠ 0)
    (hT : ∀ t i, (T t).act (L t i) = (T t).R ^ D.w i * L t i) :
    ∃ U : P → Series, (∀ p, JointAnalyticAt U p) ∧ ∀ t, (T t).IsVolume (U t) ∧ coeff 0 (U t) = 1 := by
  obtain ⟨B',hB',hAB'⟩ := D.periodic_jacobian_rightInverse
  let B₀ := constantMatrix B'
  let A (t : P) := equationJacobian (G t) (L t)
  have hU (t : P) : IsUnit (A t * B₀).det :=
    invertible_frame (D.equationJacobian_frame_leading (hL t) (hg₀ t) B' hAB')
  let B (t : P) := rightInverseFromFrame (A t) B₀ (hU t)
  let U (t : P) := equationVolumeDensity D (L t) (B t)
  have hB (t : P) : (∀ i j, Entire (B t i j) ∧ PeriodicSeries (B t i j)) ∧ A t * B t = 1 :=
    rightInverseFromFrame_spec (equationJacobian_regular (fun i ↦ (eL t i).entire) (pL t) (G t))
      (constantMatrix_regular B' hB') (hU t)
  have hU' (t : P) : Entire (U t) ∧ PeriodicSeries (U t) ∧ (∀ z, coeff 0 (U t) z ≠ 0) ∧
      (T t).act (U t) * (T t).logJac = U t * (T t).R :=
    D.equation_volume_density_spec (fun i ↦ (eL t i).entire) (pL t) (hL t)
      (hg t) (hLG t) (eZ t) (eR t) (Series.isUnit_iff.mpr (hR t)) (hT t) (hB t).1 (hB t).2
  refine ⟨fun t ↦ normalizeVolumeDensity (U t),?_,?_⟩
  · intro p
    have eA (i j) : JointAnalyticAt (fun t ↦ A t i j) p :=
      joint_equationJacobian (eL p) (eG p) i j
    have eB (i j) : JointAnalyticAt (fun t ↦ B t i j) p :=
      joint_rightInverseFromFrame eA (fun i j ↦ (constantMatrix_regular B' hB' i j).1) hU i j
    have eU : JointAnalyticAt U p := joint_volumeDensity D (eL p) eB
    exact joint_normalizeVolumeDensity eU ((hU' p).2.2.1 0)
  · intro t
    obtain ⟨eU,pU,hn,hv⟩ := hU' t
    exact normalizeVolumeDensity_spec (hZ t) (hR t) eU pU hn hv

end Family
end ThetaCone
end FormalNeighborhoods
