module

public import FormalNeighborhoods.Naturality.Extension

/-! Cancellation and division in finite jets of the polar transformation. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


variable {F G Z V U : Series}

theorem Entire.power (eF : Entire F) (m : ℕ) : Entire (F^m) :=
  ((⟨F,eF⟩ : entireSeries)^m).property

theorem Entire.of_division (eU : Entire U) (hu : IsUnit U) (e : Entire (U*F)) : Entire F := by
  have hn : ∀ z, coeff 0 U z ≠ 0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, Pi.isUnit_iff] at hu
    exact fun z ↦ (hu z).ne_zero
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let S := ∑ j ∈ Finset.range i, coeff j F * coeff (i-j) U
    have eS (z : ℂ) : AnalyticAt ℂ S z := by
      unfold S
      apply Finset.analyticAt_sum
      exact fun j hj ↦ (ih j (Finset.mem_range.mp hj) z).mul (eU _ z)
    have h : coeff i F = (coeff i (U * F) - S) / coeff 0 U := by
      funext z
      rw [Pi.div_apply,eq_div_iff (hn z),Pi.sub_apply,mul_comm U F,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
        Nat.sub_self,Pi.add_apply,Pi.mul_apply]
      change _ = S z + _ - S z
      ring
    rw [h]
    exact fun z ↦ ((e i z).sub (eS z)).div (eU 0 z) (hn z)

theorem Entire.normal_tail (eV : Entire V) : Entire (tail V) :=
  fun i z ↦ by rw [coeff_tail]; exact eV _ _

theorem pull_power (Z : Series) (hv : coeff 0 V = 0) (eF : Entire F) (m : ℕ) :
    pull Z V (F^m) = pull Z V F ^ m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,pull_one]
  | succ m ih => rw [pow_succ,pull_mul_entire hv (eF.power m) eF,ih,pow_succ]

theorem cancel_X_left (he : (X : Series) * F = X * G) : F = G := by
  apply PowerSeries.ext
  intro i
  simpa only [coeff_succ_X_mul] using congrArg (coeff (i+1)) he

theorem cancel_X_pow_left (m : ℕ) (he : (X : Series)^m * F = X^m * G) : F = G := by
  induction m with
  | zero => simpa using he
  | succ m ih =>
    rw [pow_succ',mul_assoc,mul_assoc] at he
    exact ih (cancel_X_left he)

theorem HarmonicChart.reflect_jet (s : HarmonicChart h μ) (eF : Entire F) (eG : Entire G)
    (he : JetEq m (pull s.Z s.T F) (pull s.Z s.T G)) : JetEq m F G := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have h₀ (j : ℕ) (hj : j < i) : coeff j (F-G) = 0 := by
      rw [map_sub,ih j hj (hj.trans hi),sub_self]
    funext z
    have e := coeff_pull_of_vanish (Z := s.Z) (F := F-G) (congrFun s.normal_zero z) i
      (fun j hj ↦ by rw [h₀ j hj])
    rw [pull_sub_entire eF eG,map_sub,map_sub,he _ hi,sub_self,s.base,s.normal_one,
      Pi.one_apply,one_pow,mul_one,Pi.zero_apply,Pi.sub_apply] at e
    exact sub_eq_zero.mp e.symm

theorem standardChart_pole {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (h : Walls d) (a : ℕ) (eF : Entire F) :
    JetEq (m+1) ((standardChart h μ).R^a * poleStandardStep h ss a F)
      ((standardChart h μ).act F) := by
  have e := poleStandardStep_clear h ss a eF
  rw [hamiltonStep_eq_standardStep] at e
  have he : tail (standardStep h ss X)^a * poleStandardStep h ss a F = standardStep h ss F := by
    apply cancel_X_pow_left a
    rw [← mul_assoc,← mul_pow,x_mul_tail_of_zero (standardStep_X_zero _ _),e]
  have hr : JetEq (m+1) (standardChart h μ).R (tail (standardStep h ss X)) := by
    intro i hi
    have e' := jet_eq_jet_iff.mp (((standardChart_isWallAction h μ) m).2 ss hs).2 (i+1) (by omega)
    rw [coeff_succ_X_mul] at e'
    rw [coeff_tail]
    exact e'
  refine ((hr.pow a).mul (.refl _)).trans ?_
  rw [he]
  exact JetEq.symm (standardChart_act_agree h hs eF)

end FormalNeighborhoods
