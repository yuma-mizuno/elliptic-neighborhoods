module

public import FormalNeighborhoods.DegreeNine.Holomorphic.Solve
public import FormalNeighborhoods.Formal.Family.Calculus
import FormalNeighborhoods.Theta.Analytic

/-!
# Analytic dependence of the lifting obstruction

The wall product, theta sections, and obstruction pairing are holomorphic in
the period on the upper half-plane. The pairing uses an integral over one
period in the additive base coordinate.
-/

public section
noncomputable section
namespace DegreeNine

open PowerSeries Filter MeasureTheory
open FormalNeighborhoods (JointAnalyticAt analyticAt_partial_deriv analyticAt_period_integral)
open scoped Topology

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem joint_wall {w : ℂ → Walls} {τ : ℂ}
    (hw : ∀ j k, AnalyticAt ℂ (fun t ↦ w t j k) τ) (s : ℚ) :
    JointAnalyticAt (fun t ↦ wall t (w t) s) τ := by
  intro j z
  simp only [wall, coeff_mk]
  by_cases h : 0 < j ∧ ((⌊s * j⌋ : ℤ) : ℚ) = s * j
  · have hj : 9*j ≠ 0 := by omega
    let : NeZero (9*j) := ⟨hj⟩
    simp only [ite_eq_left h, atIndex, dite_eq_right hj]
    let k := (ZMod.finEquiv (9*j)).symm (⌊s * j⌋ : ℤ)
    have hw' : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ w p.1 j k) (τ,z) := by
      exact (hw j k).comp (g := fun t ↦ w t j k)
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (x := (τ,z)))
    exact hw'.mul (by unfold Function.Periodic.qParam; fun_prop)
  · simp only [ite_eq_right h]
    exact analyticAt_const

/-- The ordered wall step preserves joint analyticity in the period and base point when all wall
coordinates vary analytically. -/
theorem jointAnalyticAt_step {U : ℂ → Series} {w : ℂ → Walls} {τ : ℂ}
    (hU : JointAnalyticAt U τ) (hw : ∀ j k, AnalyticAt ℂ (fun t ↦ w t j k) τ) (a M : ℕ) :
    JointAnalyticAt (fun t ↦ step t (w t) a M (U t)) τ := by
  unfold DegreeNine.step
  induction slopes M with
  | nil =>
    intro j z
    simp only [List.foldr_nil, coeff_mk]
    let t (p : ℂ × ℂ) := TauCeti.thetaFactor 9 p.1 0 0 0 1 p.2
    have ht : AnalyticAt ℂ t (τ,z) := by
      unfold t
      simp only [TauCeti.thetaFactor_def]
      fun_prop
    have hshift : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1, p.2+p.1)) (τ,z) :=
      analyticAt_fst.prod (analyticAt_snd.add analyticAt_fst)
    have hc : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ coeff j (U p.1) (p.2+p.1)) (τ,z) :=
      AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ coeff j (U p.1) p.2)
        (f := fun p : ℂ × ℂ ↦ (p.1,p.2+p.1)) (x := (τ,z)) (hU j (z+τ)) hshift
    exact ((ht.pow j).mul ((ht.inv (TauCeti.thetaFactor_ne_zero _ _ _)).pow a)).mul hc
  | cons s ss ih =>
    simp only [List.foldr_cons]
    simp only [flow_eq]
    exact (joint_wall hw s).poleFlow ih a

/-- The constant-term pairing of two analytic families of polar numerators is analytic in the
period. -/
theorem obstruction_analyticAt {w : ℂ → Walls} {U V : ℂ → Series} {τ : ℂ}
    (hw : ∀ j k, AnalyticAt ℂ (fun t ↦ w t j k) τ)
    (hU : JointAnalyticAt U τ) (hV : JointAnalyticAt V τ) (a m : ℕ) :
    AnalyticAt ℂ (fun t ↦ obstruction t (w t) a m (U t) (V t)) τ := by
  have hJoint := ((jointAnalyticAt_step hU hw a m).sub hU).mul hV
  simp only [obstruction, TauCeti.twistedFourierCoeff_eq_integral, Int.cast_zero, Complex.ofReal_zero,
    add_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  exact analyticAt_period_integral (hJoint m)

/-- The Gaussian-normalized theta basis has a jointly analytic representative
before bundling it as a section. -/
theorem thetaFunction_analyticAt (n : ℕ) (hn : 0 < n) (j : Fin n) {τ z : ℂ}
    (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ gaussian p.1 n j.val *
      TauCeti.characteristicTheta n p.1 0 0 j.val p.2) (τ,z) := by
  refine AnalyticAt.mul ?_ (FormalNeighborhoods.analyticAt_characteristicTheta n hn j hτ)
  unfold gaussian Function.Periodic.qParam
  fun_prop

/-- The theta bracket preserves joint analyticity in the period and elliptic base coordinate. -/
theorem bracket_analyticAt (a b : ℕ) {F G : ℂ → ℂ → ℂ} {τ z : ℂ}
    (hF : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ F p.1 p.2) (τ,z))
    (hG : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ G p.1 p.2) (τ,z)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ bracket a b (F p.1) (G p.1) p.2) (τ,z) := by
  have hD₁ := analyticAt_partial_deriv hF
  have hD₂ := analyticAt_partial_deriv hG
  exact (((analyticAt_const.mul hG).mul hD₁).sub ((analyticAt_const.mul hF).mul hD₂)).div_const

end DegreeNine
