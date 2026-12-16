module

public import FormalNeighborhoods.Formal.Normalize.Unique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Analytic operations on families of formal charts

Joint analyticity in the parameter and base variable is preserved by finite-jet operations, by formal substitution, and by the chart Jacobian.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Filter MeasureTheory WallConstantTerm
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

theorem analyticAt_finset_sum_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ι → E → ℂ} {x : E} (s : Finset ι) (h : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun q ↦ ∑ i ∈ s, f i q) x :=
  (Finset.analyticAt_sum s h).congr (Eventually.of_forall fun q ↦ Finset.sum_apply q s f)

/-- Analyticity of each transverse coefficient as a function of both the parameter and the base
point, near the specified pair. -/
def JointAnalyticAt (F : P → Series) (p : P) : Prop :=
  ∀ j z, AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j (F q.1) q.2) (p,z)

theorem JointAnalyticAt.entire {F : P → Series} {p : P} (hF : JointAnalyticAt F p) :
    Entire (F p) := fun j z ↦ (hF j z).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem JointAnalyticAt.sub {F G : P → Series} {p : P}
    (hF : JointAnalyticAt F p) (hG : JointAnalyticAt G p) :
    JointAnalyticAt (fun t ↦ F t - G t) p := fun j z ↦ by
  exact ((hF j z).sub (hG j z)).congr (Eventually.of_forall fun q ↦ by simp [Pi.sub_apply])

theorem JointAnalyticAt.mul {F G : P → Series} {p : P}
    (hF : JointAnalyticAt F p) (hG : JointAnalyticAt G p) :
    JointAnalyticAt (fun t ↦ F t * G t) p := by
  intro j z
  have hs := analyticAt_finset_sum_apply (Finset.antidiagonal j)
    (f := fun i : ℕ × ℕ ↦ fun q : P × ℂ ↦ coeff i.1 (F q.1) q.2 * coeff i.2 (G q.1) q.2)
    fun i _ ↦ (hF i.1 z).mul (hG i.2 z)
  simpa only [coeff_mul, Finset.sum_apply, Pi.mul_apply] using hs

theorem JointAnalyticAt.one (p : P) : JointAnalyticAt (fun _ ↦ 1) p := by
  intro j z
  cases j with
  | zero =>
    simp only [coeff_zero_one, Pi.one_apply]
    exact analyticAt_const
  | succ j =>
    simp only [coeff_one, Nat.succ_ne_zero, ite_false, Pi.zero_apply]
    exact analyticAt_const

theorem JointAnalyticAt.X (p : P) : JointAnalyticAt (fun _ ↦ X) p := by
  intro j z
  rw [show (fun q : P × ℂ ↦ coeff j (PowerSeries.X : Series) q.2) =
      fun _ ↦ if j = 1 then 1 else (0 : ℂ) by
        funext q
        rw [coeff_X]
        split_ifs <;> rfl]
  exact analyticAt_const

theorem JointAnalyticAt.base (p : P) : JointAnalyticAt (fun _ ↦ Series.base) p := by
  intro j z
  cases j with
  | zero => simpa [Series.base] using (analyticAt_snd (𝕜 := ℂ) (p := (p,z)))
  | succ j => simp only [Series.base, coeff_C, Nat.succ_ne_zero, ite_false, Pi.zero_apply]; exact analyticAt_const

theorem JointAnalyticAt.pow {F : P → Series} {p : P} (hF : JointAnalyticAt F p) (j : ℕ) :
    JointAnalyticAt (fun t ↦ F t ^ j) p := by
  induction j with
  | zero => simpa only [pow_zero] using one p
  | succ j ih => simpa only [pow_succ] using ih.mul hF

theorem JointAnalyticAt.constCoeff {F : P → Series} {p : P} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ C (coeff 0 (F t))) p := by
  intro j z
  cases j with
  | zero => simpa only [coeff_zero_C] using hF 0 z
  | succ j => simp only [coeff_C, Nat.succ_ne_zero, ite_false, Pi.zero_apply]; exact analyticAt_const

theorem analyticAt_partial_deriv {F : P × ℂ → ℂ} {p : P} {z : ℂ}
    (hF : AnalyticAt ℂ F (p,z)) :
    AnalyticAt ℂ (fun q ↦ deriv (fun w : ℂ ↦ F (q.1,w)) q.2) (p,z) := by
  have ha := hF.fderiv.clm_apply (analyticAt_const (v := ((0,1) : P × ℂ)))
  exact ha.congr (hF.eventually_analyticAt.mono fun q hq ↦ by
    have hprod : HasDerivAt (fun w : ℂ ↦ (q.1,w)) ((0,1) : P × ℂ) q.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 hprod).deriv.symm)

theorem analyticAt_partial_iteratedDeriv {F : P × ℂ → ℂ} {p : P} (j : ℕ)
    (hF : ∀ z, AnalyticAt ℂ F (p,z)) (z : ℂ) :
    AnalyticAt ℂ (fun q : P × ℂ ↦ iteratedDeriv j (fun w : ℂ ↦ F (q.1,w)) q.2) (p,z) := by
  induction j generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using hF z
  | succ j ih =>
    simpa only [iteratedDeriv_succ] using analyticAt_partial_deriv (ih z)

theorem JointAnalyticAt.pull {Z V F : P → Series} {p : P}
    (hZ : JointAnalyticAt Z p) (hV : JointAnalyticAt V p) (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ Series.pull (Z t) (V t) (F t)) p := by
  intro m z
  let L (q : P × ℂ) := (q.1, coeff 0 (Z q.1) q.2)
  have hL : AnalyticAt ℂ L (p,z) := analyticAt_fst.prod (hZ 0 z)
  have ht (j k : ℕ) : AnalyticAt ℂ (fun q : P × ℂ ↦
      iteratedDeriv k (coeff j (F q.1)) (coeff 0 (Z q.1) q.2)) (p,z) :=
    (analyticAt_partial_iteratedDeriv k (hF j) (coeff 0 (Z p) z)).comp_of_eq hL rfl
  have hs := analyticAt_finset_sum_apply (Finset.range (m+1))
    (f := fun j (q : P × ℂ) ↦ ∑ k ∈ Finset.range (m+1-j),
      iteratedDeriv k (coeff j (F q.1)) (coeff 0 (Z q.1) q.2) / k.factorial *
      coeff m ((Z q.1 - C (coeff 0 (Z q.1)))^k * V q.1^j) q.2)
    (fun j _ ↦ analyticAt_finset_sum_apply (Finset.range (m+1-j))
      (f := fun k (q : P × ℂ) ↦
        iteratedDeriv k (coeff j (F q.1)) (coeff 0 (Z q.1) q.2) / k.factorial *
        coeff m ((Z q.1 - C (coeff 0 (Z q.1)))^k * V q.1^j) q.2)
      (fun k _ ↦ ((ht j k).div_const).mul ((((hZ.sub hZ.constCoeff).pow k).mul (hV.pow j)) m z)))
  simpa only [Finset.sum_apply, Series.pull, coeff_mk] using hs

theorem JointAnalyticAt.act {A : P → ChartMap} {F : P → Series} {p : P}
    (hZ : JointAnalyticAt (fun t ↦ (A t).Z) p) (hR : JointAnalyticAt (fun t ↦ (A t).R) p)
    (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ (A t).act (F t)) p :=
  hZ.pull ((JointAnalyticAt.X p).mul hR) hF

theorem JointAnalyticAt.compose {A B : P → ChartMap} {p : P}
    (hZ : JointAnalyticAt (fun t ↦ (A t).Z) p) (hR : JointAnalyticAt (fun t ↦ (A t).R) p)
    (kZ : JointAnalyticAt (fun t ↦ (B t).Z) p) (kR : JointAnalyticAt (fun t ↦ (B t).R) p) :
    JointAnalyticAt (fun t ↦ ((A t).compose (B t)).Z) p ∧
      JointAnalyticAt (fun t ↦ ((A t).compose (B t)).R) p :=
  ⟨hZ.act hR kZ, hR.mul (hZ.act hR kR)⟩

private theorem JointAnalyticAt.liftPoleDerivative {F : P → Series} {p : P} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ liftCoeff poleDerivative (F t)) p := fun j z ↦ by
  simpa only [liftCoeff, coeff_mk, poleDerivative] using ((analyticAt_partial_deriv (hF j z)).div_const (c := kappa))

private theorem JointAnalyticAt.euler {F : P → Series} {p : P} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ FormalNeighborhoods.euler (F t)) p := fun j z ↦ by
  exact ((analyticAt_const (v := (j : ℂ))).mul (hF j z)).congr
    (Eventually.of_forall fun q ↦ by simp [coeff_euler])

private theorem JointAnalyticAt.nsmul {F : P → Series} {p : P} (hF : JointAnalyticAt F p) (a : ℕ) :
    JointAnalyticAt (fun t ↦ a • F t) p := fun j z ↦ by
  exact ((analyticAt_const (v := (a : ℂ))).mul (hF j z)).congr (Eventually.of_forall fun q ↦ by
    change (a : ℂ) * coeff j (F q.1) q.2 = coeff j (a • F q.1) q.2
    rw [map_nsmul, Pi.smul_apply, nsmul_eq_mul])

theorem JointAnalyticAt.poleFlow {H F : P → Series} {p : P}
    (hH : JointAnalyticAt H p) (hF : JointAnalyticAt F p) (a : ℕ) :
    JointAnalyticAt (fun t ↦ poleFlow a (H t) (F t)) p := by
  have hiter (i : ℕ) : JointAnalyticAt (fun t ↦ (ad poleDerivative a (H t))^[i] (F t)) p := by
    induction i with
    | zero => exact hF
    | succ i ih =>
      simpa only [Function.iterate_succ_apply', ad] using
        (hH.euler.mul ih.liftPoleDerivative).sub (hH.liftPoleDerivative.mul (ih.euler.sub (ih.nsmul a)))
  intro j z
  have hs := analyticAt_finset_sum_apply (Finset.range (j+1))
    (f := fun i (q : P × ℂ) ↦ (((i.factorial : ℚ)⁻¹ : ℚ) : ℂ) *
      coeff j ((ad poleDerivative a (H q.1))^[i] (F q.1)) q.2)
    (fun i _ ↦ (analyticAt_const (v := (((i.factorial : ℚ)⁻¹ : ℚ) : ℂ))).mul (hiter i j z))
  change AnalyticAt ℂ (fun q : P × ℂ ↦ coeff j (flow poleDerivative a (H q.1) (F q.1)) q.2) (p,z)
  simpa only [coeff_flow, Finset.sum_apply, Pi.smul_apply, Rat.smul_def] using hs

theorem JointAnalyticAt.tail {F : P → Series} {p : P} (hF : JointAnalyticAt F p) :
    JointAnalyticAt (fun t ↦ Series.tail (F t)) p := fun j z ↦ by
  simpa only [Series.tail, coeff_mk] using hF (j+1) z

theorem JointAnalyticAt.flowChart {H : P → Series} {p : P} (hH : JointAnalyticAt H p) :
    JointAnalyticAt (fun t ↦ (flowChart (H t)).Z) p ∧
      JointAnalyticAt (fun t ↦ (flowChart (H t)).R) p :=
  ⟨hH.poleFlow (.base p) 0, (hH.poleFlow (.X p) 0).tail⟩

theorem analyticAt_period_integral [FiniteDimensional ℂ P] {F : P × ℂ → ℂ} {p : P}
    (hF : ∀ z, AnalyticAt ℂ F (p,z)) :
    AnalyticAt ℂ (fun t ↦ ∫ x : ℝ in 0..1, F (t,x)) p := by
  let T (x : ℝ) : ℂ := Complex.ofReal (max 0 (min 1 x))
  let K := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hT : Continuous T := Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id))
  have hTK (x : ℝ) : T x ∈ K :=
    ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, rfl⟩
  have hg : Integrable (fun _ : ℝ ↦ (1 : ℂ)) μ := integrable_const _
  have h := TauCeti.analyticAt_integral_smul
    (isCompact_Icc.image Complex.continuous_ofReal) hT hTK (fun z _ ↦ hF z) hg
  apply h.congr (Eventually.of_forall fun t ↦ ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun x hx ↦ ?_))
  simp [T, min_eq_right hx.2, max_eq_right hx.1.le]

end FormalNeighborhoods
