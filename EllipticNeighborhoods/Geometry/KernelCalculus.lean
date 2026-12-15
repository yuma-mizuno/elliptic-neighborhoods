module

public import EllipticNeighborhoods.Geometry.Descent
public import EllipticNeighborhoods.Formal.LogForm

/-! The kernel derivation in the holomorphic normal frame. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series TauCeti
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {x : ℂ} {A F G : Series}

theorem Series.Near.kernelOp (h : Near x F G) (d : Data) (A : Series) :
    Series.evaluate x (kernelOp d A F) = Series.evaluate x (kernelOp d A G) := by
  have hD : Series.evaluate x (D d F) = Series.evaluate x (D d G) := by
    apply evaluate_eq_iff.mpr
    intro k
    simp only [D, coeff_mk, normalD, conjWirtingerDeriv_apply, (h k).fderiv_eq]
  have hN : Series.evaluate x (nabla d F) = Series.evaluate x (nabla d G) := by
    apply evaluate_eq_iff.mpr
    intro k
    simp only [coeff_nabla, normalNabla, wirtingerDeriv_apply, (h k).fderiv_eq, (h k).eq_of_nhds]
  rw [_root_.EllipticNeighborhoods.kernelOp, _root_.EllipticNeighborhoods.kernelOp, map_add, map_add, map_mul, map_mul, hD, hN]

private theorem normalD_add {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalD d.τ (f + g) x = normalD d.τ f x + normalD d.τ g x := by
  unfold normalD
  rw [conjWirtingerDeriv_add hf hg]
  change -(d.τ - conj d.τ) * (conjWirtingerDeriv f x 1 + conjWirtingerDeriv g x 1) = _
  ring

private theorem normalNabla_add (m : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalNabla d m (f + g) x = normalNabla d m f x + normalNabla d m g x := by
  simp only [normalNabla, wirtingerDeriv_add hf hg,
    Pi.add_apply, mul_add]
  change wirtingerDeriv f x 1 + wirtingerDeriv g x 1 + _ = _
  ring

private theorem normalNabla_mul (j k : ℕ) {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normalNabla d (j+k) (f * g) x =
      normalNabla d j f x * g x + f x * normalNabla d k g x := by
  have h : wirtingerDeriv (f * g) x 1 =
      f x * wirtingerDeriv g x 1 + wirtingerDeriv f x 1 * g x := by
    change wirtingerDeriv (fun y ↦ f y * g y) x 1 = _
    simpa only [smul_eq_mul] using wirtingerDeriv_smul_apply hf hg (1 : ℂ)
  simp only [normalNabla, h, Pi.mul_apply, thetaConnectionForm_def]
  push_cast
  ring

private theorem coeff_D_eval (m : ℕ) :
    coeff m (D d F) x = normalD d.τ (coeff m F) x := by rw [D, coeff_mk]

private theorem linear_sum {ι : Type*} (L : (ℂ → ℂ) → ℂ) (s : Finset ι) (f : ι → ℂ → ℂ)
    (h₀ : L 0 = 0)
    (hadd : ∀ {f g : ℂ → ℂ}, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      L (f + g) = L f + L g)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h₀
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    · exact fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    · exact h a (Finset.mem_insert_self _ _)
    · exact DifferentiableAt.sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

private theorem D_add_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (D d (F + G)) = Series.evaluate x (D d F) + Series.evaluate x (D d G) := by
  rw [← map_add]
  apply evaluate_eq_iff.mpr
  intro j
  simp only [map_add, Pi.add_apply, coeff_D_eval]
  exact normalD_add (hF j) (hG j)

private theorem nabla_add_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (nabla d (F + G)) = Series.evaluate x (nabla d F) + Series.evaluate x (nabla d G) := by
  rw [← map_add]
  apply evaluate_eq_iff.mpr
  intro j
  simp only [map_add, Pi.add_apply, coeff_nabla]
  exact normalNabla_add j (hF j) (hG j)

private theorem D_mul_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (D d (F * G)) = Series.evaluate x (D d F) * Series.evaluate x G +
      Series.evaluate x F * Series.evaluate x (D d G) := by
  rw [← map_mul, ← map_mul, ← map_add]
  apply evaluate_eq_iff.mpr
  intro m
  rw [coeff_D_eval, coeff_mul, linear_sum
    (fun f ↦ normalD d.τ f x) _ _ (by simp [normalD])
    (fun hf hg ↦ normalD_add hf hg) (fun p _ ↦ (hF p.1).mul (hG p.2))]
  simp only [map_add, coeff_mul, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.mul_apply, coeff_D_eval]
  exact (normalD_mul d.τ (hF p.1) (hG p.2)).trans (by ring)

private theorem nabla_mul_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (nabla d (F * G)) = Series.evaluate x (nabla d F) * Series.evaluate x G +
      Series.evaluate x F * Series.evaluate x (nabla d G) := by
  rw [← map_mul, ← map_mul, ← map_add]
  apply evaluate_eq_iff.mpr
  intro m
  rw [coeff_nabla, coeff_mul, linear_sum
    (fun f ↦ normalNabla d m f x) _ _ (by simp [normalNabla])
    (fun hf hg ↦ normalNabla_add m hf hg) (fun p _ ↦ (hF p.1).mul (hG p.2))]
  simp only [map_add, coeff_mul, Pi.add_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Pi.mul_apply, coeff_nabla]
  rw [← Finset.mem_antidiagonal.mp hp]
  exact normalNabla_mul p.1 p.2 (hF p.1) (hG p.2)

theorem kernelOp_add_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (kernelOp d A (F + G)) =
      Series.evaluate x (kernelOp d A F) + Series.evaluate x (kernelOp d A G) := by
  simp only [kernelOp, map_add, map_mul, D_add_eval hF hG, nabla_add_eval hF hG]
  ring

theorem kernelOp_mul_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    Series.evaluate x (kernelOp d A (F * G)) =
      Series.evaluate x (kernelOp d A F) * Series.evaluate x G + Series.evaluate x F * Series.evaluate x (kernelOp d A G) := by
  simp only [kernelOp, map_add, map_mul, D_mul_eval hF hG, nabla_mul_eval hF hG]
  ring

theorem kernelOp_scalar (d : Data) (A : Series) (a : ℂ) :
    kernelOp d A (C (fun _ : ℂ ↦ a)) = 0 := by
  have hD : D d (C (fun _ : ℂ ↦ a)) = 0 := by
    ext j z
    rw [coeff_D_eval, coeff_C]
    split_ifs <;> simp [normalD]
  have hN : nabla d (C (fun _ : ℂ ↦ a)) = 0 := by
    ext j z
    rw [coeff_nabla, coeff_C]
    split_ifs with hj
    · subst j
      simp [normalNabla, thetaConnectionForm_def]
    · simp [normalNabla]
  simp [kernelOp, hD, hN]

/-- A Taylor pullback in smooth kernel coordinates again satisfies the kernel equation. -/
theorem pull_kernel_at {Z T F : Series}
    (hZ : ∀ j, ContDiffAt ℝ ∞ (coeff j Z) x) (hT : ∀ j, ContDiffAt ℝ ∞ (coeff j T) x)
    (hZ₀ : AnalyticAt ℂ (coeff 0 Z) x) (hT₀ : coeff 0 T =ᶠ[𝓝 x] 0)
    (hkZ : sameAt x (kernelOp d A Z) 0) (hkT : sameAt x (kernelOp d A T) 0)
    (hF : F ∈ coeffsAnalytic (coeff 0 Z x)) :
    sameAt x (kernelOp d A (pull Z T F)) 0 := by
  let e := pullHom Z T x hT₀.eq_of_nhds
  let δ : coeffsAnalytic (coeff 0 Z x) → ℂ⟦X⟧ :=
    fun f ↦ evaluate x (kernelOp d A (pull Z T f.val))
  have hs (f : coeffsAnalytic (coeff 0 Z x)) (j : ℕ) :
      DifferentiableAt ℝ (coeff j (pull Z T f.val)) x :=
    (HarmonicChartData.contDiffAt_coeff_pull hZ hT f.property j).differentiableAt (by simp)
  have he : ∀ f, δ f = 0 := by
    refine derivation_zero e δ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro f g
      change evaluate x (kernelOp d A (pull Z T (f.val + g.val))) = δ f + δ g
      rw [(show Near x _ _ from eventually_coeff_pull_add hZ₀ f g).kernelOp d A]
      exact kernelOp_add_eval (hs f) (hs g)
    · intro f g
      change evaluate x (kernelOp d A (pull Z T (f.val * g.val))) = δ f * e g + e f * δ g
      rw [(show Near x _ _ from eventually_coeff_pull_mul hZ₀ hT₀ f g).kernelOp d A]
      exact kernelOp_mul_eval (hs f) (hs g)
    · intro a
      change evaluate x (kernelOp d A (pull Z T (C (fun _ ↦ a)))) = 0
      rw [pull_scalar, kernelOp_scalar, map_zero]
    · change evaluate x (kernelOp d A (pull Z T base)) = 0
      rw [pull_base_eq, ← map_zero (evaluate x)]
      exact evaluate_eq_iff.mpr hkZ
    · have h : Near x (pull Z T X) T := fun j ↦ hT₀.mono fun _ hy ↦ pull_X_at hy j
      change evaluate x (kernelOp d A (pull Z T X)) = 0
      rw [h.kernelOp d A, ← map_zero (evaluate x)]
      exact evaluate_eq_iff.mpr hkT
    · rw [map_sub]
      change coeff 0 (evaluate x (pull Z T base) -
        evaluate x (pull Z T (C (fun _ ↦ coeff 0 Z x)))) = 0
      rw [pull_scalar, pull_base_eq, map_sub, coeff_evaluate, coeff_evaluate]
      simp
    · change coeff 0 (evaluate x (pull Z T X)) = 0
      rw [coeff_evaluate, pull_X_at hT₀.eq_of_nhds 0, hT₀.eq_of_nhds]
      rfl
  apply evaluate_eq_iff.mp
  rw [map_zero]
  exact he ⟨F, hF⟩

namespace HarmonicChartData

variable {g : BoundaryGerm d} {Ω : Volume g.S} {B : Global d}
  (c : HarmonicChartData g Ω B)

/-- The pullback construction acts on every power series with coefficients analytic on a patch. -/
theorem pull_kernel (i : g.Chart) {F : Series} {U : TopologicalSpace.Opens ℂ}
    (hU : U ≤ i.U) (hF : ∀ j z, z ∈ U → AnalyticAt ℂ (coeff j F) z) :
    sameOn U (kernelOp d (readGlobal B) (pull (c.Z i) (c.T i) F)) 0 := by
  intro z hz
  have hi := hU hz
  have hv := i.U.isOpen.eventually_mem hi
  apply pull_kernel_at
  · intro j
    exact (c.smoothZ i j).contDiffAt (i.U.isOpen.mem_nhds hi)
  · intro j
    exact (c.smoothT i j).contDiffAt (i.U.isOpen.mem_nhds hi)
  · apply analyticAt_id.congr
    exact hv.mono fun w hw ↦ (c.base i w hw).symm
  · exact hv.mono fun w hw ↦ c.normal_zero i w hw
  · exact c.kernelZ i z hi
  · exact c.kernelT i z hi
  · intro j
    rw [c.base i z hi]
    exact hF j z hz

theorem chartImage_kernel (i : g.Chart) {W : TopologicalSpace.Opens d.E} (F : Formal g.S W) :
    sameOn (i.overOpen W).U (kernelOp d (readGlobal B) (c.chartImage i F)) 0 :=
  c.pull_kernel i (U := (i.overOpen W).U) inf_le_left fun j _ hz ↦ chartSource_analytic i F hz j

/-- All descended sections satisfy the smooth kernel equation on the full lifted open. -/
theorem candidate_kernel {W : TopologicalSpace.Opens d.E} (F : Formal g.S W) :
    InKernel B (c.candidate.φ W F) := by
  refine ⟨c.image_mem_range_readSection F, ?_⟩
  intro z hz m
  obtain ⟨i, hi⟩ := patch_cover g.S z
  have hzi : z ∈ (i.overOpen W).U := ⟨hi, hz⟩
  have h := (show Near z (readLocal (c.candidate.φ W F)) (c.chartImage i F) from
    fun j ↦ eventuallyEq_coeff (c.candidate_read_chart i F) hzi j).kernelOp d (readGlobal B)
  exact (evaluate_eq_iff.mp h m).trans (c.chartImage_kernel i F z hzi m)

end HarmonicChartData

end EllipticNeighborhoods
