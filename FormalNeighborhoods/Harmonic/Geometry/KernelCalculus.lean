module

public import FormalNeighborhoods.Harmonic.Analysis.Torus
public import FormalNeighborhoods.Formal.LogForm

/-! The kernel derivation in the holomorphic normal frame. -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Series TauCeti
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {x : ℂ} {A F G : Series}

theorem Series.Near.kernelOp (h : Near x F G) (d : Data) (A : Series) :
    evaluateSeries x (kernelOp d A F) = evaluateSeries x (kernelOp d A G) := by
  have hD : evaluateSeries x (D d F) = evaluateSeries x (D d G) := by
    apply evaluate_eq_iff.mpr
    intro k
    simp only [D, coeff_mk, normalD, conjWirtingerDeriv_apply, (h k).fderiv_eq]
  have hN : evaluateSeries x (nabla d F) = evaluateSeries x (nabla d G) := by
    apply evaluate_eq_iff.mpr
    intro k
    simp only [coeff_nabla, normalNabla, wirtingerDeriv_apply, (h k).fderiv_eq, (h k).eq_of_nhds]
  rw [_root_.FormalNeighborhoods.kernelOp, _root_.FormalNeighborhoods.kernelOp, map_add, map_add, map_mul, map_mul, hD, hN]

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
    evaluateSeries x (D d (F + G)) = evaluateSeries x (D d F) + evaluateSeries x (D d G) := by
  rw [← map_add]
  apply evaluate_eq_iff.mpr
  intro j
  simp only [map_add, Pi.add_apply, coeff_D_eval]
  exact normalD_add (hF j) (hG j)

private theorem nabla_add_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    evaluateSeries x (nabla d (F + G)) = evaluateSeries x (nabla d F) + evaluateSeries x (nabla d G) := by
  rw [← map_add]
  apply evaluate_eq_iff.mpr
  intro j
  simp only [map_add, Pi.add_apply, coeff_nabla]
  exact normalNabla_add j (hF j) (hG j)

private theorem D_mul_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    evaluateSeries x (D d (F * G)) = evaluateSeries x (D d F) * evaluateSeries x G +
      evaluateSeries x F * evaluateSeries x (D d G) := by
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
    evaluateSeries x (nabla d (F * G)) = evaluateSeries x (nabla d F) * evaluateSeries x G +
      evaluateSeries x F * evaluateSeries x (nabla d G) := by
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
    evaluateSeries x (kernelOp d A (F + G)) =
      evaluateSeries x (kernelOp d A F) + evaluateSeries x (kernelOp d A G) := by
  simp only [kernelOp, map_add, map_mul, D_add_eval hF hG, nabla_add_eval hF hG]
  ring

theorem kernelOp_mul_eval (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    evaluateSeries x (kernelOp d A (F * G)) =
      evaluateSeries x (kernelOp d A F) * evaluateSeries x G + evaluateSeries x F * evaluateSeries x (kernelOp d A G) := by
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

private theorem contDiffAt_coeff_mul {F G : Series} {z : ℂ}
    (hF : ∀ j, ContDiffAt ℝ ∞ (coeff j F) z) (hG : ∀ j, ContDiffAt ℝ ∞ (coeff j G) z)
    (j : ℕ) : ContDiffAt ℝ ∞ (coeff j (F * G)) z := by
  rw [coeff_mul]
  change ContDiffAt ℝ ∞ (fun w ↦ (∑ p ∈ Finset.antidiagonal j, coeff p.1 F * coeff p.2 G) w) z
  simp_rw [Finset.sum_apply, Pi.mul_apply]
  exact ContDiffAt.sum fun p _ ↦ (hF p.1).mul (hG p.2)

private theorem contDiffAt_coeff_pow {F : Series} {z : ℂ}
    (hF : ∀ j, ContDiffAt ℝ ∞ (coeff j F) z) (n j : ℕ) :
    ContDiffAt ℝ ∞ (coeff j (F ^ n)) z := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> exact contDiffAt_const
  | succ n ih =>
    rw [pow_succ]
    exact contDiffAt_coeff_mul ih hF j

private theorem analytic_iterated {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem contDiffAt_coeff_pull {Z T F : Series} {z : ℂ}
    (hZ : ∀ k, ContDiffAt ℝ ∞ (coeff k Z) z) (hT : ∀ k, ContDiffAt ℝ ∞ (coeff k T) z)
    (hF : ∀ k, AnalyticAt ℂ (coeff k F) (coeff 0 Z z)) (m : ℕ) :
    ContDiffAt ℝ ∞ (coeff m (pull Z T F)) z := by
  have hP (k : ℕ) : ContDiffAt ℝ ∞ (coeff k (Z - C (coeff 0 Z))) z := by
    rw [map_sub, coeff_C]
    split_ifs
    · exact (hZ k).sub (hZ 0)
    · exact (hZ k).sub contDiffAt_const
  rw [pull, coeff_mk]
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ?_
  have hterm : ContDiffAt ℝ ∞ (iteratedDeriv k (coeff j F)) (coeff 0 Z z) :=
    (analytic_iterated (hF j) k).contDiffAt.restrict_scalars ℝ
  exact (((hterm.comp z (hZ 0)).div_const (k.factorial : ℂ)).mul
    (contDiffAt_coeff_mul (contDiffAt_coeff_pow hP k) (contDiffAt_coeff_pow hT j) m))

/-- A Taylor pullback in smooth kernel coordinates again satisfies the kernel equation. -/
theorem pull_kernel_at {Z T F : Series}
    (hZ : ∀ j, ContDiffAt ℝ ∞ (coeff j Z) x) (hT : ∀ j, ContDiffAt ℝ ∞ (coeff j T) x)
    (hZ₀ : AnalyticAt ℂ (coeff 0 Z) x) (hT₀ : coeff 0 T =ᶠ[𝓝 x] 0)
    (hkZ : sameAt x (kernelOp d A Z) 0) (hkT : sameAt x (kernelOp d A T) 0)
    (hF : F ∈ coeffsAnalytic (coeff 0 Z x)) :
    sameAt x (kernelOp d A (pull Z T F)) 0 := by
  let e := pullHom Z T x hT₀.eq_of_nhds
  let δ : coeffsAnalytic (coeff 0 Z x) → ℂ⟦X⟧ :=
    fun f ↦ evaluateSeries x (kernelOp d A (pull Z T f.val))
  have hs (f : coeffsAnalytic (coeff 0 Z x)) (j : ℕ) :
      DifferentiableAt ℝ (coeff j (pull Z T f.val)) x :=
    (contDiffAt_coeff_pull hZ hT f.property j).differentiableAt (by simp)
  have he : ∀ f, δ f = 0 := by
    refine derivation_zero e δ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro f g
      change evaluateSeries x (kernelOp d A (pull Z T (f.val + g.val))) = δ f + δ g
      rw [(show Near x _ _ from eventually_coeff_pull_add hZ₀ f g).kernelOp d A]
      exact kernelOp_add_eval (hs f) (hs g)
    · intro f g
      change evaluateSeries x (kernelOp d A (pull Z T (f.val * g.val))) = δ f * e g + e f * δ g
      rw [(show Near x _ _ from eventually_coeff_pull_mul hZ₀ hT₀ f g).kernelOp d A]
      exact kernelOp_mul_eval (hs f) (hs g)
    · intro a
      change evaluateSeries x (kernelOp d A (pull Z T (C (fun _ ↦ a)))) = 0
      rw [pull_scalar, kernelOp_scalar, map_zero]
    · change evaluateSeries x (kernelOp d A (pull Z T base)) = 0
      rw [pull_base_eq, ← map_zero (evaluateSeries x)]
      exact evaluate_eq_iff.mpr hkZ
    · have h : Near x (pull Z T X) T := fun j ↦ hT₀.mono fun _ hy ↦ pull_X_at hy j
      change evaluateSeries x (kernelOp d A (pull Z T X)) = 0
      rw [h.kernelOp d A, ← map_zero (evaluateSeries x)]
      exact evaluate_eq_iff.mpr hkT
    · rw [map_sub]
      change coeff 0 (evaluateSeries x (pull Z T base) -
        evaluateSeries x (pull Z T (C (fun _ ↦ coeff 0 Z x)))) = 0
      rw [pull_scalar, pull_base_eq, map_sub, coeff_evaluateSeries, coeff_evaluateSeries]
      simp
    · change coeff 0 (evaluateSeries x (pull Z T X)) = 0
      rw [coeff_evaluateSeries, pull_X_at hT₀.eq_of_nhds 0, hT₀.eq_of_nhds]
      rfl
  apply evaluate_eq_iff.mp
  rw [map_zero]
  exact he ⟨F, hF⟩

end FormalNeighborhoods
