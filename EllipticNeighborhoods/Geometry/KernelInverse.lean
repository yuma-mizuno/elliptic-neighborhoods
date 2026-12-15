module

public import EllipticNeighborhoods.Geometry.KernelCalculus

/-! Local inversion by transverse degree for the smooth kernel equation. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series TauCeti TopologicalSpace
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {A : Global d}
  {F G : Series} {U : Opens ℂ}

private theorem diffAt_sub {z : ℂ} (hF : ∀ j, DifferentiableAt ℝ (coeff j F) z)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) z) (j : ℕ) :
    DifferentiableAt ℝ (coeff j (F - G)) z := by
  rw [map_sub]
  exact (hF j).sub (hG j)

theorem kernelOp_sub_eval (B : Series) (z : ℂ)
    (hF : ∀ j, DifferentiableAt ℝ (coeff j F) z)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) z) :
    evaluate z (kernelOp d B (F - G)) =
      evaluate z (kernelOp d B F) - evaluate z (kernelOp d B G) := by
  apply eq_sub_of_add_eq
  rw [← kernelOp_add_eval (diffAt_sub hF hG) hG, sub_add_cancel]

theorem kernel_leading_analytic {B : Series} (m : ℕ)
    (hF : ∀ j, ContDiffOn ℝ ∞ (coeff j F) U)
    (hk : sameOn U (kernelOp d B F) 0)
    (h0 : ∀ j < m, Set.EqOn (coeff j F) 0 U) :
    AnalyticOnNhd ℂ (coeff m F) U := by
  apply DifferentiableOn.analyticOnNhd _ U.isOpen
  intro z hz
  have he (j : ℕ) (hj : j < m) : coeff j F =ᶠ[𝓝 z] 0 :=
    (U.isOpen.eventually_mem hz).mono fun w hw ↦ h0 j hj hw
  have hN (j : ℕ) (hj : j < m) : coeff j (nabla d F) z = 0 := by
    rw [coeff_nabla, normalNabla, wirtingerDeriv_apply, (he j hj).fderiv_eq, (he j hj).eq_of_nhds]
    simp
  have hp : coeff m (euler B * nabla d F) z = 0 := by
    rw [coeff_mul, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p h ↦ ?_
    have hm := Finset.mem_antidiagonal.mp h
    rw [Pi.mul_apply]
    by_cases h0 : p.1 = 0
    · simp [h0, coeff_euler]
    · rw [hN p.2 (by omega), mul_zero]
  have h := hk z hz m
  rw [kernelOp, map_add, Pi.add_apply, hp, add_zero, D, coeff_mk, map_zero] at h
  have hd := ((hF m).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
  exact ((normalD_eq_zero_iff d.hτ hd).mp h).differentiableWithinAt

namespace HarmonicChartData

variable (c : HarmonicChartData g Ω A) (i : g.Chart) (hU : U ≤ i.U)

private def inhomogeneousTerm (m : ℕ) (F : Series) : ℂ → ℂ :=
  fun z ↦ coeff m F z / conormal g i z ^ m

private def residual (F : Series) : ℕ → Series
  | 0 => F
  | m + 1 =>
    let G := residual F m
    G - pull (c.Z i) (c.T i) (monomial m (inhomogeneousTerm i m G))

private theorem monomial_analytic (m : ℕ) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ j z, z ∈ U → AnalyticAt ℂ (coeff j (monomial m f : Series)) z := by
  intro j z hz
  rw [coeff_monomial]
  by_cases e : m = j
  · simpa [e] using hf z hz
  · rw [ite_eq_right (Ne.symm e)]
    exact analyticAt_const

private theorem pull_monomial_below (m j : ℕ) (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ i.U)
    (hj : j ≤ m) :
    coeff j (pull (c.Z i) (c.T i) (monomial m f)) z =
      if j = m then f z * conormal g i z ^ m else 0 := by
  rw [coeff_pull_of_vanish (c.normal_zero i z hz) j]
  · rw [c.base i z hz, coeff_monomial, c.normal_one i z hz]
    by_cases e : j = m
    · subst j
      simp
    · simp [e]
  · intro k hk
    have e : m ≠ k := by omega
    rw [coeff_monomial, ite_eq_right (Ne.symm e)]

include hU in
private theorem residual_data (F : Series)
    (hF : ∀ j, ContDiffOn ℝ ∞ (coeff j F) U)
    (hK : sameOn U (kernelOp d (readGlobal A) F) 0)
    (m : ℕ) :
    (∀ j, ContDiffOn ℝ ∞ (coeff j (c.residual i F m)) U) ∧
      sameOn U (kernelOp d (readGlobal A) (c.residual i F m)) 0 ∧
      (∀ j < m, Set.EqOn (coeff j (c.residual i F m)) 0 U) := by
  induction m with
  | zero => exact ⟨hF, hK, fun j h ↦ False.elim (Nat.not_lt_zero j h)⟩
  | succ m ih =>
    let G := c.residual i F m
    let a := inhomogeneousTerm i m G
    let H := pull (c.Z i) (c.T i) (monomial m a)
    have ha : AnalyticOnNhd ℂ a U := fun z hz ↦
      (kernel_leading_analytic m ih.1 ih.2.1 ih.2.2 z hz).div
        ((conormal_analytic g i z (hU hz)).pow m)
        (pow_ne_zero _ (conormal_eq g i (hU hz) ▸ conormal_ne_zero g i (hU hz)))
    have hH : ∀ j, ContDiffOn ℝ ∞ (coeff j H) U := by
      intro j z hz
      apply ContDiffAt.contDiffWithinAt
      apply contDiffAt_coeff_pull
      · intro k; exact (c.smoothZ i k).contDiffAt (i.U.isOpen.mem_nhds (hU hz))
      · intro k; exact (c.smoothT i k).contDiffAt (i.U.isOpen.mem_nhds (hU hz))
      · intro k; rw [c.base i z (hU hz)]; exact monomial_analytic m ha k z hz
    have hKH := c.pull_kernel i hU (monomial_analytic m ha)
    change (∀ j, ContDiffOn ℝ ∞ (coeff j (G-H)) U) ∧
      sameOn U (kernelOp d (readGlobal A) (G-H)) 0 ∧
      (∀ j < m+1, Set.EqOn (coeff j (G-H)) 0 U)
    refine ⟨fun j ↦ ?_, ?_, ?_⟩
    · rw [map_sub]
      exact (ih.1 j).sub (hH j)
    · intro z hz j
      have hh := kernelOp_sub_eval (d := d) (readGlobal A) z
        (fun k ↦ ((ih.1 k).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))
        (fun k ↦ ((hH k).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))
      rw [evaluate_eq_iff.mpr (ih.2.1 z hz), evaluate_eq_iff.mpr (hKH z hz), sub_self, ← map_zero (evaluate z)] at hh
      exact evaluate_eq_iff.mp hh j
    · intro j hj z hz
      rw [map_sub, Pi.sub_apply, c.pull_monomial_below i m j a (hU hz) (by omega)]
      by_cases h : j = m
      · subst j
        rw [ite_eq_left rfl]
        have hn : conormal g i z ^ m ≠ 0 :=
          pow_ne_zero _ (conormal_eq g i (hU hz) ▸ conormal_ne_zero g i (hU hz))
        change coeff m G z - coeff m G z / conormal g i z ^ m * conormal g i z ^ m = 0
        rw [div_mul_cancel₀ _ hn, sub_self]
      · rw [ite_eq_right h, sub_zero, ih.2.2 j (by omega) hz]

include hU in
/-- Solve the local kernel equation by recursively dividing its leading residual
coefficient by the corresponding power of the conormal multiplier. -/

theorem exists_preimage (F : Series)
    (hF : ∀ j, ContDiffOn ℝ ∞ (coeff j F) U)
    (hK : sameOn U (kernelOp d (readGlobal A) F) 0) :
    ∃ G : Series, (∀ j, AnalyticOnNhd ℂ (coeff j G) U) ∧
      sameOn U (pull (c.Z i) (c.T i) G) F := by
  let a := fun j ↦ inhomogeneousTerm i j (c.residual i F j)
  have ha (j : ℕ) : AnalyticOnNhd ℂ (a j) U := by
    intro z hz
    have h := c.residual_data i hU F hF hK j
    exact (kernel_leading_analytic j h.1 h.2.1 h.2.2 z hz).div
      ((conormal_analytic g i z (hU hz)).pow j)
      (pow_ne_zero _ (conormal_eq g i (hU hz) ▸ conormal_ne_zero g i (hU hz)))
  let partialSum := fun m ↦ ∑ j ∈ Finset.range m, (monomial j (a j) : Series)
  have hpa (m j : ℕ) (z : ℂ) (hz : z ∈ U) :
      AnalyticAt ℂ (coeff j (partialSum m)) z := by
    rw [map_sum]
    exact Finset.analyticAt_sum _ fun k _ ↦ monomial_analytic k (ha k) j z hz
  have he (m : ℕ) (z : ℂ) (hz : z ∈ U) (j : ℕ) :
      coeff j (c.residual i F m) z =
        coeff j F z - coeff j (pull (c.Z i) (c.T i) (partialSum m)) z := by
    induction m with
    | zero => simp [residual, partialSum, pull_zero]
    | succ m ih =>
      change coeff j (c.residual i F m -
        pull (c.Z i) (c.T i) (monomial m (a m))) z = _
      rw [map_sub, Pi.sub_apply, ih]
      have hsum : partialSum (m+1) = partialSum m + monomial m (a m) :=
        Finset.sum_range_succ _ _
      rw [hsum, pull_add_at, map_add, Pi.add_apply]
      · ring
      · intro k; rw [c.base i z (hU hz)]; exact hpa m k z hz
      · intro k; rw [c.base i z (hU hz)]; exact monomial_analytic m (ha m) k z hz
  let G : Series := PowerSeries.mk a
  refine ⟨G, fun j ↦ ?_, ?_⟩
  · simpa only [G, coeff_mk] using ha j
  · intro z hz j
    have h0 := (c.residual_data i hU F hF hK (j+1)).2.2 j (Nat.lt_succ_self j) hz
    rw [he (j+1) z hz j] at h0
    change _ = (0 : ℂ) at h0
    rw [sub_eq_zero.mp h0]
    apply coeff_pull_congr
    intro k hk
    rw [show coeff k G = a k by rw [coeff_mk], show coeff k (partialSum (j+1)) = a k by
      rw [map_sum]
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
      · simp
      · intro l _ hl
        simp [coeff_monomial, Ne.symm hl]]

end HarmonicChartData

end EllipticNeighborhoods
