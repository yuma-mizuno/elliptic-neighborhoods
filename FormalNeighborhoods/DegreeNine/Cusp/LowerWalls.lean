module

public import FormalNeighborhoods.DegreeNine.Cusp.Obstruction.Bounds

/-!
# Common lower bounds for lower wall rows at the cusp

Finitely many lower wall rows with rational cusp germs admit a common
Laurent lower order and a uniform bound after multiplication by a fixed
power of the cusp coordinate.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function Filter
open scoped Topology

private theorem MeromorphicAt.eventually_cusp_control {f : ℂ → ℂ} (h : MeromorphicAt f 0) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧ (0 ≤ meromorphicOrderAt f 0 → K = 0) ∧ ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      AnalyticAt ℂ f q ∧ ‖f q‖ ≤ C*‖q‖^(-(K : ℤ)) := by
  have hAn := h.eventually_analyticAt
  by_cases hOrd : 0 ≤ meromorphicOrderAt f 0
  · obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h hOrd
    let C := ‖c‖+1
    refine ⟨0,C,by dsimp [C]; positivity,fun _ ↦ rfl,?_⟩
    have hC : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖f q‖ < C := hc.norm.eventually_lt tendsto_const_nhds (by dsimp [C]; linarith)
    filter_upwards [hAn,hC] with q hAnal hB
    exact ⟨hAnal, by simpa only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] using hB.le⟩
  obtain ⟨K,hK⟩ := h
  let g (q : ℂ) := q^K*f q
  have hg : AnalyticAt ℂ g 0 := by simpa only [g, sub_zero, smul_eq_mul] using hK
  let C := ‖g 0‖+1
  have hC : ∀ᶠ q in 𝓝 (0 : ℂ), ‖g q‖ < C := hg.continuousAt.norm.eventually_lt
    (continuousAt_const (y := C)) (by dsimp [C]; linarith)
  refine ⟨K,C,by dsimp [C]; positivity,fun h ↦ False.elim (hOrd h),?_⟩
  filter_upwards [hAn, hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with q ha hNorm (hq : q ≠ 0)
  refine ⟨ha,?_⟩
  have hq' := norm_pos_iff.mpr hq
  have hG : ‖q‖^K*‖f q‖ ≤ C := by simpa only [g,norm_mul,norm_pow] using hNorm.le
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq' K), mul_comm]
  exact hG

/-- Meromorphicity of the finitely many lower coordinates gives a common
punctured disk, a common pole bound, and holomorphy on that disk. -/
theorem lower_wall_cusp_control (m : ℕ) {w : ℂ → Walls}
    (hL : ∀ j < m, ∀ i : Fin (9*j), RationalCusp (fun q ↦ w q j i)) :
    ∃ (ρ : ℝ) (K : ℕ) (C : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ((∀ j (hj : j < m) (i : Fin (9*j)), 0 ≤ (hL j hj i).series.orderTop) → K = 0) ∧
      (∀ j ≤ m, ∀ p : ℤ, RationalCusp (fun q ↦ atIndex (below (w q) m j) p)) ∧
      (∀ j ≤ m, ∀ p : ℤ, DifferentiableOn ℂ (fun q ↦ atIndex (below (w q) m j) p) (cuspDisk ρ)) ∧
      ∀ q ∈ cuspDisk ρ, ∀ j ≤ m, ∀ p : ℤ,
        ‖atIndex (below (w q) m j) p‖ ≤ C*‖q‖^(-(K : ℤ)*j) := by
  classical
  let ι := Σ j : Fin m, Fin (9*j.val)
  let F (i : ι) (q : ℂ) := w q i.1.val i.2
  have hM (i : ι) : MeromorphicAt (F i) 0 := (hL _ i.1.isLt i.2).1
  choose Ks Cs hCs hKs hCtrl using fun i ↦ MeromorphicAt.eventually_cusp_control (hM i)
  let K := Finset.univ.sup Ks
  let C := ∑ i : ι, Cs i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hCs i
  have hAll := Filter.eventually_all.mpr hCtrl
  obtain ⟨s,hs,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hAll
  obtain ⟨r,hr,hBr⟩ := Metric.mem_nhds_iff.mp hs
  let ρ := min r (1/2)
  have hρ₀ : 0 < ρ := lt_min hr (by norm_num)
  have hρ : ρ < 1 := (min_le_right r (1/2)).trans_lt (by norm_num)
  have hNear (q : ℂ) (hq : q ∈ cuspDisk ρ) (i : ι) :
      AnalyticAt ℂ (F i) q ∧ ‖F i q‖ ≤ Cs i*‖q‖^(-(Ks i : ℤ)) :=
    hsub ⟨hBr (Metric.ball_subset_ball (min_le_left r (1/2)) hq.1), hq.2⟩ i
  have hBound (q : ℂ) (hq : q ∈ cuspDisk ρ) (i : ι) :
      ‖F i q‖ ≤ C*‖q‖^(-(K : ℤ)*i.1.val) := by
    have hK : Ks i ≤ K := Finset.le_sup (Finset.mem_univ i)
    have hj : 0 < i.1.val := by have := i.2.isLt; omega
    have hK' : Ks i ≤ K*i.1.val := hK.trans (Nat.le_mul_of_pos_right _ hj)
    have hq1 : ‖q‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q‖ < ρ).le.trans hρ.le
    have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq.2
    have hKz : -(K : ℤ)*i.1.val ≤ -(Ks i : ℤ) := by
      rw [neg_mul]
      exact neg_le_neg (by exact_mod_cast hK')
    exact (hNear q hq i).2.trans (mul_le_mul (Finset.single_le_sum (fun j _ ↦ hCs j) (Finset.mem_univ i))
      (zpow_right_anti₀ hq0 hq1 hKz) (by positivity) hC)
  have mode (j : ℕ) (p : ℤ) : (∃ i : ι, i.1.val = j ∧ (fun q ↦ atIndex (below (w q) m j) p) = F i) ∨
      (fun q ↦ atIndex (below (w q) m j) p) = (fun _ ↦ 0) := by
    by_cases hj : j < m
    · by_cases hj0 : 9*j = 0
      · exact Or.inr (funext fun q ↦ by simp only [atIndex, dite_eq_left hj0])
      · let _ : NeZero (9*j) := ⟨hj0⟩
        exact Or.inl ⟨⟨⟨j,hj⟩,(ZMod.finEquiv (9*j)).symm p⟩,rfl,
          funext fun q ↦ by simp only [atIndex, below, ite_eq_left hj, dite_eq_right hj0, F]⟩
    · right
      funext q
      rw [below, ite_eq_right hj]
      by_cases hj0 : 9*j = 0
      · simp only [atIndex, dite_eq_left hj0]
      · simp only [atIndex, dite_eq_right hj0, Pi.zero_apply]
  refine ⟨ρ,K,C,hρ₀,hρ,hC,?_,?_,?_,?_⟩
  · intro hOrd
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro i hi
    have h := hOrd i.1.val i.1.isLt i.2
    rw [RationalCusp.series_orderTop] at h
    exact (hKs i h).le
  · intro j _ p
    rcases mode j p with ⟨i,hiJ,hi⟩ | he
    · rw [hi]
      exact hL _ i.1.isLt i.2
    · rw [he]
      simpa only [Rat.cast_zero] using RationalCusp.const 0
  · intro j _ p
    rcases mode j p with ⟨i,hiJ,hi⟩ | he
    · rw [hi]
      exact fun q hq ↦ (hNear q hq i).1.differentiableAt.differentiableWithinAt
    · rw [he]
      exact differentiableOn_const _
  · intro q hq j _ p
    rcases mode j p with ⟨i,hiJ,hi⟩ | he
    · have hh := congrFun hi q
      rw [hh, ← hiJ]
      exact hBound q hq i
    · have hh := congrFun he q
      rw [hh,norm_zero]
      positivity

end DegreeNine
