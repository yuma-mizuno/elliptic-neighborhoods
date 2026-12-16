module

public import FormalNeighborhoods.Harmonic.Hamilton.Transport
import Mathlib.Analysis.Complex.Liouville

/-! Compact bounds for the coefficientwise Hamiltonian equation. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter MeasureTheory Set
open scoped Interval Topology

/-- An integrable majorant on an unoriented time interval, uniform on a closed disc. -/
def MassBound (a b R C : ℝ) (f : ℝ → ℂ → ℂ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧
    (∀ t ∈ Set.uIcc a b, ∀ z : ℂ, ‖z‖ ≤ R → ‖f t z‖ ≤ g t) ∧
    (∫ t in min a b..max a b, g t) ≤ C

variable {a b R C D : ℝ} {f g : ℝ → ℂ → ℂ}

theorem disc_deriv {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ z, ‖z‖ ≤ R + 1 → ‖F z‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖deriv F z‖ ≤ C := by
  rw [← div_one C]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    hF.diffContOnCl (fun w hw ↦ h w ?_)
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  exact (norm_le_norm_sub_add w z).trans (by linarith)

namespace MassBound

theorem mono (hf : MassBound a b R C f) (h : C ≤ D) : MassBound a b R D f := by
  obtain ⟨u,hu,e,i⟩ := hf
  exact ⟨u,hu,e,i.trans h⟩

theorem radius (hf : MassBound a b R C f) {r : ℝ} (h : r ≤ R) : MassBound a b r C f := by
  obtain ⟨u,hu,e,i⟩ := hf
  exact ⟨u,hu,fun t ht z hz ↦ e t ht z (hz.trans h),i⟩

theorem add (hf : MassBound a b R C f) (hg : MassBound a b R D g) :
    MassBound a b R (C + D) (fun t z ↦ f t z + g t z) := by
  obtain ⟨u,hu,e,i⟩ := hf
  obtain ⟨v,hv,d,j⟩ := hg
  refine ⟨fun t ↦ u t + v t,hu.add hv,fun t ht z hz ↦
    (norm_add_le _ _).trans (add_le_add (e t ht z hz) (d t ht z hz)),?_⟩
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  exact add_le_add i j

theorem sub (hf : MassBound a b R C f) (hg : MassBound a b R D g) :
    MassBound a b R (C + D) (fun t z ↦ f t z - g t z) := by
  obtain ⟨u,hu,e,i⟩ := hf
  obtain ⟨v,hv,d,j⟩ := hg
  refine ⟨fun t ↦ u t + v t,hu.add hv,fun t ht z hz ↦
    (norm_sub_le _ _).trans (add_le_add (e t ht z hz) (d t ht z hz)),?_⟩
  rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
  exact add_le_add i j

theorem scale (hf : MassBound a b R C f) (hD : 0 ≤ D)
    (h : ∀ t ∈ uIcc a b, ∀ z : ℂ, ‖z‖ ≤ R → ‖g t z‖ ≤ D * ‖f t z‖) :
    MassBound a b R (D * C) g := by
  obtain ⟨u,hu,e,i⟩ := hf
  refine ⟨fun t ↦ D * u t,hu.const_mul _,fun t ht z hz ↦
    (h t ht z hz).trans (mul_le_mul_of_nonneg_left (e t ht z hz) hD),?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left i hD

theorem deriv (hf : MassBound a b (R + 1) C f) (hd : ∀ t, Differentiable ℂ (f t)) :
    MassBound a b R C (fun t ↦ _root_.deriv (f t)) := by
  obtain ⟨u,hu,e,i⟩ := hf
  exact ⟨u,hu,fun t ht ↦ disc_deriv (hd t) (e t ht),i⟩

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ → ℂ)
    (h : ∀ j ∈ s, MassBound a b R C (F j)) :
    MassBound a b R (s.card * C) (fun t z ↦ ∑ j ∈ s, F j t z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0,continuous_const,by simp,by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Finset.sum_insert hj, add_comm (s.card * C)]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

theorem integral (hf : MassBound a b R C f) {s t : ℝ} (hs : s ∈ uIcc a b)
    (ht : t ∈ uIcc a b) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖∫ r in s..t, f r z‖ ≤ C := by
  obtain ⟨u,hu,e,i⟩ := hf
  have eq : ‖∫ r in s..t, f r z‖ = ‖∫ r in min s t..max s t, f r z‖ := by
    rcases le_total s t with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,intervalIntegral.integral_symm, norm_neg]
  rw [eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le (min_le_max)
    (Eventually.of_forall fun r hr ↦ e r (uIcc_subset_uIcc hs ht (Ioc_subset_Icc_self hr)) z hz)
    (hu.intervalIntegrable _ _)).trans (le_trans ?_ i)
  apply intervalIntegral.integral_mono_interval (le_min hs.1 ht.1) min_le_max (max_le hs.2 ht.2)
    _ (hu.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (norm_nonneg _).trans (e r (Ioc_subset_Icc_self hr) z hz)

end MassBound

end FormalNeighborhoods
