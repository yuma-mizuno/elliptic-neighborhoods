module

import TauCeti.Analysis.Analytic.Constructions
public import FormalNeighborhoods.Completion.Frame.Regular
public import FormalNeighborhoods.Analysis.BilinearMap

/-! Transporting a holomorphic product gives a solution of the product equation. -/

public section
noncomputable section
namespace FormalNeighborhoods.WallFamily
open Filter Operators
open scoped Topology
variable {n r a b : ℕ} (F : WallFamily n r) {p : Parameters r} {u : ℂ}
    (α : Parameters r → ThetaProduct n a b)

theorem transport_apply (hp : p ∈ F.domain) (hu : u.im < 0)
    (x : ThetaVector n a) (y : ThetaVector n b) :
    F.transport α p u x y =
      F.change (a+b) p u (α p ((F.change a p u).symm x) ((F.change b p u).symm y)) := by
  rw [transport, ite_eq_left (show (p,u) ∈ F.extendedDomain from ⟨hp,hu⟩)]
  rfl

theorem transport_analytic
    (hα : ∀ x y, AnalyticOnNhd ℂ (fun p ↦ α p x y) F.domain)
    (x : ThetaVector n a) (y : ThetaVector n b) :
    AnalyticOnNhd ℂ (fun q ↦ F.transport α q.1 q.2 x y) F.extendedDomain := by
  intro q hq
  have ha := (analyticAt_bundle (A := α) (fun v w ↦ hα v w q.1 hq.1)).comp_of_eq
    (f := @Prod.fst (Parameters r) ℂ) (x := q) analyticAt_fst rfl
  have h := AnalyticAt.clm_apply (F.change_analytic (a+b) q hq)
    (AnalyticAt.clm_apply (AnalyticAt.clm_apply ha (F.inverse_analytic x q hq)) (F.inverse_analytic y q hq))
  apply h.congr
  filter_upwards [F.isOpen_extendedDomain.eventually_mem hq] with t ht
  exact (F.transport_apply α ht.1 ht.2 x y).symm

theorem transport_limit
    (hα : ∀ x y, AnalyticOnNhd ℂ (fun p ↦ α p x y) F.domain)
    (x : ThetaVector n a) (y : ThetaVector n b) :
    F.HasLimit (fun p u ↦ F.transport α p u x y) (fun p ↦ α p x y) := by
  apply (hasLimit_iff (fun p hp ↦ (hα x y p hp).continuousAt)).mpr
  intro p hp
  have ha : Tendsto (fun q ↦ bundle (α q.2)) (lowerEnd p) (𝓝 (bundle (α p))) :=
    (analyticAt_bundle (A := α) (fun v w ↦ hα v w p hp)).continuousAt.tendsto.comp tendsto_snd
  have h := tendsto_apply (F.change_tendsto (a+b) hp)
    (tendsto_apply (tendsto_apply ha (F.inverse_tendsto hp x)) (F.inverse_tendsto hp y))
  apply h.congr'
  filter_upwards [eventually_extended hp] with t ht
  exact (F.transport_apply α ht.1 ht.2 x y).symm

theorem transport_deriv (hp : p ∈ F.domain) (hu : u.im < 0)
    (x : ThetaVector n a) (y : ThetaVector n b) :
    HasDerivAt (fun w ↦ F.transport α p w x y)
      (F.transport α p u (F.connection a p u x) y +
        F.transport α p u x (F.connection b p u y) -
        F.connection (a+b) p u (F.transport α p u x y)) u := by
  have hd := hasDerivAt_apply₂ (A := fun _ ↦ α p) analyticAt_const
    (hasDerivAt_const u _) (F.inverse_deriv hp hu x) (F.inverse_deriv hp hu y)
  rw [zero_add] at hd
  have he := (F.change_clm_deriv (a+b) hp hu).clm_apply hd
  simp only [F.transport_apply α hp hu]
  rw [sub_eq_add_neg, add_comm _ (-_), ← map_add (F.change (a+b) p u)]
  apply he.congr_of_eventuallyEq
  filter_upwards [eventually_below hu] with v hv
  exact F.transport_apply α hp hv x y

/-- Change-of-basis transport of a holomorphic product family satisfies the analytic, boundary and
differential conditions of a product completion. -/
theorem transport_spec (hα : ∀ x y, AnalyticOnNhd ℂ (fun p ↦ α p x y) F.domain) :
    F.IsProductCompletion α (F.transport α) := by
  refine ⟨?_, F.transport_analytic α hα, F.transport_limit α hα,
    fun _ hp _ hu ↦ F.transport_deriv α hp hu⟩
  rintro ⟨p,u⟩ h
  exact ite_eq_right h

end FormalNeighborhoods.WallFamily
