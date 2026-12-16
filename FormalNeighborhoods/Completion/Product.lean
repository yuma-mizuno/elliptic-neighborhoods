module

public import FormalNeighborhoods.Completion.Transport

/-! Conjugating any solution back to the original frame gives a constant
bilinear map. Its value at the lower end determines that constant. -/

public section
noncomputable section
namespace FormalNeighborhoods
open Filter Operators
open scoped Topology
variable {n r a b : ℕ}

namespace WallFamily
variable {F : WallFamily n r} {p : Parameters r} {u : ℂ}
    {α : Parameters r → ThetaProduct n a b}
    {β : Parameters r → ℂ → ThetaProduct n a b}

theorem IsProductCompletion.fixed_deriv (hb : F.IsProductCompletion α β)
    (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n a) (y : ThetaVector n b) :
    HasDerivAt (fun v ↦ (F.change (a+b) p v).symm
      (β p v (F.change a p v x) (F.change b p v y))) 0 u := by
  let X := F.change a p u x
  let Y := F.change b p u y
  let R := F.connection (a+b) p u
  have ha : AnalyticAt ℂ (fun v ↦ bundle (β p v)) u := by
    refine analyticAt_bundle fun s t ↦ ?_
    exact (hb.2.1 s t (p,u) ⟨hp,hu⟩).comp_of_eq
      (f := fun v : ℂ ↦ (p,v)) (analyticAt_const.prod analyticAt_id) rfl
  have hd := hasDerivAt_apply₂ ha (hb.2.2.2 p hp u hu X Y)
    (F.change_deriv hp hu x) (F.change_deriv hp hu y)
  have he : HasDerivAt (fun v ↦ β p v (F.change a p v x) (F.change b p v y))
      (-(R (β p u X Y))) u := by
    convert hd using 1
    simp only [map_neg, LinearMap.neg_apply, X, Y, R]
    abel
  have h := (F.inverse_clm_deriv (a+b) hp hu).clm_apply he
  change HasDerivAt _ ((F.change (a+b) p u).symm (R (β p u X Y)) +
    (F.change (a+b) p u).symm (-(R (β p u X Y)))) u at h
  rw [map_neg, add_neg_cancel] at h
  exact h

theorem IsProductCompletion.fixed_limit (hb : F.IsProductCompletion α β)
    (hp : p ∈ F.domain) (x : ThetaVector n a) (y : ThetaVector n b) :
    Tendsto (fun v ↦ (F.change (a+b) p v).symm
      (β p v (F.change a p v x) (F.change b p v y))) (comap Complex.im atBot)
      (𝓝 (α p x y)) := by
  have hpair : Tendsto (fun v ↦ (v,p)) (comap Complex.im atBot) (lowerEnd p) :=
    tendsto_prod_iff'.mpr ⟨tendsto_id,tendsto_const_nhds⟩
  have he := tendsto_bundle (A := β p) (a := α p) fun s t ↦
    (hb.2.2.1 s t {p} (Set.singleton_subset_iff.mpr hp) isCompact_singleton).tendsto_at
      (Set.mem_singleton p)
  have hC : Tendsto (fun v ↦ (F.change (a+b) p v).symm.toContinuousLinearEquiv.toContinuousLinearMap) (comap Complex.im atBot)
      (𝓝 (ContinuousLinearMap.id ℂ _)) :=
    tendsto_of_forall_apply fun z ↦ (F.inverse_tendsto hp z).comp hpair
  exact tendsto_apply hC (tendsto_apply
    (tendsto_apply he (tendsto_apply ((F.change_tendsto a hp).comp hpair) (tendsto_const_nhds (x := x))))
    (tendsto_apply ((F.change_tendsto b hp).comp hpair) (tendsto_const_nhds (x := y))))

theorem IsProductCompletion.fixed_eq (hb : F.IsProductCompletion α β)
    (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n a) (y : ThetaVector n b) :
    (F.change (a+b) p u).symm (β p u (F.change a p u x) (F.change b p u y)) = α p x y := by
  have := im_atBot_neBot
  have ho : IsOpen {v : ℂ | v.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have he : (fun v ↦ (F.change (a+b) p v).symm
      (β p v (F.change a p v x) (F.change b p v y))) =ᶠ[comap Complex.im atBot]
      fun _ ↦ (F.change (a+b) p u).symm (β p u (F.change a p u x) (F.change b p u y)) := by
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with v hv
    exact ho.is_const_of_deriv_eq_zero (convex_halfSpace_im_lt 0).isPreconnected
      (fun z hz ↦ (hb.fixed_deriv hp hz x y).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hb.fixed_deriv hp hz x y).deriv) hv hu
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) (hb.fixed_limit hp x y)

theorem IsProductCompletion.eq_transport (hb : F.IsProductCompletion α β) : β = F.transport α := by
  funext p u
  by_cases h : (p,u) ∈ F.extendedDomain
  · apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [F.transport_apply α h.1 h.2, ← hb.fixed_eq h.1 h.2]
    simp
  · rw [hb.1 (p,u) h, transport, ite_eq_right h]

end WallFamily

/-- A holomorphic family of initial products has a unique completion, given by transport with the
change of basis. -/
theorem existsUnique_productCompletion (F : WallFamily n r) (α : Parameters r → ThetaProduct n a b)
    (hα : ∀ x y, AnalyticOnNhd ℂ (fun p ↦ α p x y) F.domain) :
    ∀ β, F.IsProductCompletion α β ↔ β = F.transport α := by
  intro β
  refine ⟨fun hb ↦ hb.eq_transport, ?_⟩
  rintro rfl
  exact F.transport_spec α hα

end FormalNeighborhoods
