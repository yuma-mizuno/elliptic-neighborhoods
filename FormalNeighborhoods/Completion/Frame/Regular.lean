module

import TauCeti.Analysis.Analytic.Constructions
public import FormalNeighborhoods.Completion.Boundary

/-! Regularity of both moving frames up to the lower end. -/

public section
noncomputable section
namespace FormalNeighborhoods
open Filter Operators
open scoped Topology

namespace WallFamily
variable {n r j : ℕ} (F : WallFamily n r) {p : Parameters r} {u : ℂ}

theorem scalar_boundary (x : ThetaVector n j) :
    F.Boundary (fun q ↦ ((F.change j q.1 q.2).symm x).1) (fun _ ↦ x.1) := by
  have hw (i : ThetaIndex n j) := ((Boundary.const (F := F) (i.1.val : ℂ)).mul
    (F.solved_boundary _ i.2)).mul (Boundary.const (x.2 i))
  have h := ((Boundary.sum Finset.univ hw).mul (Boundary.const kappa⁻¹)).mul
    (Boundary.inverse_period F)
  have he (q : Input r) (hq : q ∈ F.extendedDomain) :
      x.1 - ((∑ i : ThetaIndex n j, ((i.1.val : ℂ) * F.solved q.1 q.2 i.1.val i.2) * x.2 i) *
        kappa⁻¹) * (q.1.1 - q.2)⁻¹ = ((F.change j q.1 q.2).symm x).1 := by
    rw [F.inverse_scalar hq.1 hq.2, F.solved_eq hq.1]
    simp only [pair, Walls.weight, div_eq_mul_inv, mul_inv, mul_assoc]
    rfl
  constructor
  · intro q hq
    refine ((analyticAt_const (v := x.1)).sub (h.analytic q hq)).congr ?_
    exact (F.isOpen_extendedDomain.eventually_mem hq).mono he
  · intro p hp
    have e := (tendsto_const_nhds (x := x.1)).sub (h.limit p hp)
    simp only [mul_zero, sub_zero] at e
    exact e.congr' ((eventually_extended hp).mono fun _ hq ↦ he _ hq)

theorem row_boundary (x : ThetaVector n j) (i : ThetaIndex n j) :
    F.Boundary (fun q ↦ ((F.change j q.1 q.2).symm x).2 i) (fun _ ↦ x.2 i) := by
  let ξ := unitWall (d := F.refData) i
  have he (k : ThetaIndex n j) := (F.tangent_boundary ξ k.1.val k.2).mul (Boundary.const (x.2 k))
  apply (Boundary.sum Finset.univ he).congr
  · rintro ⟨p,u⟩ hq
    dsimp only
    rw [F.inverse_row hq.1 hq.2]
    simp only [F.tangent_eq ξ hq.1]
    rfl
  · exact fun _ _ ↦ pair_unitWall (d := F.refData) i x

theorem inverse_analytic (x : ThetaVector n j) :
    AnalyticOnNhd ℂ (fun q ↦ (F.change j q.1 q.2).symm x) F.extendedDomain := by
  intro q hq
  exact ((F.scalar_boundary x).analytic q hq).prod
    (AnalyticAt.pi fun i ↦ (F.row_boundary x i).analytic q hq)

theorem inverse_tendsto (hp : p ∈ F.domain) (x : ThetaVector n j) :
    Tendsto (fun q ↦ (F.change j q.2 q.1).symm x) (lowerEnd p) (𝓝 x) :=
  ((F.scalar_boundary x).limit p hp).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i ↦ (F.row_boundary x i).limit p hp)

theorem change_analytic (j : ℕ) :
    AnalyticOnNhd ℂ (fun q ↦ (F.change j q.1 q.2).toContinuousLinearEquiv.toContinuousLinearMap) F.extendedDomain :=
  fun q hq ↦ analyticAt_of_symm_apply (A := fun q : Input r ↦ F.change j q.1 q.2)
    (fun x ↦ F.inverse_analytic x q hq)

theorem change_tendsto (j : ℕ) (hp : p ∈ F.domain) :
    Tendsto (fun q ↦ (F.change j q.2 q.1).toContinuousLinearEquiv.toContinuousLinearMap) (lowerEnd p)
      (𝓝 (ContinuousLinearMap.id ℂ _)) :=
  tendsto_id_of_symm_apply (A := fun q : ℂ × Parameters r ↦ F.change j q.2 q.1)
    (fun x ↦ F.inverse_tendsto hp x)

theorem inverse_clm_deriv (j : ℕ) (hp : p ∈ F.domain) (hu : u.im < 0) :
    HasDerivAt (fun v ↦ (F.change j p v).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      (LinearMap.toContinuousLinearMap
        ((F.change j p u).symm.toLinearMap.comp (F.connection j p u))) u :=
  hasDerivAt_of_forall_apply (fun x ↦ F.inverse_deriv hp hu x)

theorem change_deriv (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j) :
    HasDerivAt (fun v ↦ F.change j p v x) (-(F.connection j p u (F.change j p u x))) u := by
  have ha := (F.change_analytic j (p,u) ⟨hp,hu⟩).comp_of_eq
    (f := fun v : ℂ ↦ (p,v)) (analyticAt_const.prod analyticAt_id) rfl
  have he : DifferentiableAt ℂ (fun v ↦ F.change j p v x) u :=
    (AnalyticAt.clm_apply ha (analyticAt_const (v := x))).differentiableAt
  have hh := (F.inverse_clm_deriv j hp hu).clm_apply he.hasDerivAt
  let y := deriv (fun v ↦ F.change j p v x) u
  change HasDerivAt (fun v ↦ (F.change j p v).symm (F.change j p v x))
    ((F.change j p u).symm (F.connection j p u (F.change j p u x)) + (F.change j p u).symm y) u at hh
  simp only [LinearEquiv.symm_apply_apply, ← map_add] at hh
  have hz := hh.unique (hasDerivAt_const _ _)
  have hy : y = -(F.connection j p u (F.change j p u x)) :=
    eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact (map_eq_zero_iff _ (F.change j p u).symm.injective).mp hz)
  rw [← hy]
  exact he.hasDerivAt

theorem change_clm_deriv (j : ℕ) (hp : p ∈ F.domain) (hu : u.im < 0) :
    HasDerivAt (fun v ↦ (F.change j p v).toContinuousLinearEquiv.toContinuousLinearMap)
      (LinearMap.toContinuousLinearMap
        (-((F.connection j p u).comp (F.change j p u).toLinearMap))) u :=
  hasDerivAt_of_forall_apply (fun x ↦ F.change_deriv hp hu x)

end WallFamily
end FormalNeighborhoods
