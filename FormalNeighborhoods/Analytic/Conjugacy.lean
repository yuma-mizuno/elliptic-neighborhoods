module

public import FormalNeighborhoods.Analytic.Equivariance
public import FormalNeighborhoods.Harmonic.Projection.Wall.Residue

/-! The determinant of a conjugacy is fixed by the normal marking. -/

public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries CategoryTheory TauCeti
open scoped Manifold ContDiff
variable {d : Data} {Y Y' : ℕ ⥤ ComplexAnalyticSpace.{0}}


variable {h k : Walls d} {μ ν : ℝ} {P : Cylinder d Y} {Q : Cylinder d Y'}

/-- A chart map representing the ordered action on all entire series is the standard wall chart. -/
theorem IsWallAction.eq_standard {G : ChartMap} (hp : IsWallAction h μ G) :
    G = standardChart h μ := by
  have he (m : ℕ) := (hp m).2 _ (chosenSlopes_spec d μ m)
  have he' (m : ℕ) := ((standardChart_isWallAction h μ) m).2 _ (chosenSlopes_spec d μ m)
  apply ChartMap.ext_coords
  · apply PowerSeries.ext
    intro m
    exact (jet_eq_jet_iff.mp (he m).1 m (by omega)).trans
      (jet_eq_jet_iff.mp (he' m).1 m (by omega)).symm
  · apply PowerSeries.ext
    intro m
    simpa only [coeff_succ_X_mul] using (jet_eq_jet_iff.mp (he m).2 (m+1) (by omega)).trans
      (jet_eq_jet_iff.mp (he' m).2 (m+1) (by omega)).symm

theorem IsWallAction.marking (hp : IsWallAction h μ P.G) : P.IsMarking 1 := by
  refine ⟨differentiable_const _,fun _ ↦ rfl,fun _ ↦ one_ne_zero,fun z ↦ ?_⟩
  rw [hp.eq_standard,(standardChart_leading h μ).2]
  rfl

/-- Formal conjugation transports the invariant log volume when the conjugating chart has the
prescribed density. -/
theorem ChartMap.conjugacy_volume {B : ChartMap}
    (hp : IsWallAction h μ P.G) (hq : IsWallAction k ν Q.G)
    (ez : Entire B.Z) (er : Entire B.R)
    (pz : PeriodicSeries (B.Z - Series.base)) (pr : PeriodicSeries B.R)
    (hz : coeff 0 B.Z = id) (e : P.G.compose B = B.compose Q.G) :
    B.logJac = B.R := by
  have eL : Entire B.logJac :=
    ((er.add er.euler).mul ez.dz).sub (er.dz.mul ez.euler)
  have pp (j : ℕ) (z : ℂ) : coeff (j+1) B.Z (z+1) = coeff (j+1) B.Z z := by
    simpa [Series.base] using pz (j+1) z
  have pd : PeriodicSeries (dz B.Z) := by
    rintro (_|j) z
    · simp [coeff_dz, hz]
    · simp only [coeff_dz]
      have he := deriv_comp_add_const (coeff (j+1) B.Z) (1 : ℂ) z
      rw [show (fun w : ℂ ↦ coeff (j+1) B.Z (w+1)) = coeff (j+1) B.Z from funext (pp j)] at he
      exact he.symm
  have pe : PeriodicSeries (euler B.Z) := by
    rintro (_|j) z
    · simp [coeff_euler]
    · simp only [coeff_euler, Pi.mul_apply, Pi.natCast_apply, pp]
  have prm : PeriodicSeries (B.R + euler B.R) := by
    intro i z
    simp only [map_add,Pi.add_apply,pr i z,pr.euler i z]
  let F := B.logJac - B.R
  have eF : Entire F := eL.sub er
  have pF : PeriodicSeries F := ((prm.mul pd).sub (pr.dz.mul pe)).sub pr
  have hpR : coeff 0 P.G.R = d.factor (0,1) := hp.eq_standard ▸ (standardChart_leading h μ).2
  have hqR : coeff 0 Q.G.R = d.factor (0,1) := hq.eq_standard ▸ (standardChart_leading k ν).2
  have hEq : P.G.act F * P.G.R = F * B.act Q.G.R := by
    have eJ := congrArg ChartMap.logJac e
    rw [compose_logJac P.regular.1 P.regular.2.1 ez er,
      compose_logJac ez er Q.regular.1 Q.regular.2.1,
      show P.G.logJac = P.G.R by rw [hp.eq_standard,standardChart_logJac],
      show Q.G.logJac = Q.G.R by rw [hq.eq_standard,standardChart_logJac]] at eJ
    have eR : P.G.R * P.G.act B.R = B.R * B.act Q.G.R := congrArg ChartMap.R e
    unfold F
    rw [P.G.act_sub eL er,sub_mul,sub_mul,eJ, mul_comm (P.G.act B.R),eR,mul_comm (B.act Q.G.R)]
  apply sub_eq_zero.mp
  change F = 0
  apply PowerSeries.ext
  intro j
  rw [map_zero]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hmul (a b : Series) : coeff 0 (a*b) = coeff 0 a * coeff 0 b := by simp
      simp only [F,ChartMap.logJac,map_sub,hmul,map_add, coeff_euler,
        Nat.cast_zero,zero_mul,add_zero,mul_zero,sub_zero,coeff_dz,hz]
      ext z
      simp
    have hAct₀ (i : ℕ) (hi : i < j) : coeff i (P.G.act F) = 0 := by
      funext z
      rw [ChartMap.act_at_order (fun k hk ↦ ih k (hk.trans hi)), ih i hi, Pi.zero_apply, zero_mul,
        Pi.zero_apply]
    apply negative_theta_zero (d := d) hj (fun z ↦ (eF j z).differentiableAt) (pF j)
    intro z
    apply mul_right_cancel₀ (P.leading.2 z)
    have he := congrFun (congrArg (coeff j) hEq) z
    rw [coeff_mul_at_order hAct₀, coeff_mul_at_order ih, Pi.mul_apply, Pi.mul_apply,
      ChartMap.act_at_order ih, P.leading.1, ChartMap.act, Series.coeff_zero_pull, hz,
      id_eq, hqR, ← hpR, mul_comm (coeff j F (z+d.τ))] at he
    rw [← hpR]
    exact he.symm

end FormalNeighborhoods
