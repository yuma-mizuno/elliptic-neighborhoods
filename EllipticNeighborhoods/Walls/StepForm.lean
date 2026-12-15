module

public import EllipticNeighborhoods.Geometry.Adapted
public import EllipticNeighborhoods.Walls.Step

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {B : g.Chart → ChartMap} {i j : g.Chart} {w : ℂ}

theorem standardStep_bracket (h : Walls d) (ss : List ℚ) {F G : Series}
    (hF : Entire F) (hG : Entire G) :
    standardStep h ss (bracket F G) = bracket (standardStep h ss F) (standardStep h ss G) := by
  induction ss with
  | nil =>
    have e (H : Series) : standardStep h [] H = deckPull d (0,1) H := by
      ext k w
      simp [standardStep, deckPull, Data.shift]
    rw [e, e, e, deckStep_bracket d hF hG]
  | cons s ss ih =>
    change wallFlow h s (standardStep h ss (bracket F G)) = _
    rw [ih, wallFlow_poisson _ _ (entire_standardStep _ _ hF) (entire_standardStep _ _ hG)]
    rfl

theorem standardStep_X_one (h : Walls d) (ss : List ℚ) (z : ℂ) :
    coeff 1 (standardStep h ss X) z = d.factor (0,1) z := by
  induction ss with
  | nil => simp [standardStep]
  | cons s ss ih =>
    have ha : EqBelow 1 (standardStep h ss X) 0 :=
      (eqBelow_one_iff _ _).mpr (by funext w; simp [coeff_zero_standardStep])
    change coeff 1 (wallFlow h s (standardStep h ss X)) z = _
    rw [wallFlow_eq_flow, flow_identity_below Nat.one_pos (wall_positive h s) ha 1 (by decide), ih]

theorem bracket_jacobian (Z V : Series) :
    bracket V Z = C (fun _ : ℂ ↦ kappa⁻¹) * (X * jacobian Z V) := by
  rw [bracket, euler, euler, jacobian]
  ring

theorem standardStep_logJac (h : Walls d) (ss : List ℚ) :
    X * jacobian (standardStep h ss base) (standardStep h ss X) = standardStep h ss X := by
  let c := C (fun _ : ℂ ↦ kappa⁻¹)
  have he : bracket X base = c * X := by
    have hz : dz base = 1 := Axis.horizontal_base
    rw [bracket_jacobian, jacobian, derivative_X, hz, base, derivative_C]
    simp [c]
  have hc : standardStep h ss (c * X) = c * standardStep h ss X := by
    let A := algebraMap ℂ entireSeries (kappa⁻¹)
    let T : entireSeries := ⟨X, entire_X⟩
    have ha : A.val = c := by rw [show A = _ from rfl, Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply]; rfl
    have hm := congrArg Subtype.val (map_mul (standardStepAlgHom h ss) A T)
    rw [standardStepAlgHom_apply, Subalgebra.coe_mul, (standardStepAlgHom h ss).commutes,
      Subalgebra.coe_mul, standardStepAlgHom_apply, ha] at hm
    exact hm
  have hh := standardStep_bracket h ss entire_X entire_base
  rw [he, hc, bracket_jacobian] at hh
  have hunit : IsUnit c := by
    have eu : IsUnit (fun _ : ℂ ↦ kappa⁻¹) :=
      isUnit_iff_exists_inv.mpr ⟨fun _ ↦ kappa, funext fun _ ↦ inv_mul_cancel₀ kappa_ne_zero⟩
    exact eu.map C
  exact hunit.mul_right_inj.mp hh.symm


namespace Adapted

variable (b : Adapted g Ω B)
include b

theorem standard_logPair (h : Walls d) (ss : List ℚ) (i : g.Chart) (hi : z ∈ i.U) :
    LogPair (density Ω i) ((B i).act (standardStep h ss base))
      ((B i).act (standardStep h ss X)) z := by
  have he : X * jacobian (standardStep h ss base) (standardStep h ss X) =
      standardStep h ss X * 1 := by rw [standardStep_logJac, mul_one]
  have hs : LogPair 1 (standardStep h ss base) (standardStep h ss X) (coeff 0 (B i).Z z) := by
    refine ⟨?_, fun k ↦ by rw [he]⟩
    exact Eventually.of_forall fun _ ↦ by simp [coeff_zero_standardStep]
  apply hs.compose (b.analytic_Z i hi) (b.analytic_T i hi) (by simp)
    (by rw [b.T1 i hi]; exact inv_ne_zero (conormal_ne g i hi))
    (fun k ↦ entire_standardStep h ss entire_base k _) (fun k ↦ entire_standardStep h ss entire_X k _)
    (coeffsAnalytic _).one_mem (fun k ↦ (congrArg (coeff k) he).eventuallyEq)
  rw [pull_one, mul_one]
  exact (b.logPair i hi).2

theorem standard_T1 (h : Walls d) (ss : List ℚ) (i : g.Chart) (hi : z ∈ i.U) :
    coeff 1 ((B i).act (standardStep h ss X)) z = d.factor (0,1) z * (conormal g i z)⁻¹ := by
  rw [ChartMap.act, coeff_pull_of_vanish (by simp), b.Z0 i hi, standardStep_X_one,
    b.T1 i hi, pow_one]
  intro k hk
  obtain rfl : k = 0 := by omega
  exact Eventually.of_forall fun _ ↦ by simp [coeff_zero_standardStep]

theorem standard_normal_glue (hΩ : Normalized g Ω) (h : Walls d) (ss : List ℚ)
    (i j : g.Chart) (a : ℤ)
    (hi : z ∈ i.U) (hj : d.shift (a,1) z ∈ j.U)
    (hb : ∀ w ∈ i.U, d.shift (a,1) w ∈ j.U →
      AgreeBelow w m (i.transfer j (B j).Z)
        ((B i).act (standardStep h ss base) + C (fun _ : ℂ ↦ (a : ℂ)))) :
    AgreeBelow z (m+1) (i.transfer j (X * (B j).R)) ((B i).act (standardStep h ss X)) := by
  apply vertical_unique_below (ρ := density Ω i) (Z := i.transfer j (B j).Z)
    (W := (B i).act (standardStep h ss base)) (a := a)
  have hc : Continuous (d.shift (a,1)) := by unfold Data.shift; fun_prop
  have hs := (i.U.isOpen.eventually_mem hi).and (hc.continuousAt.eventually (j.U.isOpen.eventually_mem hj))
  filter_upwards [eventually_eventually_nhds.mpr hs] with w hw
  obtain ⟨hl,hr⟩ := hw.self_of_nhds
  have e : Overlap i j w (d.shift (a,1) w) := ⟨hl,hr,d.proj_shift _ _⟩
  refine ⟨b.transfer_logPair hΩ e, b.standard_logPair h ss i hl, density_zero hΩ i hl,
    ?_, ?_, hb w hl hr⟩
  · have eq : coeff 0 (i.transfer j (B j).Z) =ᶠ[𝓝 w] d.shift (a,1) := by
      filter_upwards [hw] with t ht
      have et : Overlap i j t (d.shift (a,1) t) := ⟨ht.1,ht.2,d.proj_shift _ _⟩
      change coeff 0 (pull (i.transZ j) (i.transT j) (B j).Z) t = _
      rw [coeff_zero_pull, et.Z0, b.Z0 j ht.2]
    rw [coeff_dz, eq.deriv_eq]
    unfold Data.shift
    simp
  · rw [b.transfer_T1 e, b.standard_T1 h ss i hl]
    apply mul_right_cancel₀ (conormal_ne g i hl)
    rw [mul_assoc, change_jac_factor g i j (a,1) w hl hr, ← mul_assoc,
      inv_mul_cancel₀ (conormal_ne g j hr), one_mul, mul_assoc,
      inv_mul_cancel₀ (conormal_ne g i hl), mul_one]
    simp [Data.factor, TauCeti.thetaFactor_def]

end Adapted

end EllipticNeighborhoods
