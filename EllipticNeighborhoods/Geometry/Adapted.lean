module

public import EllipticNeighborhoods.Geometry.LogPair

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {B : g.Chart → ChartMap} {i j : g.Chart} {w : ℂ}

def density (Ω : Volume S) (i : Patch S) : Series := jet (rep (Ω i).val)

theorem density_analytic (Ω : Volume S) (i : Patch S) (hz : z ∈ i.U) :
    density Ω i ∈ coeffsAnalytic z :=
  jet_analytic (analyticOnNhd_rep (Ω i).val (z,0) ⟨hz,rfl⟩)

theorem density_zero (hΩ : Normalized g Ω) (i : g.Chart) (hz : z ∈ i.U) :
    coeff 0 (density Ω i) z = 1 :=
  (coeff_jet_zero _ _).trans ((rep_eq_residue _ hz).trans (hΩ.2 i z hz))

def adapt (g : BoundaryGerm d) (Ω : Volume g.S) (Z : g.Chart → Series)
    (i : g.Chart) : ChartMap :=
  ⟨Z i, vertical (density Ω i) (Z i) (fun w ↦ (conormal g i w)⁻¹)⟩

theorem BaseLift.adapted (hΩ : Normalized g Ω) {Z : g.Chart → Series}
    (h : BaseLift g.S Z m) : Adapted g Ω (adapt g Ω Z) := by
  intro i
  have ha (w) (hw : w ∈ i.U) : (adapt g Ω Z i).R ∈ coeffsAnalytic w :=
    vertical_analytic (density_analytic Ω i hw) (h.analytic i w hw)
      ((conormal_analytic g i w hw).inv (conormal_ne g i hw))
  refine ⟨fun k w hw ↦ (h.analytic i w hw k).differentiableAt.differentiableWithinAt,
    fun k w hw ↦ (ha w hw k).differentiableAt.differentiableWithinAt, fun w hw ↦ ?_, ?_⟩
  · exact ⟨h.zero i w hw, by
      simp only [adapt, vertical_zero, ← conormal_eq g i hw]
      exact inv_mul_cancel₀ (conormal_ne g i hw)⟩
  · intro w hw k
    have hz : coeff 0 (dz (Z i)) w = 1 := by
      have he : coeff 0 (Z i) =ᶠ[𝓝 w] id :=
        (i.U.isOpen.eventually_mem hw).mono fun _ ht ↦ h.zero i _ ht
      rw [coeff_dz, he.deriv_eq, deriv_id]
    have e := vertical_solves (density_zero hΩ i hw) hz (fun t ↦ (conormal g i t)⁻¹) k
    rw [defect, jacobian_X, map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, sub_eq_zero] at e
    exact e

namespace Adapted

variable (b : Adapted g Ω B)
include b

theorem analytic_Z (i : g.Chart) (hz : z ∈ i.U) : (B i).Z ∈ coeffsAnalytic z :=
  fun k ↦ ((b i).1 k).analyticOnNhd i.U.isOpen z hz

theorem analytic_R (i : g.Chart) (hz : z ∈ i.U) : (B i).R ∈ coeffsAnalytic z :=
  fun k ↦ ((b i).2.1 k).analyticOnNhd i.U.isOpen z hz

theorem analytic_T (i : g.Chart) (hz : z ∈ i.U) : X * (B i).R ∈ coeffsAnalytic z :=
  (coeffsAnalytic z).mul_mem transverse.property (b.analytic_R i hz)

theorem Z0 (i : g.Chart) (hz : z ∈ i.U) : coeff 0 (B i).Z z = z := ((b i).2.2.1 z hz).1

theorem R0 (i : g.Chart) (hz : z ∈ i.U) : coeff 0 (B i).R z = (conormal g i z)⁻¹ := by
  apply mul_right_cancel₀ (conormal_ne g i hz)
  rw [inv_mul_cancel₀ (conormal_ne g i hz), conormal_eq g i hz]
  exact ((b i).2.2.1 z hz).2

theorem T1 (i : g.Chart) (hz : z ∈ i.U) :
    coeff 1 ((X : Series) * (B i).R) z = (conormal g i z)⁻¹ := by
  rw [show coeff 1 ((X : Series) * (B i).R) = coeff 0 (B i).R by simp, b.R0 i hz]

theorem logPair (i : g.Chart) (hz : z ∈ i.U) :
    LogPair (density Ω i) (B i).Z (X * (B i).R) z := by
  apply logPair_X
  intro k
  rw [defect, jacobian_X, map_sub, Pi.sub_apply, map_zero, Pi.zero_apply, sub_eq_zero]
  exact (b i).2.2.2 z hz k

theorem transfer_logPair (hΩ : Normalized g Ω) (h : Overlap i j z w) :
    LogPair (density Ω i) (i.transfer j (B j).Z) (i.transfer j (X * (B j).R)) z := by
  obtain ⟨l,rfl⟩ := d.exists_shift_of_proj_eq h.proj.symm
  have hv : coeff 1 (i.transT j) z ≠ 0 := by
    rw [h.T1]
    have e := change_jac_factor g i j l z h.left h.right
    apply left_ne_zero_of_mul (b := conormal g i z)
    rw [e]
    exact mul_ne_zero (conormal_ne g j h.right) (TauCeti.thetaFactor_ne_zero _ _ _)
  apply LogPair.compose (σ := density Ω j) _ h.Z h.T h.T0 hv
    (by rw [h.Z0]; exact b.analytic_Z j h.right)
    (by rw [h.Z0]; exact b.analytic_T j h.right) (by rw [h.Z0]; exact density_analytic Ω j h.right)
    _ (hΩ.1.jet_equation i j l h.left h.right)
  · rw [h.Z0]
    exact b.logPair j h.right
  · rw [h.Z0]
    intro k
    exact (j.U.isOpen.eventually_mem h.right).mono fun _ ht ↦ (b.logPair j ht).2 k

theorem transfer_T1 (h : Overlap i j z w) :
    coeff 1 (i.transfer j (X * (B j).R)) z = (conormal g j w)⁻¹ * jac (change i j) (z,0) := by
  change coeff 1 (pull (i.transZ j) (i.transT j) (X * (B j).R)) z = _
  rw [coeff_pull_of_vanish h.T0.eq_of_nhds, h.Z0, b.T1 j h.right, h.T1, pow_one]
  intro k hk
  obtain rfl : k = 0 := by omega
  simp

end Adapted

theorem BaseLift.normal_glue (hΩ : Normalized g Ω) (b : Adapted g Ω B)
    (h : BaseLift g.S (fun i ↦ (B i).Z) m) (i j : g.Chart) (a : ℤ)
    (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
    AgreeBelow z (m+1) (i.transfer j (X * (B j).R)) (X * (B i).R) := by
  apply vertical_unique_below (ρ := density Ω i) (Z := i.transfer j (B j).Z)
    (W := (B i).Z) (a := a)
  have he (w : ℂ) (hw : w ∈ i.U) (ht : w + a ∈ j.U) :
      coeff 0 (i.transfer j (B j).Z) w = w + a := by
    change coeff 0 (pull (i.transZ j) (i.transT j) (B j).Z) w = _
    rw [coeff_zero_pull, (Overlap.int i j a hw ht).Z0, b.Z0 j ht]
  have hs : ∀ᶠ w in 𝓝 z, w ∈ i.U ∧ w + a ∈ j.U :=
    (i.U.isOpen.eventually_mem hi).and
      ((continuousAt_id.add continuousAt_const).eventually (j.U.isOpen.eventually_mem hj))
  filter_upwards [eventually_eventually_nhds.mpr hs] with w hw
  obtain ⟨hl,hr⟩ := hw.self_of_nhds
  have e := Overlap.int i j a hl hr
  refine ⟨b.transfer_logPair hΩ e, b.logPair i hl, density_zero hΩ i hl, ?_, ?_,
    h.glue i j a w hl hr⟩
  · have eq : coeff 0 (i.transfer j (B j).Z) =ᶠ[𝓝 w] fun t ↦ t+a :=
      hw.mono fun _ ht ↦ he _ ht.1 ht.2
    rw [coeff_dz, eq.deriv_eq]
    simp
  · rw [b.transfer_T1 e, b.T1 i hl]
    apply mul_right_cancel₀ (conormal_ne g i hl)
    rw [mul_assoc, change_jac_int g i j a hl hr, inv_mul_cancel₀ (conormal_ne g j hr),
      inv_mul_cancel₀ (conormal_ne g i hl)]

theorem BaseLift.limit (Z : ℕ → Patch S → Series) (h : ∀ n, BaseLift S (Z n) (n+1))
    (he : ∀ n i, EqBelow (n+1) (Z (n+1) i) (Z n i)) :
    ∀ m, BaseLift S (fun i ↦ assemble fun n ↦ Z n i) m := by
  have hh (n i) : EqBelow (n+1) (assemble fun k ↦ Z k i) (Z n i) :=
    (assemble_spec _ (fun k ↦ (he k i).mono (Nat.le_succ k)) _).trans (he n i)
  intro m
  constructor
  · intro i w hw k
    rw [hh k i k (Nat.lt_succ_self _)]
    exact (h k).analytic i w hw k
  · intro i w hw
    rw [hh 0 i 0 (Nat.lt_succ_self _)]
    exact (h 0).zero i w hw
  · intro i j a w hi hj k hk
    have e := Overlap.int i j a hi hj
    rw [e.transfer_below (fun l hl ↦ (hh k j l hl).eventuallyEq) k (Nat.lt_succ_self k),
      (h k).glue i j a w hi hj k (Nat.lt_succ_self k), map_add, map_add, hh k i k (Nat.lt_succ_self _)]

theorem formalAdapted (hΩ : Normalized g Ω) :
    ∃ B, Adapted g Ω B ∧ ∀ (i j : g.Chart) (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U →
      sameAt z (i.transfer j (B j).Z) ((B i).Z + C (fun _ : ℂ ↦ (a : ℂ))) ∧
      sameAt z (i.transfer j (X * (B j).R)) (X * (B i).R) := by
  let L := fun m ↦ {Z : g.Chart → Series // BaseLift g.S Z (m+1)}
  let f (n) (x : L n) : L (n+1) :=
    ⟨(x.property.lift_next (Nat.succ_pos n)).choose,
      (x.property.lift_next (Nat.succ_pos n)).choose_spec.1⟩
  let A : ∀ n, L n := Nat.rec (motive := L) ⟨_, BaseLift.initial g.S⟩ f
  let Z := fun i ↦ assemble fun n ↦ (A n).val i
  have h (m) : BaseLift g.S Z m := BaseLift.limit (fun n ↦ (A n).val) (fun n ↦ (A n).property)
    (fun n ↦ ((A n).property.lift_next (Nat.succ_pos n)).choose_spec.2) m
  have b := (h 1).adapted hΩ
  refine ⟨adapt g Ω Z, b, fun i j a w hi hj ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · exact (h (k+1)).glue i j a w hi hj k (Nat.lt_succ_self _)
  · exact BaseLift.normal_glue hΩ b (h k) i j a hi hj k (Nat.lt_succ_self _)

end EllipticNeighborhoods
