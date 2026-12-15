module

public import EllipticNeighborhoods.Projection.WallAction
public import EllipticNeighborhoods.Projection.StandardLinear
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The meromorphic standard expansion under a change of cut. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {h : Walls d} {μ ν : ℝ}
  {m : ℕ} {a : Am g.S m} {F G : Series}

theorem pull_mul_entire (Z V : Series) (hV : coeff 0 V = 0)
    {F G : Series} (hF : Entire F) (hG : Entire G) :
    pull Z V (F*G) = pull Z V F * pull Z V G := by
  ext j z
  exact pull_mul_at (by rw [hV]; rfl) (fun k ↦ hF k _) (fun k ↦ hG k _) j

theorem pull_pow_X (Z V : Series) (hV : coeff 0 V = 0) (m : ℕ) :
    pull Z V (X^m) = V ^ m := by
  induction m with
  | zero => simp [pull_one]
  | succ m ih =>
    rw [pow_succ, pull_mul_entire _ _ hV (entireSeries.pow_mem entire_X _) entire_X, ih, pow_succ]
    congr 1
    ext j z
    exact pull_X_at (by rw [hV]; rfl) j

private theorem cutExpansion_clear (hΩ : Normalized g Ω) (hμν : μ ≤ ν)
    (hF : StandardExpansion g Ω h μ a F) (hG : StandardExpansion g Ω h ν a G) :
    ∃ D : CutTower h μ ν, (D.image X)^m * onLog F =
      X^m * pull (D.image Series.base) (D.image X) (onLog G) := by
  have hFent := entire_onLog hF.1
  obtain ⟨_, _, B, hB, hdata⟩ := hF
  obtain ⟨D, hD⟩ := hB.move_cut_forward hμν
  let L := (D.image X)^m * onLog F
  let R := X^m * pull (D.image Series.base) (D.image X) (onLog G)
  have hL : Entire L := (entireSeries.pow_mem (D.entire_image entire_X) m).mul hFent
  have hP : Entire (pull (D.image Series.base) (D.image X) (onLog G)) :=
    fun k z ↦ analytic_coeff_pull (fun j ↦ D.entire_image entire_base j z)
      (fun j ↦ D.entire_image entire_X j z) (fun j ↦ entire_onLog hG.1 j _) k
  have hR : Entire R := (entireSeries.pow_mem entire_X m).mul hP
  refine ⟨D, ?_⟩
  ext j z
  obtain ⟨i, hz⟩ := patch_cover g.S z
  have hU (w : ℂ) (hw : w ∈ i.U) : coeff 1 ((X : Series) * (B i).R) w ≠ 0 := by
    rw [hB.1.T1 i hw]
    exact inv_ne_zero (conormal_ne g i hw)
  have he : sameOn i.U ((B i).act L) ((B i).act R) := by
    obtain ⟨u, hu, hFu⟩ := hdata i
    have hGu := hG.chart_eq hΩ hD i hu
    intro w hw k
    unfold L R
    let V := X * (B i).R
    let U := (B i).Z
    have hV : coeff 0 V = 0 := by simp [V]
    change coeff k (pull U V ((D.image X)^m * onLog F)) w =
      coeff k (pull U V (X^m * pull (D.image Series.base) (D.image X) (onLog G))) w
    have hDp (r : ℕ) : pull U V ((D.image X)^r) = (pull U V (D.image X))^r := by
      induction r with
      | zero => simp [pull_one]
      | succ r ih =>
        rw [pow_succ, pull_mul_entire _ _ hV (entireSeries.pow_mem (D.entire_image entire_X) r)
          (D.entire_image entire_X), ih, pow_succ]
    rw [pull_mul_entire _ _ hV (entireSeries.pow_mem (D.entire_image entire_X) m) hFent,
      pull_mul_entire _ _ hV (entireSeries.pow_mem entire_X m) hP,
      hDp m, pull_pow_X _ _ hV]
    have hLA : pull U V (D.image X) = X * (cutChart D (B i)).R := (cutChart_normal D (B i)).symm
    have hRA : pull U V (pull (D.image Series.base) (D.image X) (onLog G)) =
        (cutChart D (B i)).act (onLog G) := (D.cutChart_act (B i) (entire_onLog hG.1)).symm
    rw [hLA, hRA]
    have eL : AgreeBelow w (k+1) (pull U V (onLog F)) ((B i).R^m * jet u) :=
      fun j _ ↦ hFu w hw j
    have eR : AgreeBelow w (k+1) ((cutChart D (B i)).act (onLog G))
        ((cutChart D (B i)).R^m * jet u) :=
      fun j _ ↦ hGu w hw j
    rw [((show AgreeBelow w (k+1) _ _ from fun _ _ ↦ rfl).mul eL) k (Nat.lt_succ_self k),
      ((show AgreeBelow w (k+1) _ _ from fun _ _ ↦ rfl).mul eR) k (Nat.lt_succ_self k)]
    have hh : (X * (cutChart D (B i)).R)^m * ((B i).R^m * jet u) =
        V^m * ((cutChart D (B i)).R^m * jet u) := by
      dsimp [V]
      simp only [mul_pow]
      ring
    rw [hh]
  exact sameOn_of_pull_sameOn i.U.isOpen
    (fun k w _ ↦ (hL k w).differentiableAt.differentiableWithinAt)
    (fun k w _ ↦ (hR k w).differentiableAt.differentiableWithinAt)
    (fun _ hw ↦ hB.1.Z0 i hw) (fun _ _ ↦ by simp) hU he z hz j

theorem eqBelow_mul_unit_cancel {R F G : Series} {k : ℕ} (hR : IsUnit R)
    (he : EqBelow k (R*F) (R*G)) : EqBelow k F G := by
  obtain ⟨u, rfl⟩ := hR
  have hh := (EqBelow.refl (↑u⁻¹ : Series)).mul he
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh

/-- In the Laurent expansion at a smaller cut, crossing walls is substitution
by the ordered wall product from the larger cut back to the smaller one. -/
theorem StandardExpansion.move_cut (hΩ : Normalized g Ω) (hμν : μ ≤ ν)
    (hF : StandardExpansion g Ω h μ a F) (hG : StandardExpansion g Ω h ν a G)
    {ss : List ℚ} (hs : ss.Pairwise (· < ·))
    (hss : ∀ s : ℚ, s ∈ ss ↔ μ < (s : ℝ) ∧ (s : ℝ) ≤ ν ∧ hitsDegree m s) :
    EqBelow (m+1) (onLog F) (poleProduct h ss m (onLog G)) := by
  obtain ⟨D, hD⟩ := cutExpansion_clear hΩ hμν hF hG
  let tt := D.crossed (2*m)
  let NF := wallProduct h tt X
  have heL : EqBelow (2*m+1) ((D.image X)^m * onLog F) (NF^m * onLog F) :=
    ((D.image_spec X (2*m)).pow m).mul (EqBelow.refl _)
  have heR : EqBelow (2*m+1) (X^m * pull (D.image Series.base) (D.image X) (onLog G))
      (X^m * wallProduct h tt (onLog G)) :=
    (EqBelow.refl _).mul (D.pull_approx (2*m) (entire_onLog hG.1))
  have he : EqBelow (2*m+1) (NF^m * onLog F) (NF^m * poleProduct h tt m (onLog G)) := by
    exact heL.symm.trans (hD ▸ (heR.trans (by
      rw [poleProduct_clear h tt m (entire_onLog hG.1)]
      exact EqBelow.refl _)))
  let R := tail NF
  have hN : X * R = NF := normal_tail_eq (by rw [wallProduct_zero, coeff_zero_X])
  have he' : EqBelow (m+1) (R^m * onLog F) (R^m * poleProduct h tt m (onLog G)) := by
    intro k hk
    have hh := he (k+m) (by omega)
    rw [← hN, mul_pow, mul_assoc, mul_assoc, coeff_X_pow_mul, coeff_X_pow_mul] at hh
    exact hh
  have hR : IsUnit (R^m) := by
    apply IsUnit.pow
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_tail,
      wallProduct_first_normal]
    exact isUnit_one
  have hcongr := poleProduct_eqBelow_of_active_mem h m (D.sorted (2*m)) hs
    (k := m+1) (F := onLog G) (fun s ha ↦ by
      obtain ⟨k,hk,hkm,j,hj⟩ := ha
      rw [D.mem (2*m), hss]
      exact ⟨fun h ↦ ⟨h.1,h.2.1, k,hk,by omega,j,hj⟩,
        fun h ↦ ⟨h.1,h.2.1, k,hk,by omega,j,hj⟩⟩)
  exact (eqBelow_mul_unit_cancel hR he').trans hcongr

/-- The horizontal residue of a standard expansion is independent of the cut. -/
theorem StandardExpansion.ct_eq (hΩ : Normalized g Ω)
    (hF : StandardExpansion g Ω h μ a F) (hG : StandardExpansion g Ω h ν a G) :
    transverseCT m (onLog F) = transverseCT m (onLog G) := by
  have forward {μ ν : ℝ} {F G : Series} (hμν : μ ≤ ν)
      (hF : StandardExpansion g Ω h μ a F) (hG : StandardExpansion g Ω h ν a G) :
      transverseCT m (onLog F) = transverseCT m (onLog G) := by
    obtain ⟨B,hB,_⟩ := hF.2.2
    obtain ⟨D,_⟩ := hB.move_cut_forward hμν
    have e := hF.move_cut hΩ hμν hG (D.sorted m) (D.mem m)
    exact (transverseCT_eq_of_eqBelow e).trans
      (transverseCT_poleProduct h (D.crossed m) m (entire_onLog hG.1) (PeriodicSeries.onLog G))
  rcases le_total μ ν with h | h
  · exact forward h hF hG
  · exact (forward h hG hF).symm

/-- The scalar part of the standard projection can be read from any cut. -/
theorem standardProjection_zero_atCut (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (a : Am g.S m) (μ : ℝ) :
    (standardProjection hΩ hh m a).1 =
      transverseCT m (onLog (standardSeries hΩ hh m μ a)) := by
  change TauCeti.circleLaurentCoeff (coeff m (standardSeries hΩ hh m 0 a)) 0 1 0 = _
  rw [← transverseCT_onLog]
  exact (standardSeries_spec hΩ hh 0 a).ct_eq hΩ (standardSeries_spec hΩ hh μ a)

end EllipticNeighborhoods
