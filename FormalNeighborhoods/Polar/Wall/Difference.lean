module

public import FormalNeighborhoods.Polar.Entire
public import FormalNeighborhoods.Polar.Wall.Fourier
public import FormalNeighborhoods.Theta.Bracket.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of the polar pairing with the wall

If two walls have the same lower rows, the change in the obstruction pairing is the period functional of their first difference evaluated on the theta bracket.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries WallConstantTerm

theorem coeff_wall_sub {d : Data} (h k : Walls d) (m : ℕ) (s : ℚ) :
    coeff m (wall (h - k) s) = coeff m (wall h s) - coeff m (wall k s) := by
  funext z
  simp only [wall, coeff_mk, Pi.sub_apply]
  split_ifs with hs
  · rw [Walls.entry, Walls.entry, Walls.entry]
    split_ifs <;> simp [sub_mul, Pi.sub_apply]
  · simp

theorem integral_poleDerivative_zero {f : ℂ → ℂ}
    (ha : ∀ z, AnalyticAt ℂ f z) (hp : Function.Periodic f 1) :
    (∫ x : ℝ in 0..1, poleDerivative f (x : ℂ)) = 0 := by
  have hc : Continuous (deriv f) := continuous_iff_continuousAt.mpr fun z ↦ (ha z).deriv.continuousAt
  have hc' : Continuous (fun x : ℝ ↦ deriv f (x : ℂ)) := hc.comp Complex.continuous_ofReal
  have hr (t : ℝ) : t • (1 : ℂ) = (t : ℂ) := by simp [Algebra.smul_def]
  have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (f := f) (f' := deriv f) (z₀ := 0) (z₁ := 1)
    (by simpa only [zero_add, hr] using hc'.continuousOn)
    (fun t _ ↦ ((ha _).differentiableAt).hasDerivAt)
  simp only [smul_eq_mul, one_mul, zero_add, hr] at h
  have hep : f 1 = f 0 := by simpa using hp 0
  rw [hep, sub_self] at h
  unfold poleDerivative
  rw [intervalIntegral.integral_div, h, zero_div]

private theorem wall_integral_correction {f g W : ℂ → ℂ} (a b : ℕ)
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) (hW : ∀ z, AnalyticAt ℂ W z)
    (hfp : Function.Periodic f 1) (hgp : Function.Periodic g 1) (hWp : Function.Periodic W 1) :
    (∫ x : ℝ in 0..1, g (x : ℂ) *
      (((a + b : ℕ) : ℂ) * W x * poleDerivative f x + poleDerivative W x * (a * f x))) =
    ∫ x : ℝ in 0..1, W (x : ℂ) * thetaBracket a b f g (x : ℂ) := by
  let E : ℂ → ℂ := fun z ↦ g z * W z * f z
  have hE (z : ℂ) : AnalyticAt ℂ E z := ((hg z).mul (hW z)).mul (hf z)
  have hEp : Function.Periodic E 1 := fun z ↦ by simp only [E, hgp z, hWp z, hfp z]
  have hV : Continuous (fun z ↦ W z * thetaBracket a b f g z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hW z).mul (((analyticAt_const.mul (hg z)).mul (hf z).deriv).sub
      ((analyticAt_const.mul (hf z)).mul (hg z).deriv) |>.div_const)).continuousAt
  have hD : Continuous (poleDerivative E) :=
    continuous_iff_continuousAt.mpr fun z ↦ ((hE z).deriv.div_const).continuousAt
  have hterm (z : ℂ) : g z *
      (((a + b : ℕ) : ℂ) * W z * poleDerivative f z + poleDerivative W z * (a * f z)) =
      W z * thetaBracket a b f g z + (a : ℂ) * poleDerivative E z := by
    unfold poleDerivative thetaBracket
    rw [show deriv E z = (deriv g z * W z + g z * deriv W z) * f z +
        g z * W z * deriv f z by
      change deriv (g * W * f) z = _
      rw [deriv_mul ((hg z).differentiableAt.mul (hW z).differentiableAt) (hf z).differentiableAt,
        deriv_mul (hg z).differentiableAt (hW z).differentiableAt]
      rfl]
    push_cast
    ring
  simp_rw [hterm]
  have hV' : Continuous (fun x : ℝ ↦ W x * thetaBracket a b f g x) := hV.comp Complex.continuous_ofReal
  have hD' : Continuous (fun x : ℝ ↦ (a : ℂ) * poleDerivative E x) :=
    (hD.comp Complex.continuous_ofReal).const_mul (a : ℂ)
  rw [intervalIntegral.integral_add (hV'.intervalIntegrable 0 1) (hD'.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_poleDerivative_zero hE hEp, mul_zero, add_zero]

theorem integral_list_map {ι : Type*} (ss : List ι) (G : ι → ℝ → ℂ)
    (hG : ∀ s, Continuous (G s)) :
    (∫ x : ℝ in 0..1, (ss.map fun s ↦ G s x).sum) =
      (ss.map fun s ↦ ∫ x : ℝ in 0..1, G s x).sum := by
  have hsum (tt : List ι) : Continuous (fun x ↦ (tt.map fun s ↦ G s x).sum) := by
    induction tt with
    | nil => exact continuous_const
    | cons s tt ih => exact (hG s).add ih
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [intervalIntegral.integral_add ((hG s).intervalIntegrable 0 1)
      ((hsum ss).intervalIntegrable 0 1), ih]

/-- When the lower wall rows agree, the change in the polar obstruction pairing is given by the
leading wall difference applied to the theta bracket. -/
theorem polarPair_wall_difference {d : Data} (h k : Walls d) (μ : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hprev : ∀ j < a+b, h j = k j)
    {ss : List ℚ} (hs : IsSlopeList d μ (a+b) ss)
    {F H : Series} (hF : IsPolarClass h μ a F) (hH : IsPolarClass h μ b H) :
    IsPolarClass k μ a F ∧ IsPolarClass k μ b H ∧
      ∃ u : ThetaPiece d (a+b), u.val = thetaBracket a b (coeff 0 F) (coeff 0 H) ∧
        polarPair h a b ss F H - polarPair k a b ss F H = wallValue (h-k) (a+b) u := by
  let m := a + b
  have hm : 0 < m := by dsimp [m]; omega
  let f : ThetaPiece d a := ⟨coeff 0 F, hF.leading⟩
  let g : ThetaPiece d b := ⟨coeff 0 H, hH.leading⟩
  let u : ThetaPiece d m := ⟨thetaBracket a b f.val g.val, thetaBracket_mem f g⟩
  refine ⟨hF.of_agree (fun j hj ↦ hprev j (by omega)), hH.of_agree (fun j hj ↦ hprev j (by omega)),
    u, rfl, ?_⟩
  let P := poleStandardStep h ss a F - F
  let Q := poleStandardStep k ss a F - F
  let W (s : ℚ) := coeff m (wall (h - k) s)
  let integrand (s : ℚ) (z : ℂ) := g.val z *
    ((m : ℂ) * W s z * poleDerivative f.val z + poleDerivative (W s) z * (a * f.val z))
  have hW (s : ℚ) (z : ℂ) : AnalyticAt ℂ (W s) z := entire_wall (h-k) s m z
  have hIntegrand (s : ℚ) : Continuous (integrand s) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hH.1 0 z).mul (((analyticAt_const.mul (hW s z)).mul ((hF.1 0 z).deriv.div_const)).add
      (((hW s z).deriv.div_const).mul (analyticAt_const.mul (hF.1 0 z))))).continuousAt
  have hAg : AgreeBelow m P Q := fun j hj ↦ by
    simp only [P, Q, map_sub, poleStandardStep_agree hprev ss a F j hj]
  have hQ₀ : coeff 0 Q = 0 := by
    funext z
    simp only [Q, map_sub, Pi.sub_apply, coeff_poleStandardStep_zero, Pi.zero_apply]
    have hf := congrFun hF.deckNumerator_zero z
    simp only [coeff_mk, pow_zero, one_mul] at hf
    rw [hf, sub_self]
  have hPoint (z : ℂ) : coeff m (P * H) z - coeff m (Q * H) z =
      (ss.map fun s ↦ integrand s z).sum := by
    have he := congrFun (coeff_mul_difference hm hAg (fun _ _ ↦ rfl) hQ₀
      (P := H) (Q := H)) z
    simp only [Pi.mul_apply, Pi.sub_apply, P, Q, map_sub, sub_sub_sub_cancel_right] at he
    rw [he, poleStandardStep_top_difference hm hprev ss a F z hF.deckNumerator_zero]
    rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s _
    have hd : poleDerivative (W s) z = poleDerivative (coeff m (wall h s)) z -
        poleDerivative (coeff m (wall k s)) z := by
      unfold W poleDerivative
      rw [coeff_wall_sub, deriv_sub (entire_wall h s m z).differentiableAt
        (entire_wall k s m z).differentiableAt, sub_div]
    simp only [integrand, W, coeff_wall_sub, Pi.sub_apply, f, g] at hd ⊢
    rw [hd, mul_comm]
  have hP : Entire P := (hF.1.poleStandardStep h ss a).sub hF.1
  have hQ : Entire Q := (hF.1.poleStandardStep k ss a).sub hF.1
  change ((∫ x : ℝ in 0..1, coeff m (P * H) (x : ℂ)) -
    (∫ x : ℝ in 0..1, coeff m (Q * H) (x : ℂ))) = _
  have hPc : Continuous (fun x : ℝ ↦ coeff m (P * H) (x : ℂ)) :=
    ((hP.mul hH.1).continuous m).comp Complex.continuous_ofReal
  have hQc : Continuous (fun x : ℝ ↦ coeff m (Q * H) (x : ℂ)) :=
    ((hQ.mul hH.1).continuous m).comp Complex.continuous_ofReal
  rw [← intervalIntegral.integral_sub (hPc.intervalIntegrable 0 1) (hQc.intervalIntegrable 0 1)]
  simp_rw [hPoint]
  rw [integral_list_map ss (fun s x ↦ integrand s (x : ℂ))
    (fun s ↦ (hIntegrand s).comp Complex.continuous_ofReal), ← sum_wall_top_integral (h-k) hm hs u]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  exact wall_integral_correction a b (hF.1 0) (hH.1 0) (hW s)
    (hF.2.1 0) (hH.2.1 0) ((periodic_wall (h-k) s) m)

end FormalNeighborhoods
