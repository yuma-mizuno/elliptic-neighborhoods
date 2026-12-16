module

public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.Polar.Leading
public import FormalNeighborhoods.Theta.Bracket.Rigidity

/-!
# The obstruction criterion for lifting poles in degree nine

Polar numerators and the vanishing of their pairings give a criterion for
the simultaneous lifting of all theta leading sections. In degree nine
this identifies the lifting and obstruction formulations of reconstruction.
-/

public section
noncomputable section
namespace DegreeNine

open PowerSeries FormalNeighborhoods

/-- The height-zero section is constant, so the positive-height lift condition
of the plane cubic is equivalent to lifting at every height. -/
theorem lifts_iff_liftsAll (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) :
    Lifts τ w ↔ LiftsAll (d := data τ hτ) w slopeCut := by
  constructor
  · intro h a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact liftsAt_zero _ _
    intro f
    obtain ⟨U, hU, hf⟩ := h a ha f
    exact ⟨U, (numerator_iff τ hτ w a U).mp hU, hf⟩
  · intro h a _ f
    obtain ⟨U, hU, hf⟩ := h a f
    exact ⟨U, (numerator_iff τ hτ w a U).mpr hU, hf⟩

/-- Two liftable degree-nine sequences agree if their first rows agree.
No reconstruction equations or prescribed first row are required. -/
theorem Lifts.eq_of_first {τ : ℂ} (hτ : 0 < τ.im) {w v : Walls}
    (hw : Lifts τ w) (hv : Lifts τ v) (he : w 1 = v 1) : w = v :=
  liftable_rigidity (d := data τ hτ) (by change 5 ≤ 9; decide)
    ((lifts_iff_liftsAll τ hτ w).mp hw) ((lifts_iff_liftsAll τ hτ v).mp hv) he

private theorem value_of_below_difference (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) :
    wallValue (d := data τ hτ) (w - below w m) m = value τ hτ m (w m) := by
  have h : (w - below w m) m = w m := by simp [below]
  rw [value_eq τ hτ]
  exact wallValue_sameRow h

private theorem below_agree {w : Walls} {j m : ℕ} (hj : j < m) :
    below w m j = w j := by simp [below, hj]

/-- The degree-nine recurrence is the specialization of the general lifting
criterion and the variation formula at the first differing wall. -/
theorem lifts_iff (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) :
    Lifts τ w ↔ ∀ m, 2 ≤ m → IsNextRow τ hτ w m (w m) := by
  constructor
  · intro hl m _ a b ha hb hm f g
    subst m
    let v := below w (a+b)
    have hAgree : ∀ j < a+b, w j = v j := fun j hj ↦ (below_agree hj).symm
    have hAll := (lifts_iff_liftsAll τ hτ w).mp hl
    obtain ⟨U₀, hU₀⟩ := exists_polar_leading (d := data τ hτ) v slopeCut a f
    obtain ⟨V₀, hV₀⟩ := exists_polar_leading (d := data τ hτ) v slopeCut b g
    refine ⟨⟨U₀, (isPolarRepresentative_iff τ hτ v a f U₀).mpr hU₀⟩,
      ⟨V₀, (isPolarRepresentative_iff τ hτ v b g V₀).mpr hV₀⟩, ?_⟩
    refine ⟨⟨_, thetaBracket_mem (d := data τ hτ) f g⟩, rfl, fun U V hU hV ↦ ?_⟩
    obtain ⟨hU', hUf⟩ := (isPolarRepresentative_iff τ hτ v a f U).mp hU
    obtain ⟨hV', hVg⟩ := (isPolarRepresentative_iff τ hτ v b g V).mp hV
    have hUw := hU'.of_agree (fun j hj ↦ (hAgree j (by omega)).symm)
    have hVw := hV'.of_agree (fun j hj ↦ (hAgree j (by omega)).symm)
    obtain ⟨_, _, C, hC, hDiff⟩ := polarPair_wall_difference (d := data τ hτ) w v slopeCut ha hb hAgree
      (slopes_spec τ hτ (a+b)) hUw hVw
    have hB : C = (⟨bracket a b f.val g.val, thetaBracket_mem (d := data τ hτ) f g⟩ :
        Sections τ (a+b)) := by
      apply Subtype.ext
      rw [hUf, hVg] at hC
      exact hC
    have hZero := polarPair_zero_of_liftsThrough (slopes_spec τ hτ (a+b))
      (fun j _ _ ↦ hAll j) hUw hVw
    rw [hZero, zero_sub, value_of_below_difference, hB, ← obstruction_eq τ hτ] at hDiff
    exact hDiff.symm
  · intro hn a ha f
    obtain ⟨U, hU', hUf⟩ := exists_polar_leading (d := data τ hτ) w slopeCut a f
    have hV : ∃ V, IsPoleNumerator (d := data τ hτ) w slopeCut a V ∧ EqBelow (a+1) V U := by
      apply (formal_lift_iff (d := data τ hτ) w slopeCut a hU').2.1.mpr
      intro b ss hss V hV
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · apply pair_eq_zero_of_step
        simpa only [Nat.add_zero] using hU'.2.2.2 ss (by simpa only [Nat.add_zero] using hss)
      · rw [eq_slopes_of_spec hss]
        let v := below w (a+b)
        have hAgree : ∀ j < a+b, w j = v j := fun j hj ↦ (below_agree hj).symm
        let g : Sections τ b := ⟨coeff 0 V, hV.leading⟩
        obtain ⟨hUv, hVv, C, hC, hDiff⟩ := polarPair_wall_difference (d := data τ hτ) w v slopeCut ha hb hAgree
          (slopes_spec τ hτ (a+b)) hU' hV
        obtain ⟨_, _, B, hB, hNext⟩ := hn (a+b) (by omega) a b ha hb rfl f g
        have hVal := hNext U V ((isPolarRepresentative_iff τ hτ v a f U).mpr ⟨hUv, hUf⟩)
          ((isPolarRepresentative_iff τ hτ v b g V).mpr ⟨hVv, rfl⟩)
        rw [hUf] at hC
        have hCB : C = B := Subtype.ext (hC.trans hB.symm)
        rw [value_of_below_difference, hCB, hVal, obstruction_eq τ hτ] at hDiff
        linear_combination hDiff
    obtain ⟨V, hVN, hVU⟩ := hV
    exact ⟨V, (numerator_iff τ hτ w a V).mpr hVN,
      (PowerSeries.jet_eq_jet_iff.mp hVU 0 (by omega)).trans hUf⟩

end DegreeNine
