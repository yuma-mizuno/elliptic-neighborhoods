module

public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.Polar.Leading
public import FormalNeighborhoods.Polar.FirstWall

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

private theorem value_of_below_difference (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) :
    wallValue (d := data τ hτ) (w - below w m) m = value τ hτ m (w m) := by
  have h : (w - below w m) m = w m := by simp [below]
  rw [value_eq τ hτ]
  simp only [wallValue, h]

private theorem below_agree {w : Walls} {j m : ℕ} (hj : j < m) :
    below w m j = w j := by simp [below, hj]

private theorem polarPair_zero_second {τ : ℂ} {hτ : 0 < τ.im} {w : Walls} {a : ℕ}
    {U V : Series} (hU : IsPolarClass (d := data τ hτ) w slopeCut a U)
    {ss : List ℚ} (hs : IsSlopeList (data τ hτ) slopeCut a ss) :
    polarPair (d := data τ hτ) w a 0 ss U V = 0 := by
  have hc : ∀ j < a+1, coeff j (poleStandardStep (d := data τ hτ) w ss a U) = coeff j U := by
    simpa only [Nat.add_zero] using PowerSeries.jet_eq_jet_iff.mp
      (hU.2.2.2 ss (by simpa only [Nat.add_zero] using hs))
  have hprod : coeff a ((poleStandardStep (d := data τ hτ) w ss a U - U) * V) = 0 := by
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hsum : j.1 + j.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    rw [map_sub, hc j.1 (by omega), sub_self, zero_mul]
  simp [polarPair, transverseCT, hprod]

/-- Every prescribed leading section is represented once the standard coordinates
and their top-level identification are available. -/
theorem leadingPolar_of_projection (τ : ℂ) (hτ : 0 < τ.im)
    (project : ∀ (w : Walls) (a : ℕ),
      ∃ e : {U // IsPolarClass (d := data τ hτ) w slopeCut a U} ≃ ThetaVector 9 a,
        ∀ U x, IsStandardValue (d := data τ hτ) w a (slopes a) U.val x ↔ e U = x)
    (graded : ∀ (w : Walls) (a : ℕ) (U : Series),
      IsPolarClass (d := data τ hτ) w slopeCut a U →
      ∀ x, IsStandardValue (d := data τ hτ) w a (slopes a) U x →
        (thetaLevel (data τ hτ) x a le_rfl).val = coeff 0 U) :
    ∀ (w : Walls) (a : ℕ), 0 < a → ∀ f : Sections τ a, ∃ U, IsPolarRepresentative τ w a f U := by
  intro w a ha f
  let d := data τ hτ
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos (by decide : 0 < 9) ha) hτ 0 0
  let A (j : Fin (9*a)) := Complex.exp (kappa * τ * (j.val : ℂ)^2 / (2 * 9 * a))
  let x : ThetaVector 9 a := ⟨0, fun i ↦
    if hi : i.1.val = a then
      let j : Fin (9*a) := Fin.cast (congrArg (9 * ·) hi) i.2
      B.repr f j / A j
    else 0⟩
  have hx : thetaLevel d x a le_rfl = f := by
    rw [thetaLevel, dite_eq_right ha.ne', ← B.sum_repr f]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hco : x.2 ⟨⟨a, Nat.lt_succ_self a⟩, j⟩ = B.repr f j / A j := by simp [x]
    rw [hco]
    change (B.repr f j / A j) • (A j • B j) = B.repr f j • B j
    rw [smul_smul, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨e, he⟩ := project w a
  let U := e.symm x
  have hU := (he U x).mpr (e.apply_symm_apply x)
  refine ⟨U.val, (isPolarRepresentative_iff τ hτ w a f U.val).mpr ⟨U.property, ?_⟩⟩
  exact (graded w a U.val U.property x hU).symm.trans (congrArg Subtype.val hx)

/-- The degree-nine recurrence is the specialization of the general lifting
criterion and the variation formula at the first differing wall. -/
theorem liftsIff_of_polar (τ : ℂ) (hτ : 0 < τ.im)
    (hasPolar : ∀ (w : Walls) (a : ℕ), 0 < a → ∀ f : Sections τ a, ∃ U, IsPolarRepresentative τ w a f U)
    (truncationOnto : ∀ (w : Walls) (a : ℕ), LiftsThrough (d := data τ hτ) w slopeCut a →
      ∀ U, IsPolarClass (d := data τ hτ) w slopeCut a U →
        ∃ V, IsPoleNumerator (d := data τ hτ) w slopeCut a V ∧ EqBelow (a+1) V U)
    (criterion : ∀ (w : Walls) (a : ℕ) (U : Series),
      IsPolarClass (d := data τ hτ) w slopeCut a U →
      ((∃ V, IsPoleNumerator (d := data τ hτ) w slopeCut a V ∧ EqBelow (a+1) V U) ↔
        ∀ b ss, IsSlopeList (data τ hτ) slopeCut (a+b) ss →
          ∀ V, IsPolarClass (d := data τ hτ) w slopeCut b V →
            polarPair (d := data τ hτ) w a b ss U V = 0))
    (difference : ∀ (w v : Walls) (a b : ℕ), 0 < a → 0 < b → (∀ j < a+b, w j = v j) →
      ∀ U V, IsPolarClass (d := data τ hτ) w slopeCut a U →
        IsPolarClass (d := data τ hτ) w slopeCut b V →
        ∃ u : Sections τ (a+b), u.val = bracket a b (coeff 0 U) (coeff 0 V) ∧
          polarPair (d := data τ hτ) w a b (slopes (a+b)) U V -
            polarPair (d := data τ hτ) v a b (slopes (a+b)) U V =
              wallValue (d := data τ hτ) (w-v) (a+b) u) :
    LiftsIff τ hτ := by
  intro w
  constructor
  · intro hl m _ a b ha hb hm f g
    subst m
    let v := below w (a+b)
    have hAgree : ∀ j < a+b, w j = v j := fun j hj ↦ (below_agree hj).symm
    have hAll := (lifts_iff_liftsAll τ hτ w).mp hl
    refine ⟨hasPolar v a ha f, hasPolar v b hb g, ?_⟩
    refine ⟨⟨_, thetaBracket_mem (d := data τ hτ) f g⟩, rfl, fun U V hU hV ↦ ?_⟩
    obtain ⟨hU', hUf⟩ := (isPolarRepresentative_iff τ hτ v a f U).mp hU
    obtain ⟨hV', hVg⟩ := (isPolarRepresentative_iff τ hτ v b g V).mp hV
    have hUw := hU'.of_agree (fun j hj ↦ (hAgree j (by omega)).symm)
    have hVw := hV'.of_agree (fun j hj ↦ (hAgree j (by omega)).symm)
    obtain ⟨C, hC, hDiff⟩ := difference w v a b ha hb hAgree U V hUw hVw
    have hB : C = (⟨bracket a b f.val g.val, thetaBracket_mem (d := data τ hτ) f g⟩ :
        Sections τ (a+b)) := by
      apply Subtype.ext
      simpa only [hUf, hVg] using hC
    have hLift := truncationOnto w a (fun j _ _ ↦ hAll j) U hUw
    have hZero := (criterion w a U hUw).mp hLift b (slopes (a+b))
      (slopes_spec τ hτ (a+b)) V hVw
    rw [hZero, zero_sub, value_of_below_difference, hB, ← obstruction_eq τ hτ] at hDiff
    exact hDiff.symm
  · intro hn a ha f
    obtain ⟨U, hU⟩ := hasPolar w a ha f
    obtain ⟨hU', hUf⟩ := (isPolarRepresentative_iff τ hτ w a f U).mp hU
    have hV : ∃ V, IsPoleNumerator (d := data τ hτ) w slopeCut a V ∧ EqBelow (a+1) V U := by
      apply (criterion w a U hU').mpr
      intro b ss hss V hV
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · exact polarPair_zero_second hU' (by simpa only [Nat.add_zero] using hss)
      · rw [eq_slopes_of_spec hss]
        let v := below w (a+b)
        have hAgree : ∀ j < a+b, w j = v j := fun j hj ↦ (below_agree hj).symm
        let g : Sections τ b := ⟨coeff 0 V, hV.leading⟩
        have hUv := hU'.of_agree (fun j hj ↦ hAgree j (by omega))
        have hVv := hV.of_agree (fun j hj ↦ hAgree j (by omega))
        obtain ⟨_, _, B, hB, hNext⟩ := hn (a+b) (by omega) a b ha hb rfl f g
        have hVal := hNext U V ((isPolarRepresentative_iff τ hτ v a f U).mpr ⟨hUv, hUf⟩)
          ((isPolarRepresentative_iff τ hτ v b g V).mpr ⟨hVv, rfl⟩)
        obtain ⟨C, hC, hDiff⟩ := difference w v a b ha hb hAgree U V hU' hV
        have hCB : C = B := Subtype.ext (hC.trans (by simpa only [hUf] using hB.symm))
        rw [value_of_below_difference, hCB, hVal, obstruction_eq τ hτ] at hDiff
        linear_combination hDiff
    obtain ⟨V, hVN, hVU⟩ := hV
    exact ⟨V, (numerator_iff τ hτ w a V).mpr hVN,
      (PowerSeries.jet_eq_jet_iff.mp hVU 0 (by omega)).trans hUf⟩

/-- The lifting condition is equivalent to vanishing of the next wall obstruction at every
height `m ≥ 2`. -/
theorem lifts_iff (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) :
    Lifts τ w ↔ ∀ m, 2 ≤ m → IsNextRow τ hτ w m (w m) := by
  have h := liftsIff_of_polar τ hτ
    (fun v a _ f ↦ by
      obtain ⟨U, hU, hf⟩ := exists_polar_leading (d := data τ hτ) v slopeCut a f
      exact ⟨U, (isPolarRepresentative_iff τ hτ v a f U).mpr ⟨hU, hf⟩⟩)
    (fun _ _ hL _ hU ↦ by
      obtain ⟨V, hV, hVU⟩ := hL.matches_polarClass hU
      exact ⟨V, hV, PowerSeries.jet_eq_jet_iff.mpr hVU⟩)
    (fun v a _ hU ↦ by
      have hCriterion := formal_lift_iff (d := data τ hτ) v slopeCut a hU
      dsimp only at hCriterion
      exact hCriterion.2.1)
    (fun v w a b ha hb hPrev U V hU hV ↦ by
      obtain ⟨_, _, B, hB, hDiff⟩ :=
        polarPair_wall_difference (d := data τ hτ) v w slopeCut ha hb hPrev
          (slopes_spec τ hτ (a+b)) (F := U) (H := V) hU hV
      exact ⟨B, hB, hDiff⟩)
  exact h w

end DegreeNine
