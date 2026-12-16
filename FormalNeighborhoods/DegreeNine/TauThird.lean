module

public import FormalNeighborhoods.DegreeNine.Wall.ThirdPeriod

/-!
# The second three-torsion translation

Translation by one third of the elliptic period, with its normal gauge,
acts by a cyclic shift on the wall rows. This symmetry gives the shorter
period used in the reduced vectors.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries Function
open FormalNeighborhoods FormalNeighborhoods.WallConstantTerm

private def thirdWeight (τ : ℂ) (a j : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-κ * 3 * ((j : ℂ) - a) * (z + τ / 6))

private def thirdNumerator (τ : ℂ) (a : ℕ) (U : Series) : Series :=
  PowerSeries.mk fun j z ↦ thirdWeight τ a j z * coeff j U (z + τ/3)

private theorem coeff_thirdNumerator (τ : ℂ) (a : ℕ) (U : Series) (j : ℕ) (z : ℂ) :
    coeff j (thirdNumerator τ a U) z = thirdWeight τ a j z * coeff j U (z + τ/3) := by
  rw [thirdNumerator, coeff_mk]

private theorem derivative_thirdNumerator {τ : ℂ} (a j : ℕ) {U : Series} (eU : Entire U) (z : ℂ) :
    poleDerivative (coeff j (thirdNumerator τ a U)) z = thirdWeight τ a j z *
      (poleDerivative (coeff j U) (z + τ/3) - 3 * ((j : ℂ) - a) * coeff j U (z + τ/3)) := by
  have hShift : HasDerivAt (fun w : ℂ ↦ w + τ/3) 1 z := (hasDerivAt_id z).add_const _
  have hf := (eU j (z+τ/3)).differentiableAt.hasDerivAt.comp z hShift
  have hWeight : HasDerivAt (thirdWeight τ a j)
      (-κ * 3 * ((j : ℂ) - a) * thirdWeight τ a j z) z := by
    unfold thirdWeight
    simpa only [id_eq, mul_one, mul_comm (Complex.exp _)] using
      ((hasDerivAt_id z).add_const (τ/6) |>.const_mul (-κ * 3 * ((j : ℂ) - a)) |>.cexp)
  have hMul : HasDerivAt (fun w ↦ thirdWeight τ a j w * coeff j U (w + τ/3))
      ((-κ * 3 * ((j : ℂ) - a) * thirdWeight τ a j z) * coeff j U (z+τ/3) +
        thirdWeight τ a j z * (deriv (coeff j U) (z+τ/3) * 1)) z := hWeight.mul hf
  rw [poleDerivative, funext (coeff_thirdNumerator τ a U j), hMul.deriv]
  simp only [mul_one, poleDerivative]
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  unfold κ kappa at *
  field_simp
  ring

private theorem thirdWeight_add (τ : ℂ) (a i j : ℕ) (z : ℂ) :
    thirdWeight τ 0 i z * thirdWeight τ a j z = thirdWeight τ a (i+j) z := by
  rw [thirdWeight, thirdWeight, thirdWeight, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem thirdNumerator_ad (τ : ℂ) (a : ℕ) {H U : Series} (eH : Entire H) (eU : Entire U) :
    thirdNumerator τ a (ad poleDerivative a H U) =
      ad poleDerivative a (thirdNumerator τ 0 H) (thirdNumerator τ a U) := by
  apply PowerSeries.ext
  intro m
  funext z
  rw [coeff_thirdNumerator, coeff_ad_apply, coeff_ad_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [coeff_thirdNumerator, derivative_thirdNumerator a p.2 eU,
    derivative_thirdNumerator 0 p.1 eH]
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, ← thirdWeight_add]
  push_cast
  ring

private theorem thirdNumerator_flow (τ : ℂ) (a : ℕ) {H U : Series} (eH : Entire H) (eU : Entire U) :
    thirdNumerator τ a (poleFlow a H U) =
      poleFlow a (thirdNumerator τ 0 H) (thirdNumerator τ a U) := by
  have hEntire (i : ℕ) : Entire ((ad poleDerivative a H)^[i] U) := by
    induction i with
    | zero => exact eU
    | succ i ih => rw [Function.iterate_succ_apply']; exact eH.adPole ih a
  have hIter (i : ℕ) : thirdNumerator τ a ((ad poleDerivative a H)^[i] U) =
      (ad poleDerivative a (thirdNumerator τ 0 H))^[i] (thirdNumerator τ a U) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [Function.iterate_succ_apply', thirdNumerator_ad τ a eH (hEntire i), ih]
  apply PowerSeries.ext
  intro j
  funext z
  change coeff j (thirdNumerator τ a (FormalNeighborhoods.flow poleDerivative a H U)) z =
    coeff j (FormalNeighborhoods.flow poleDerivative a (thirdNumerator τ 0 H) (thirdNumerator τ a U)) z
  simp only [coeff_thirdNumerator, FormalNeighborhoods.WallConstantTerm.coeff_flow,
    Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, ← hIter, coeff_thirdNumerator, Algebra.smul_def]
  ring

private theorem thirdNumerator_entire {τ : ℂ} {a : ℕ} {U : Series} (eU : Entire U) :
    Entire (thirdNumerator τ a U) := by
  intro j z
  rw [funext (coeff_thirdNumerator τ a U j)]
  have ht : AnalyticAt ℂ (fun w : ℂ ↦ w + τ/3) z := by fun_prop
  have he : AnalyticAt ℂ (fun w ↦ coeff j U (w + τ/3)) z := by
    change AnalyticAt ℂ ((coeff j U) ∘ (fun w : ℂ ↦ w + τ/3)) z
    exact AnalyticAt.comp (f := fun w : ℂ ↦ w + τ/3) (eU j (z+τ/3)) ht
  exact (by unfold thirdWeight; fun_prop : AnalyticAt ℂ (thirdWeight τ a j) z).mul
    he

private theorem thirdNumerator_periodic {τ : ℂ} {a : ℕ} {U : Series} (pU : PeriodicSeries U) :
    PeriodicSeries (thirdNumerator τ a U) := by
  intro j z
  rw [coeff_thirdNumerator, coeff_thirdNumerator, add_right_comm z 1 (τ/3), pU j]
  congr 1
  rw [thirdWeight, thirdWeight, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-3*((j : ℤ)-a), by push_cast; unfold κ; ring⟩

private theorem thirdNumerator_deck {τ : ℂ} {hτ : 0 < τ.im} (a : ℕ) (U : Series) :
    thirdNumerator τ a (deckNumerator (data τ hτ) a U) =
      deckNumerator (data τ hτ) a (thirdNumerator τ a U) := by
  apply PowerSeries.ext
  intro j
  funext z
  simp only [coeff_thirdNumerator, deckNumerator, coeff_mk]
  rw [add_right_comm z τ (τ/3)]
  simp only [thirdWeight, Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_neg,
    ← Complex.exp_natCast_mul]
  calc
    _ = Complex.exp (-κ * 3 * ((j : ℂ) - a) * (z + τ/6) +
        ((j : ℂ) * (2 * Real.pi * Complex.I * (0 : ℤ) - Real.pi * Complex.I * (9 : ℤ) * τ -
          2 * Real.pi * Complex.I * (9 : ℤ) * (z+τ/3))) +
        (a : ℂ) * -(2 * Real.pi * Complex.I * (0 : ℤ) - Real.pi * Complex.I * (9 : ℤ) * τ -
          2 * Real.pi * Complex.I * (9 : ℤ) * (z+τ/3))) * coeff j U (z+τ/3+τ) := by
          push_cast
          rw [Complex.exp_add, Complex.exp_add]
          ring
    _ = _ := by
      simp only [← mul_assoc, ← Complex.exp_add]
      congr 2
      unfold κ
      push_cast
      ring

private def tauThirdRows (w : Walls) : Walls :=
  fun m j ↦ atIndex (w m) ((j.val : ℤ) - 3*m)

private theorem atIndex_tauThirdRows (w : Walls) (m : ℕ) (p : ℤ) :
    atIndex (tauThirdRows w m) p = atIndex (w m) (p - 3*m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [atIndex]
  · let hn : NeZero (9*m) := ⟨by omega⟩
    have hmod : ((((ZMod.finEquiv (9*m)).symm (p : ZMod (9*m))).val : ℤ) : ZMod (9*m)) =
        (p : ZMod (9*m)) := by
      rw [finEquiv_symm_val, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [atIndex, dite_eq_right (NeZero.ne (9*m)), tauThirdRows, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    congr 2
    exact congrArg (· - 3 * (m : ZMod (9*m))) (by simpa only [Int.cast_natCast] using hmod)

private theorem wall_tauThird (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (s : ℚ) :
    thirdNumerator τ 0 (FormalNeighborhoods.wall (d := data τ hτ) w s) =
      FormalNeighborhoods.wall (d := data τ hτ) (tauThirdRows w) (s+3) := by
  rw [← wall_eq τ hτ, ← wall_eq τ hτ]
  apply PowerSeries.ext
  intro m
  funext z
  simp only [coeff_thirdNumerator, wall, coeff_mk]
  have hfloor : ⌊(s + (3 : ℚ)) * m⌋ = ⌊s * m⌋ + 3*(m : ℤ) := by
    rw [add_mul]
    simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
      Int.floor_add_intCast (s * (m : ℚ)) (3*(m : ℤ))
  have hActive : ((↑⌊(s + (3 : ℚ)) * m⌋ : ℚ) = (s + 3) * m) ↔
      ((↑⌊s * m⌋ : ℚ) = s * m) := by
    rw [hfloor, add_mul]
    push_cast
    exact add_right_cancel_iff
  by_cases hM : 0 < m ∧ ((↑⌊s * m⌋ : ℚ) = s * m)
  · rw [ite_eq_left hM, ite_eq_left ⟨hM.1, hActive.mpr hM.2⟩, hfloor, atIndex_tauThirdRows,
      add_sub_cancel_right]
    simp only [thirdWeight, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_left_comm _ (atIndex (w m) _), ← Complex.exp_add]
    congr 2
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast hM.1.ne'
    unfold κ
    push_cast
    field_simp
    ring
  · rw [ite_eq_right hM, ite_eq_right (fun hM' ↦ hM ⟨hM'.1, hActive.mp hM'.2⟩), mul_zero]

private theorem slopes_tauThird {τ : ℂ} {hτ : 0 < τ.im} {M : ℕ} {ss : List ℚ}
    (hs : IsSlopeList (data τ hτ) slopeCut M ss) :
    IsSlopeList (data τ hτ) (slopeCut+3) M (ss.map fun s : ℚ ↦ s+3) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [List.pairwise_map]
    exact hs.1.imp (fun hr ↦ add_lt_add_left hr _)
  · have hHit (r : ℚ) : HitsDegree M (r + 3) ↔ HitsDegree M r := by
      constructor
      · rintro ⟨m, hm, hM, p, hp⟩
        refine ⟨m, hm, hM, p-3*m, ?_⟩
        push_cast
        rw [add_mul] at hp
        linarith
      · rintro ⟨m, hm, hM, p, hp⟩
        refine ⟨m, hm, hM, p+3*m, ?_⟩
        push_cast
        rw [add_mul, hp]
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨hl, hu, hM⟩ := (hs.2 r).mp hr
      change (r : ℝ) ≤ slopeCut + 9 at hu
      exact ⟨by push_cast; linarith, by push_cast; linarith, (hHit r).mpr hM⟩
    · rintro ⟨hl, hu, hM⟩
      let r := s - 3
      have hr : r + 3 = s := sub_add_cancel _ _
      have hMr : HitsDegree M (r + 3) := by rwa [hr]
      refine List.mem_map.mpr ⟨r, (hs.2 r).mpr ⟨?_, ?_, (hHit r).mp hMr⟩, hr⟩
      · simp only [r, Rat.cast_sub, Rat.cast_ofNat]; linarith
      · change (s : ℝ) ≤ slopeCut + 3 + 9 at hu
        change (r : ℝ) ≤ slopeCut + 9
        simp only [r, Rat.cast_sub, Rat.cast_ofNat]
        linarith

set_option maxHeartbeats 1000000 in
private theorem thirdNumerator_step {τ : ℂ} {hτ : 0 < τ.im}
    (w : Walls) (ss : List ℚ) (a : ℕ) {U : Series} (eU : Entire U) :
    thirdNumerator τ a (poleStandardStep (d := data τ hτ) w ss a U) =
      poleStandardStep (d := data τ hτ) (tauThirdRows w) (ss.map fun s : ℚ ↦ s+3) a
        (thirdNumerator τ a U) := by
  have hE : Entire (deckNumerator (data τ hτ) a U) := eU.deckNumerator a
  change thirdNumerator τ a (ss.foldr (fun s ↦ poleFlow a (FormalNeighborhoods.wall (d := data τ hτ) w s))
      (deckNumerator (data τ hτ) a U)) =
    (ss.map fun s : ℚ ↦ s+3).foldr
      (fun s ↦ poleFlow a (FormalNeighborhoods.wall (d := data τ hτ) (tauThirdRows w) s))
      (deckNumerator (data τ hτ) a (thirdNumerator τ a U))
  rw [← thirdNumerator_deck (hτ := hτ) a U]
  generalize deckNumerator (data τ hτ) a U = F at hE ⊢
  have hfold (ll : List ℚ) : Entire (ll.foldr (fun s ↦
      poleFlow a (FormalNeighborhoods.wall (d := data τ hτ) w s)) F) := by
    induction ll with
    | nil => exact hE
    | cons s ll ih => exact (entire_wall (d := data τ hτ) w s).poleFlow ih a
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [thirdNumerator_flow τ a (entire_wall (d := data τ hτ) w s) (hfold ss),
      wall_tauThird τ hτ w s, ih]

private theorem tauThird_section_inverse {τ : ℂ} {a : ℕ} (f : Sections τ a) :
    (fun z ↦ (thirdWeight τ a 0 (z-τ/3))⁻¹ * f.val (z-τ/3)) ∈ Sections τ a := by
  obtain ⟨hd, h₁, ht⟩ := TauCeti.mem_thetaSections_iff.mp f.property
  have hShift : Differentiable ℂ (fun z : ℂ ↦ z - τ/3) := by fun_prop
  have hW : ∀ z, thirdWeight τ a 0 z ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hD : Differentiable ℂ (thirdWeight τ a 0) := by unfold thirdWeight; fun_prop
  refine TauCeti.mem_thetaSections_iff.mpr ⟨?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · change Differentiable ℂ ((thirdWeight τ a 0 ∘ (fun z : ℂ ↦ z - τ/3))⁻¹ *
      (f.val ∘ (fun z : ℂ ↦ z - τ/3)))
    exact (hD.comp hShift |>.inv fun z ↦ hW _).mul (hd.comp hShift)
  · rw [add_sub_right_comm, h₁]
    have h : thirdWeight τ a 0 (z - τ/3 + 1) = thirdWeight τ a 0 (z - τ/3) := by
      rw [thirdWeight, thirdWeight, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨3*(a : ℤ), ?_⟩
      push_cast
      unfold κ
      ring
    rw [h]
    ring
  · rw [add_sub_right_comm, ht]
    simp only [thirdWeight, ← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add]
    congr 2
    unfold κ
    push_cast
    ring

private theorem lifts_tauThird {τ : ℂ} {hτ : 0 < τ.im} {w : Walls} (h : Lifts τ w) :
    Lifts τ (tauThirdRows w) := by
  have hl := (lifts_iff_liftsAll τ hτ w).mp h
  apply (lifts_iff_liftsAll τ hτ _).mpr
  intro a
  apply LiftsAt.of_le_cut (ν := slopeCut+3) _ (by linarith)
  intro f
  let f' : Sections τ a := ⟨fun z ↦ (thirdWeight τ a 0 (z-τ/3))⁻¹ * f.val (z-τ/3),
    tauThird_section_inverse f⟩
  obtain ⟨U, hU, hUf⟩ := hl a f'
  refine ⟨thirdNumerator τ a U, ⟨thirdNumerator_entire hU.1, thirdNumerator_periodic hU.2.1,
    fun M ss hs ↦ ?_⟩, ?_⟩
  · rw [hs.eq (slopes_tauThird (slopes_spec τ hτ M)), ← thirdNumerator_step w (slopes M) a hU.1]
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    funext z
    rw [coeff_thirdNumerator, coeff_thirdNumerator,
      PowerSeries.jet_eq_jet_iff.mp (hU.2.2 M (slopes M) (slopes_spec τ hτ M)) j hj]
  · funext z
    rw [coeff_thirdNumerator, hUf]
    change thirdWeight τ a 0 z * ((thirdWeight τ a 0 (z+τ/3-τ/3))⁻¹ * f.val (z+τ/3-τ/3)) = f.val z
    have hz : thirdWeight τ a 0 z ≠ 0 := Complex.exp_ne_zero _
    rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- The lift condition and the seed are preserved by the normal lift of the
translation by one third of the `τ` period. -/
theorem period_of_solves_and_lifts {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {w : Walls} (hw : Solves τ hτ w) (hl : Lifts τ w) (m : ℕ) :
    Periodic (atIndex (w m)) (3*(m : ℤ)) := by
  have hseed : tauThirdRows w 1 = seed := by
    funext j
    simp only [tauThirdRows, hw.1, atIndex, dite_eq_right (by decide : 9*1 ≠ 0), seed]
    rw [finEquiv_symm_val]
    let p : ℤ := (j.val : ℤ)-3
    have hp : (((p : ZMod 9).val : ℕ) : ℤ) = p % 9 := ZMod.val_intCast p
    change (if 3 ∣ (p : ZMod 9).val then (1 : ℂ) else 0) = (if 3 ∣ j.val then 1 else 0)
    have hNat : (3 : ℕ) ∣ (p : ZMod 9).val ↔ (3 : ℕ) ∣ j.val := by
      have hI : (3 : ℤ) ∣ ((p : ZMod 9).val : ℤ) ↔ (3 : ℤ) ∣ (j.val : ℤ) := by
        rw [hp]
        change (3 : ℤ) ∣ ((j.val : ℤ)-3)%9 ↔ (3 : ℤ) ∣ (j.val : ℤ)
        omega
      exact_mod_cast hI
    simp only [hNat]
  have hs : Solves τ hτ (tauThirdRows w) := ⟨hseed, (lifts_iff τ hτ _).mp (lifts_tauThird (hτ := hτ) hl)⟩
  have he := solves_eq_of_brackets_span span hs hw
  intro p
  have h := atIndex_tauThirdRows w m (p+3*m)
  rwa [he, add_sub_cancel_right] at h


/-- Reindex the wall rows under a third of the \(\tau\)-period. -/
def secondThirdRows (w : Walls) : Walls := fun m j ↦ atIndex (w m) ((j.val : ℤ)-3*m)

theorem secondThirdRows_apply (w : Walls) (m : ℕ) (j : Fin (9*m)) :
    secondThirdRows w m j = atIndex (w m) ((j.val : ℤ)-3*m) := rfl

/-- Homogeneous order-three gauge for the \(\tau/3\) translation. -/
def tauThirdGauge (τ : ℂ) (z : ℂ) : ℂ := Complex.exp (κ * (z+τ/6))

theorem tauThirdGauge_periodic (τ : ℂ) : Function.Periodic (tauThirdGauge τ) 1 := by
  intro z
  rw [tauThirdGauge, tauThirdGauge, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by unfold κ; push_cast; ring⟩

theorem poleNumerator_affineNormalPull_tau_third {τ : ℂ} {hτ : 0 < τ.im} {w : Walls} {a : ℕ} {U : Series}
    (hU : IsPoleNumerator (d := data τ hτ) w slopeCut a U) :
    IsPoleNumerator (d := data τ hτ) (secondThirdRows w) (slopeCut+3) a
      (C (tauThirdGauge τ) ^ (3*a) * affineNormalPull (τ/3) ((tauThirdGauge τ)^3)⁻¹ U) := by
  have he : C (tauThirdGauge τ) ^ (3*a) * affineNormalPull (τ/3) ((tauThirdGauge τ)^3)⁻¹ U =
      thirdNumerator τ a U := by
    ext j : 1
    funext z
    simp only [← map_pow, coeff_C_mul, Pi.mul_apply, Pi.pow_apply, affineNormalPull_coeff, Pi.inv_apply,
      coeff_thirdNumerator, tauThirdGauge, thirdWeight, ← Complex.exp_natCast_mul, ← Complex.exp_neg,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he]
  refine ⟨thirdNumerator_entire hU.1, thirdNumerator_periodic hU.2.1, fun M ss hs ↦ ?_⟩
  change PowerSeries.jet (ℂ → ℂ) (M+1)
    (poleStandardStep (d := data τ hτ) (tauThirdRows w) ss a (thirdNumerator τ a U)) = _
  rw [hs.eq (slopes_tauThird (slopes_spec τ hτ M)), ← thirdNumerator_step w (slopes M) a hU.1]
  apply PowerSeries.jet_eq_jet_iff.mpr
  intro j hj
  funext z
  rw [coeff_thirdNumerator, coeff_thirdNumerator,
    PowerSeries.jet_eq_jet_iff.mp (hU.2.2 M (slopes M) (slopes_spec τ hτ M)) j hj]

end DegreeNine
