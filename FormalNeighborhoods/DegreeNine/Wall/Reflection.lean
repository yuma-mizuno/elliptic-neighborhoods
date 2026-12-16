module

public import FormalNeighborhoods.DegreeNine.TauThird
public import FormalNeighborhoods.DegreeNine.Theta.BracketSpan
public import FormalNeighborhoods.Polar.Flow.Inverse
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.NumberTheory.Real.Irrational

/-!
# Reflection symmetry of the wall rows

Reflection in the elliptic base reverses the mode index. The wall equations
and their normalized solution inherit the symmetry, so the reduced entries
are even in their residue index.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries Filter Function
open FormalNeighborhoods FormalNeighborhoods.WallConstantTerm

private def reflectCoeff : (ℂ → ℂ) →+* (ℂ → ℂ) where
  toFun f z := f (-z)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private abbrev reflectSeries : Series →+* Series := PowerSeries.map reflectCoeff

private theorem coeff_reflectSeries (U : Series) (j : ℕ) (z : ℂ) :
    coeff j (reflectSeries U) z = coeff j U (-z) := by
  rw [coeff_map]
  rfl

private theorem reflect_entire {U : Series} (eU : Entire U) : Entire (reflectSeries U) := by
  intro j z
  rw [funext (coeff_reflectSeries U j)]
  exact AnalyticAt.comp (f := fun z : ℂ ↦ -z) (eU j (-z)) (by fun_prop)

private theorem reflect_periodic {U : Series} (pU : PeriodicSeries U) :
    PeriodicSeries (reflectSeries U) := by
  intro j z
  rw [coeff_reflectSeries, coeff_reflectSeries, show -(z+1) = -z-1 by ring]
  exact (pU j).sub_eq (-z)

private theorem reflect_ad (a : ℕ) (H U : Series) :
    reflectSeries (ad poleDerivative a H U) =
      ad poleDerivative a (-reflectSeries H) (reflectSeries U) := by
  have hd (V : Series) (j : ℕ) (z : ℂ) :
      poleDerivative (coeff j (reflectSeries V)) z = -poleDerivative (coeff j V) (-z) := by
    rw [poleDerivative, funext (coeff_reflectSeries V j), deriv_comp_neg, neg_div, poleDerivative]
  rw [ad_neg_left]
  apply PowerSeries.ext
  intro j
  funext z
  rw [coeff_reflectSeries, coeff_ad_apply, map_neg, Pi.neg_apply, coeff_ad_apply]
  simp only [← Finset.sum_neg_distrib, coeff_reflectSeries, hd]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private theorem reflect_flow (a : ℕ) (H U : Series) :
    reflectSeries (poleFlow a H U) = poleFlow a (-reflectSeries H) (reflectSeries U) := by
  have h : Semiconj reflectSeries (ad poleDerivative a H)
      (ad poleDerivative a (-reflectSeries H)) := reflect_ad a H
  apply PowerSeries.ext
  intro j
  funext z
  change coeff j (reflectSeries (FormalNeighborhoods.flow poleDerivative a H U)) z = _
  rw [coeff_reflectSeries]
  change _ = coeff j (FormalNeighborhoods.flow poleDerivative a (-reflectSeries H) (reflectSeries U)) z
  simp only [coeff_flow, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← h.iterate_right i U, coeff_reflectSeries]

private def reflectRows (w : Walls) : Walls := fun m j ↦ atIndex (w m) (-(j.val : ℤ))

private theorem atIndex_reflectRows (w : Walls) (m : ℕ) (p : ℤ) :
    atIndex (reflectRows w m) p = atIndex (w m) (-p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [atIndex]
  · let hn : NeZero (9*m) := ⟨by omega⟩
    simp only [atIndex, dite_eq_right (NeZero.ne (9*m)), reflectRows, Int.cast_neg, Int.cast_natCast]
    rw [finEquiv_symm_val, ZMod.natCast_zmod_val]

private theorem reflect_wall (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (s : ℚ) :
    reflectSeries (FormalNeighborhoods.wall (d := data τ hτ) w s) =
      FormalNeighborhoods.wall (d := data τ hτ) (reflectRows w) (-s) := by
  rw [← wall_eq τ hτ, ← wall_eq τ hτ]
  apply PowerSeries.ext
  intro m
  funext z
  simp only [coeff_reflectSeries, wall, coeff_mk, neg_mul]
  have hNeg (r : ℚ) (hr : (↑⌊r⌋ : ℚ) = r) : ⌊-r⌋ = -⌊r⌋ := by
    rw [show -r = ((-⌊r⌋ : ℤ) : ℚ) by rw [Int.cast_neg, hr], Int.floor_intCast]
  by_cases hm : 0 < m ∧ ((↑⌊s*m⌋ : ℚ) = s*m)
  · have hn : (↑⌊-(s*m)⌋ : ℚ) = -(s*m) := by
      rw [hNeg _ hm.2, Int.cast_neg, hm.2]
    rw [ite_eq_left hm, ite_eq_left ⟨hm.1, hn⟩, hNeg _ hm.2, atIndex_reflectRows, neg_neg]
    congr 2
    push_cast
    ring
  · have hn : ¬(0 < m ∧ ((↑⌊-(s*m)⌋ : ℚ) = -(s*m))) := by
      rintro ⟨hm', h⟩
      apply hm
      refine ⟨hm', ?_⟩
      have hh := hNeg _ h
      rw [neg_neg] at hh
      rw [hh, Int.cast_neg, h, neg_neg]
    rw [ite_eq_right hm, ite_eq_right hn]

private theorem deck_reflect_deck {τ : ℂ} {hτ : 0 < τ.im} (a : ℕ) (U : Series) :
    deckNumerator (data τ hτ) a (reflectSeries (deckNumerator (data τ hτ) a U)) = reflectSeries U := by
  apply PowerSeries.ext
  intro j
  funext z
  simp only [deckNumerator, coeff_mk, coeff_reflectSeries]
  have hfactor : (data τ hτ).factor (0, 1) z * (data τ hτ).factor (0, 1) (-(z+τ)) = 1 := by
    simp only [Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_add]
    rw [← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hz : -(z+τ)+τ = -z := by ring
  rw [hz, show ∀ (T S x : ℂ), T^j*T⁻¹^a*(S^j*S⁻¹^a*x) =
      (T*S)^j*((T*S)⁻¹)^a*x by intros; simp only [mul_pow, mul_inv_rev]; ring, hfactor]
  simp

private theorem reflect_section {τ : ℂ} {a : ℕ} (f : Sections τ a) :
    (fun z ↦ f.val (-z)) ∈ Sections τ a := by
  obtain ⟨hd, h₁, ht⟩ := TauCeti.mem_thetaSections_iff.mp f.property
  have h1 : Periodic f.val 1 := by simpa using h₁
  refine TauCeti.mem_thetaSections_iff.mpr ⟨hd.comp (by fun_prop), fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [show -(z+1) = -z-1 by ring]
    have he : Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [he, one_mul]
    exact h1.sub_eq (-z)
  · have hw : -(z+τ)+τ = -z := by ring
    have h := ht (-(z+τ))
    rw [hw] at h
    rw [h, ← mul_assoc, ← Complex.exp_add]
    conv_lhs => rw [← one_mul (f.val _), ← Complex.exp_zero]
    congr 2
    push_cast
    ring

private theorem reflect_deck_coeff_zero {τ : ℂ} {hτ : 0 < τ.im} {a : ℕ} {U : Series}
    (f : Sections τ a) (hU : coeff 0 U = (fun z ↦ f.val (-z))) :
    coeff 0 (reflectSeries (deckNumerator (data τ hτ) a U)) = f.val := by
  funext z
  simp only [coeff_reflectSeries, deckNumerator, coeff_mk, hU, pow_zero, one_mul]
  obtain ⟨_, _, ht⟩ := TauCeti.mem_thetaSections_iff.mp f.property
  have hz : -(-z+τ)+τ = z := by ring
  have hg := ht (-(-z+τ))
  rw [hz] at hg
  rw [hg]
  simp only [Data.factor, TauCeti.thetaFactor_zero_one, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
  congr 2
  push_cast
  ring

private def reflectionSourceCut : ℝ := ((-9/2 : ℚ) : ℝ) - Real.sqrt 2

private theorem reflectionSourceCut_le : reflectionSourceCut ≤ slopeCut := by
  have h := Real.sqrt_nonneg 2
  unfold reflectionSourceCut slopeCut
  push_cast
  linarith

private theorem slopeCut_le_reflectionTarget : slopeCut ≤ -reflectionSourceCut-9 := by
  have h := Real.sqrt_nonneg 2
  unfold reflectionSourceCut slopeCut
  push_cast
  linarith

private theorem reflectionSourceCut_irrational : Irrational reflectionSourceCut :=
  irrational_sqrt_two.ratCast_sub _

private theorem slopes_reflect {τ : ℂ} {hτ : 0 < τ.im} {M : ℕ} {ss : List ℚ}
    (hs : IsSlopeList (data τ hτ) reflectionSourceCut M ss) :
    IsSlopeList (data τ hτ) (-reflectionSourceCut-9) M (ss.reverse.map fun s : ℚ ↦ -s) := by
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact hs.1.imp (fun hr ↦ neg_lt_neg hr)
  · have hHit (r : ℚ) : HitsDegree M (-r) ↔ HitsDegree M r := by
      constructor <;> rintro ⟨m, hm, hM, p, hp⟩ <;> refine ⟨m, hm, hM, -p, ?_⟩
      · rw [neg_mul] at hp
        rw [Int.cast_neg]
        linarith
      · rw [Int.cast_neg, neg_mul, hp]
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨hl, hu, hM⟩ := (hs.2 r).mp (List.mem_reverse.mp hr)
      change (r : ℝ) ≤ reflectionSourceCut+9 at hu
      have hne : (r : ℝ) ≠ reflectionSourceCut+9 := by
        intro he
        apply reflectionSourceCut_irrational
        exact ⟨r-9, by push_cast; linarith⟩
      refine ⟨?_, ?_, (hHit r).mpr hM⟩
      · push_cast
        linarith [lt_of_le_of_ne hu hne]
      · push_cast
        change -(r : ℝ) ≤ -reflectionSourceCut-9+9
        linarith
    · rintro ⟨hl, hu, hM⟩
      change (s : ℝ) ≤ -reflectionSourceCut-9+9 at hu
      have hne : (s : ℝ) ≠ -reflectionSourceCut := by
        intro he
        apply reflectionSourceCut_irrational
        exact ⟨-s, by push_cast; linarith⟩
      refine List.mem_map.mpr ⟨-s, List.mem_reverse.mpr ((hs.2 _).mpr ⟨?_, ?_, (hHit s).mpr hM⟩),
        neg_neg _⟩
      · push_cast
        linarith [lt_of_le_of_ne (by linarith : (s : ℝ) ≤ -reflectionSourceCut) hne]
      · change ((-s : ℚ) : ℝ) ≤ reflectionSourceCut+9
        push_cast
        linarith

private abbrev foldWalls {d : Data} (h : FormalNeighborhoods.Walls d) (a : ℕ)
    (ss : List ℚ) (U : Series) :=
  ss.foldr (fun s : ℚ ↦ poleFlow a (FormalNeighborhoods.wall h s)) U

private abbrev foldInverseWalls {d : Data} (h : FormalNeighborhoods.Walls d) (a : ℕ)
    (ss : List ℚ) (U : Series) :=
  ss.foldr (fun s : ℚ ↦ poleFlow a (-FormalNeighborhoods.wall h s)) U

private theorem foldInverse_entire {d : Data} (h : FormalNeighborhoods.Walls d) (a : ℕ)
    (ss : List ℚ) {U : Series} (eU : Entire U) : Entire (foldInverseWalls h a ss U) := by
  induction ss with
  | nil => exact eU
  | cons s ss ih =>
    have eB : Entire (-FormalNeighborhoods.wall h s) := fun j z ↦ by
      rw [map_neg]
      exact (entire_wall h s j z).neg
    exact eB.poleFlow ih a

private theorem foldWalls_reflect (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (a : ℕ) (ss : List ℚ)
    (U : Series) : reflectSeries (foldWalls (d := data τ hτ) w a ss U) =
      foldInverseWalls (d := data τ hτ) (reflectRows w) a (ss.map fun s : ℚ ↦ -s) (reflectSeries U) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.foldr_cons, List.map_cons]
    rw [reflect_flow, reflect_wall τ hτ w s, ih]

private theorem foldWalls_inverse {d : Data} (h : FormalNeighborhoods.Walls d) (a : ℕ)
    (ss : List ℚ) {U : Series} (eU : Entire U) :
    foldWalls h a ss.reverse (foldInverseWalls h a ss U) = U := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [poleFlow_inverse a (entire_wall h s) (foldInverse_entire h a ss eU) (coeff_wall_zero h s)]
    exact ih

set_option maxHeartbeats 1000000 in
private theorem reflect_numerator {τ : ℂ} {hτ : 0 < τ.im} {w : Walls} {a : ℕ} {U : Series}
    (hU : IsPoleNumerator (d := data τ hτ) w reflectionSourceCut a U) :
    IsPoleNumerator (d := data τ hτ) (reflectRows w) (-reflectionSourceCut-9) a
      (reflectSeries (deckNumerator (data τ hτ) a U)) := by
  refine ⟨reflect_entire (hU.1.deckNumerator a), reflect_periodic ?_, fun M tt ht ↦ ?_⟩
  · exact hU.2.1.poleStandardStep (d := data τ hτ) w [] a
  · obtain ⟨ss, hs⟩ := exists_isSlopeList (data τ hτ) reflectionSourceCut M
    have ht' := slopes_reflect hs
    rw [ht.eq ht']
    let rr := ss.map (fun s : ℚ ↦ -s)
    have hrr : ss.reverse.map (fun s : ℚ ↦ -s) = rr.reverse := List.map_reverse
    rw [hrr]
    let V := reflectSeries (deckNumerator (data τ hτ) a U)
    change PowerSeries.jet (ℂ → ℂ) (M+1) (foldWalls (d := data τ hτ) (reflectRows w) a rr.reverse
      (deckNumerator (data τ hτ) a V)) = PowerSeries.jet (ℂ → ℂ) (M+1) V
    have he := PowerSeries.jet_eq_jet_iff.mp (hU.2.2 M ss hs)
    have hFold : AgreeBelow (M+1) (foldInverseWalls (d := data τ hτ) (reflectRows w) a rr V)
        (reflectSeries U) := by
      change AgreeBelow (M+1) (foldInverseWalls (d := data τ hτ) (reflectRows w) a rr
        (reflectSeries (deckNumerator (data τ hτ) a U))) (reflectSeries U)
      rw [← foldWalls_reflect τ hτ w a ss]
      intro j hj
      simp only [coeff_map]
      exact congrArg reflectCoeff (he j hj)
    have hInv := foldr_flow_agree poleDerivative a (M+1) hFold
      (FormalNeighborhoods.wall (d := data τ hτ) (reflectRows w))
      (FormalNeighborhoods.wall (d := data τ hτ) (reflectRows w)) (fun _ _ _ ↦ rfl) rr.reverse
    change AgreeBelow (M+1) (foldWalls (d := data τ hτ) (reflectRows w) a rr.reverse
      (foldInverseWalls (d := data τ hτ) (reflectRows w) a rr V))
      (foldWalls (d := data τ hτ) (reflectRows w) a rr.reverse (reflectSeries U)) at hInv
    rw [foldWalls_inverse _ a rr (reflect_entire (hU.1.deckNumerator a))] at hInv
    rw [deck_reflect_deck]
    exact PowerSeries.jet_eq_jet_iff.mpr (fun j hj ↦ (hInv j hj).symm)

private theorem lifts_reflect {τ : ℂ} {hτ : 0 < τ.im} {w : Walls} (h : Lifts τ w) :
    Lifts τ (reflectRows w) := by
  have hl := (lifts_iff_liftsAll τ hτ w).mp h
  apply (lifts_iff_liftsAll τ hτ _).mpr
  intro a
  apply LiftsAt.of_le_cut (ν := -reflectionSourceCut-9) _ slopeCut_le_reflectionTarget
  intro f
  let f' : Sections τ a := ⟨fun z ↦ f.val (-z), reflect_section f⟩
  obtain ⟨U, hU, hUf⟩ := (hl a).of_le_cut reflectionSourceCut_le f'
  exact ⟨reflectSeries (deckNumerator (data τ hτ) a U), reflect_numerator hU, reflect_deck_coeff_zero f hUf⟩

/-- Inversion on the elliptic curve reflects the order of the slopes and
replaces each wall flow by its inverse. -/
theorem even_of_solves_and_lifts {τ : ℂ} {hτ : 0 < τ.im} (span : BracketsSpan τ)
    {w : Walls} (hw : Solves τ hτ w) (hl : Lifts τ w) (m : ℕ) :
    Function.Even (atIndex (w m)) := by
  have hseed : reflectRows w 1 = seed := by
    funext j
    simp only [reflectRows, hw.1, atIndex, dite_eq_right (by decide : 9*1 ≠ 0), seed]
    rw [finEquiv_symm_val]
    let p : ℤ := -(j.val : ℤ)
    have hp : (((p : ZMod 9).val : ℕ) : ℤ) = p % 9 := ZMod.val_intCast p
    change (if 3 ∣ (p : ZMod 9).val then (1 : ℂ) else 0) = (if 3 ∣ j.val then 1 else 0)
    have hNat : (3 : ℕ) ∣ (p : ZMod 9).val ↔ (3 : ℕ) ∣ j.val := by
      have hI : (3 : ℤ) ∣ ((p : ZMod 9).val : ℤ) ↔ (3 : ℤ) ∣ (j.val : ℤ) := by
        rw [hp]
        change (3 : ℤ) ∣ (-(j.val : ℤ))%9 ↔ (3 : ℤ) ∣ (j.val : ℤ)
        omega
      exact_mod_cast hI
    simp only [hNat]
  have hs : Solves τ hτ (reflectRows w) := ⟨hseed, (lifts_iff τ hτ _).mp (lifts_reflect (hτ := hτ) hl)⟩
  have he := solves_eq_of_brackets_span span hs hw
  intro j
  simpa only [he] using (atIndex_reflectRows w m j).symm

/-- The degree-nine reduction follows from the lift condition of the
reconstructed walls and the spanning property of the obstruction tests. -/
theorem reduction_of_walls_lifts (τ : ℂ) (hτ : 0 < τ.im) (span : BracketsSpan τ)
    (hw : Solves τ hτ (walls τ)) (hl : Lifts τ (walls τ)) (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
      atIndex (g τ m) (-p) = atIndex (g τ m) p :=
  reduction_of_full_symmetries τ m (support_of_solves_and_lifts span hw hl m)
    (period_of_solves_and_lifts span hw hl m) (even_of_solves_and_lifts span hw hl m) p

/-- The plane cubic model forces the support, translation and reflection symmetries of the
degree-nine walls. -/
theorem reduction_of_plane_cubic (τ : ℂ) (hτ : 0 < τ.im) (cubic : PlaneCubic τ hτ)
    (m : ℕ) (p : ℤ) :
    atIndex (walls τ m) p = (if 3 ∣ p then atIndex (g τ m) (p/3) else 0) ∧
      atIndex (g τ m) (-p) = atIndex (g τ m) p := by
  have h := reconstruction_of_brackets_span_lifts_iff_plane_cubic (bracketsSpan τ hτ)
    (lifts_iff τ hτ) cubic
  exact reduction_of_walls_lifts τ hτ (bracketsSpan τ hτ) h.1 h.2.1 m p

end DegreeNine
