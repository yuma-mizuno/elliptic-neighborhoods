module

public import FormalNeighborhoods.DegreeNine.LiftCriterion
public import FormalNeighborhoods.DegreeNine.Reduction
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Translation in the additive elliptic base

Translating the base acts on Fourier modes by a character. The first
three-torsion translation and its normal pullback force the support on
indices divisible by three.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries Filter Function

/-- Translation of the base coordinate on coefficient functions. -/
def shiftCoeff (s : ℂ) : (ℂ → ℂ) →+* (ℂ → ℂ) where
  toFun f z := f (z+s)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Translation of the base coordinate in every coefficient of a formal series. -/
abbrev shiftSeries (s : ℂ) : Series →+* Series := PowerSeries.map (shiftCoeff s)

theorem coeff_shiftSeries (s : ℂ) (U : Series) (j : ℕ) (z : ℂ) :
    coeff j (shiftSeries s U) z = coeff j U (z+s) := by
  rw [coeff_map]
  rfl

private theorem D_shift (s : ℂ) (U : Series) : D (shiftSeries s U) = shiftSeries s (D U) := by
  ext j : 1
  funext z
  simp only [D, coeff_shiftSeries, coeff_mk]
  rw [show coeff j (shiftSeries s U) = (fun z ↦ coeff j U (z+s)) from funext (coeff_shiftSeries s U j),
    deriv_comp_add_const]

private theorem E_shift (s : ℂ) (U : Series) : E (shiftSeries s U) = shiftSeries s (E U) := by
  ext j : 1
  funext z
  change coeff j (FormalNeighborhoods.euler (shiftSeries s U)) z =
    coeff j (shiftSeries s (FormalNeighborhoods.euler U)) z
  simp only [coeff_shiftSeries, FormalNeighborhoods.coeff_euler,
    Pi.mul_apply, Pi.natCast_apply]

/-- Translation of the base coordinate commutes with the formal wall flow, with both the
Hamiltonian and input translated. -/
theorem flow_shift (s : ℂ) (a : ℕ) (H U : Series) :
    flow a (shiftSeries s H) (shiftSeries s U) = shiftSeries s (flow a H U) := by
  let ad (K P : Series) := E K * D P - D K * (E P - a • P)
  have hcomm : Semiconj (shiftSeries s) (ad H) (ad (shiftSeries s H)) := by
    intro P
    simp only [ad, map_sub, map_mul, map_nsmul, D_shift, E_shift]
  apply PowerSeries.ext
  intro j
  funext z
  simp only [flow, coeff_shiftSeries, coeff_mk, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change coeff i (PowerSeries.exp ℚ) •
      coeff j ((ad (shiftSeries s H))^[i] (shiftSeries s U)) z =
    coeff i (PowerSeries.exp ℚ) • coeff j ((ad H)^[i] U) (z+s)
  rw [← hcomm.iterate_right i U, coeff_shiftSeries]

private def thirdCharacter (p : ℤ) := Complex.exp (-κ * (p : ℂ) / 3)

private theorem thirdCharacter_eq_one_iff (p : ℤ) :
    thirdCharacter p = 1 ↔ (3 : ℤ) ∣ p := by
  have hζ : IsPrimitiveRoot (Function.Periodic.qParam 3 1) 3 := by
    simpa [Function.Periodic.qParam] using Complex.isPrimitiveRoot_exp 3 (by decide)
  have he : thirdCharacter p = Function.Periodic.qParam 3 1 ^ (-p) := by
    rw [TauCeti.Periodic.qParam_zpow, thirdCharacter, κ]
    push_cast
    congr 1
    ring
  rw [he, hζ.zpow_eq_one_iff_dvd, dvd_neg, Nat.cast_ofNat]

private theorem thirdCharacter_add (p q : ℤ) :
    thirdCharacter (p+q) = thirdCharacter p * thirdCharacter q := by
  rw [thirdCharacter, thirdCharacter, thirdCharacter, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Rotate each wall coefficient by the phase of a real third-period shift. -/
def firstThirdRows (w : Walls) : Walls :=
  fun m i ↦ Complex.exp (-κ * (i.val : ℂ) / 3) * w m i

theorem firstThirdRows_apply (w : Walls) (m : ℕ) (i : Fin (9*m)) :
    firstThirdRows w m i = Complex.exp (-κ * (i.val : ℂ) / 3) * w m i := rfl

private theorem atIndex_firstThirdRows (w : Walls) (m : ℕ) (p : ℤ) :
    atIndex (firstThirdRows w m) p = thirdCharacter p * atIndex (w m) p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [atIndex]
  · have hn : (9*m : ℕ) ≠ 0 := by omega
    let : NeZero (9*m) := ⟨hn⟩
    let j := (ZMod.finEquiv (9*m)).symm (p : ZMod (9*m))
    have hmod : (j.val : ℤ) = p % ((9*m : ℕ) : ℤ) := by
      rw [show j.val = (p : ZMod (9*m)).val from finEquiv_symm_val _, ZMod.val_intCast]
    have hdecomp : (j.val : ℤ) + (p / ((9*m : ℕ) : ℤ)) * ((9*m : ℕ) : ℤ) = p := by
      rw [hmod, Int.emod_add_ediv_mul]
    have hphase : thirdCharacter p = thirdCharacter j.val := by
      rw [← hdecomp, thirdCharacter_add]
      rw [show thirdCharacter (p / ((9*m : ℕ) : ℤ) * ((9*m : ℕ) : ℤ)) = 1 from ?_, mul_one]
      rw [thirdCharacter_eq_one_iff]
      refine ⟨(p / ((9*m : ℕ) : ℤ)) * (3*(m : ℤ)), ?_⟩
      push_cast
      ring
    rw [hphase]
    simp only [atIndex, dite_eq_right hn, firstThirdRows]
    rfl

private theorem wall_translate (τ : ℂ) (w : Walls) (s : ℚ) :
    wall τ (firstThirdRows w) s = shiftSeries (1/3) (wall τ w s) := by
  apply PowerSeries.ext
  intro j
  funext z
  simp only [coeff_shiftSeries, wall, coeff_mk]
  split_ifs with h
  · rw [atIndex_firstThirdRows]
    simp only [thirdCharacter, Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    unfold κ
    ring
  · rfl

private theorem thetaFactor_third (τ z : ℂ) (s : ℂ) (hs : s = 1/3 ∨ s = -1/3) :
    TauCeti.thetaFactor 9 τ 0 0 0 1 (z+s) = TauCeti.thetaFactor 9 τ 0 0 0 1 z := by
  rw [TauCeti.thetaFactor_zero_one, TauCeti.thetaFactor_zero_one,
    Complex.exp_eq_exp_iff_exists_int]
  rcases hs with rfl | rfl
  · exact ⟨-3, by push_cast; ring⟩
  · exact ⟨3, by push_cast; ring⟩

private theorem step_translate (τ : ℂ) (w : Walls) (a M : ℕ) (U : Series) :
    step τ (firstThirdRows w) a M (shiftSeries (1/3) U) =
      shiftSeries (1/3) (step τ w a M U) := by
  let deck (P : Series) := PowerSeries.mk fun j z ↦
    let t := TauCeti.thetaFactor 9 τ 0 0 0 1 z
    t ^ j * t⁻¹ ^ a * coeff j P (z + τ)
  have hdeck : deck (shiftSeries (1/3) U) = shiftSeries (1/3) (deck U) := by
    apply PowerSeries.ext
    intro j
    funext z
    simp only [deck, coeff_mk, coeff_shiftSeries]
    rw [thetaFactor_third τ z (1/3) (Or.inl rfl), add_right_comm z τ (1/3)]
  change (slopes M).foldr _ (deck (shiftSeries (1/3) U)) =
    shiftSeries (1/3) ((slopes M).foldr _ (deck U))
  rw [hdeck]
  exact List.foldr_hom (shiftSeries (1/3)) fun s P ↦ by
    rw [wall_translate, flow_shift]

private theorem shift_section (τ : ℂ) {a : ℕ} (f : Sections τ a) (s : ℂ)
    (hs : s = 1/3 ∨ s = -(1/3 : ℂ)) : (fun z ↦ f.val (z+s)) ∈ Sections τ a := by
  obtain ⟨hd, h₁, hτ⟩ := TauCeti.mem_thetaSections_iff.mp f.property
  refine TauCeti.mem_thetaSections_iff.mpr ⟨hd.comp (by fun_prop), fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [add_right_comm z 1 s, h₁]
  · rw [add_right_comm z τ s, hτ]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    rcases hs with rfl | rfl
    · refine ⟨-3*(a : ℤ), ?_⟩
      push_cast
      ring
    · refine ⟨3*(a : ℤ), ?_⟩
      push_cast
      ring

/-- Pullback by the substitution \((z,v)\mapsto(z+t,r(z)v)\). -/
def affineNormalPull (t : ℂ) (r : ℂ → ℂ) : Series →ₐ[ℂ] Series where
  toRingHom := (PowerSeries.rescale r).comp (shiftSeries t)
  commutes' c := by
    change PowerSeries.rescale r (shiftSeries t (algebraMap ℂ Series c)) = algebraMap ℂ Series c
    rw [PowerSeries.algebraMap_apply]
    change PowerSeries.rescale r (shiftSeries t (C fun _ ↦ c)) = C (fun _ ↦ c)
    rw [PowerSeries.map_C]
    change PowerSeries.rescale r (C fun _ ↦ c) = C (fun _ ↦ c)
    exact PowerSeries.rescale_C _ _

theorem affineNormalPull_coeff (t : ℂ) (r : ℂ → ℂ) (U : Series) (j : ℕ) (z : ℂ) :
    coeff j (affineNormalPull t r U) z = r z ^ j * coeff j U (z+t) := by
  change coeff j (PowerSeries.rescale r (shiftSeries t U)) z = _
  rw [coeff_rescale, Pi.mul_apply, Pi.pow_apply, coeff_shiftSeries]

theorem affineNormalPull_X (t : ℂ) (r : ℂ → ℂ) : affineNormalPull t r X = C r * X := by
  change PowerSeries.rescale r (shiftSeries t X) = _
  rw [PowerSeries.map_X, PowerSeries.rescale_X]

private theorem eq_zero_of_thirdCharacter_mul_eq {p : ℤ} {c : ℂ}
    (hp : ¬ (3 : ℤ) ∣ p) (h : thirdCharacter p * c = c) : c = 0 := by
  by_contra hc
  exact hp ((thirdCharacter_eq_one_iff p).mp ((mul_eq_right₀ hc).mp h))

theorem firstThirdRows_support {w : Walls} {m : ℕ} (h : w m = firstThirdRows w m)
    (i : Fin (9*m)) (hi : ¬ 3 ∣ i.val) : w m i = 0 := by
  have he := (congrFun h i).symm
  change thirdCharacter (i.val : ℤ) * w m i = w m i at he
  exact eq_zero_of_thirdCharacter_mul_eq (fun hd ↦ hi (by exact_mod_cast hd)) he

theorem numerator_affineNormalPull_one_third {τ : ℂ} {w : Walls} {a : ℕ} {U : Series}
    (hU : Numerator τ w a U) : Numerator τ (firstThirdRows w) a (affineNormalPull (1/3) 1 U) := by
  have he : affineNormalPull (1/3) 1 U = shiftSeries (1/3) U := by
    ext j : 1
    funext z
    simp only [affineNormalPull_coeff, coeff_shiftSeries, Pi.one_apply, one_pow, one_mul]
  rw [he]
  refine ⟨?_, fun M ↦ ?_⟩
  · intro j
    rw [funext (coeff_shiftSeries (1/3) U j)]
    exact ⟨(hU.1 j).1.comp (by fun_prop), fun z ↦ by
      change coeff j U (z+1+1/3) = coeff j U (z+1/3)
      rw [add_right_comm z 1 (1/3), (hU.1 j).2]⟩
  · rw [InvariantThrough, step_translate]
    apply PowerSeries.jet_eq_jet_iff.mpr
    intro j hj
    simp only [coeff_map, PowerSeries.jet_eq_jet_iff.mp (hU.2 M) j hj]

private theorem lifts_firstThirdRows {τ : ℂ} {w : Walls} (h : Lifts τ w) :
    Lifts τ (firstThirdRows w) := by
  intro a ha f
  let f' : Sections τ a := ⟨fun z ↦ f.val (z-1/3), by
    simpa only [sub_eq_add_neg] using shift_section τ f (-(1/3 : ℂ)) (Or.inr rfl)⟩
  obtain ⟨U, hU, hUf⟩ := h a ha f'
  refine ⟨_, numerator_affineNormalPull_one_third hU, ?_⟩
  funext z
  rw [affineNormalPull_coeff, pow_zero, one_mul, hUf]
  change f.val (z+1/3-1/3) = f.val z
  rw [add_sub_cancel_right]

/-- The periodic extension of the seed is the indicator of the multiples of three. -/
theorem atIndex_seed (p : ℤ) : atIndex seed p = if (3 : ℤ) ∣ p then 1 else 0 := by
  simp only [atIndex, dite_eq_right (by decide : 9*1 ≠ 0), seed, finEquiv_symm_val]
  have he : (3 : ℕ) ∣ (p : ZMod 9).val ↔ (3 : ℤ) ∣ p := by
    rw [← Int.natCast_dvd_natCast, ZMod.val_intCast]
    omega
  simp only [he]

/-- Translation by a third of the real period forces the wall coefficients to vanish off `3ℤ`. -/
theorem support_of_lifts {τ : ℂ} (hτ : 0 < τ.im) {w : Walls} (hw : w 1 = seed)
    (hl : Lifts τ w) (m : ℕ) (p : ℤ) (hp : ¬(3 : ℤ) ∣ p) : atIndex (w m) p = 0 := by
  have hseed : firstThirdRows w 1 = seed := by
    funext j
    simp only [firstThirdRows_apply, hw, seed]
    change thirdCharacter (j.val : ℤ) * (if 3 ∣ j.val then 1 else 0) = _
    split_ifs with hj
    · rw [(thirdCharacter_eq_one_iff _).mpr (by exact_mod_cast hj), one_mul]
    · rw [mul_zero]
  have he := Lifts.eq_of_first hτ (lifts_firstThirdRows hl) hl (hseed.trans hw.symm)
  exact eq_zero_of_thirdCharacter_mul_eq hp ((atIndex_firstThirdRows w m p).symm.trans
    (congrArg (fun v : Walls ↦ atIndex (v m) p) he))

end DegreeNine
