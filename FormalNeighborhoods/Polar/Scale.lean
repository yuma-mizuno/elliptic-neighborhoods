module

public import FormalNeighborhoods.Polar.Coefficients
public import FormalNeighborhoods.Completion.Weight
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Dilation in the transverse coordinate

Transverse dilation scales wall coefficients by their weights and transports pole
numerators for the corresponding wall actions.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
variable {d : Data} {μ : ℝ} {m : ℕ}
open PowerSeries WallConstantTerm
variable (c : ℂ)

/-- The algebra endomorphism that sends the transverse variable to `c` times that variable. -/
def dilate : Series →ₐ[ℂ] Series where
  toRingHom := PowerSeries.rescale (fun _ ↦ c)
  commutes' a := by
    rw [PowerSeries.algebraMap_apply]
    exact PowerSeries.rescale_C _ _

theorem coeff_dilate (F : Series) (m : ℕ) :
    coeff m (dilate c F) = (fun _ ↦ c) ^ m * coeff m F :=
  coeff_rescale _ _ _

@[simp] theorem coeff_zero_dilate (F : Series) : coeff 0 (dilate c F) = coeff 0 F := by
  rw [coeff_dilate, pow_zero, one_mul]

theorem dilate_X : dilate c X = algebraMap ℂ Series c * X := by
  rw [PowerSeries.algebraMap_apply]
  exact PowerSeries.rescale_X (fun _ ↦ c)

theorem dilate_dilate (b : ℂ) (F : Series) : dilate b (dilate c F) = dilate (c*b) F :=
  rescale_rescale F _ _

@[simp] theorem dilate_one (F : Series) : dilate 1 F = F := by
  change rescale (1 : ℂ → ℂ) F = F
  rw [rescale_one]
  rfl

theorem dilate_injective (hc : c ≠ 0) : Function.Injective (dilate c) := by
  intro F G h
  simpa only [dilate_dilate, mul_inv_cancel₀ hc, dilate_one] using congrArg (dilate c⁻¹) h

theorem dilate_regular {F : Series} (h : Entire F ∧ PeriodicSeries F) :
    Entire (dilate c F) ∧ PeriodicSeries (dilate c F) := by
  constructor
  · intro j z
    rw [coeff_dilate]
    exact analyticAt_const.mul (h.1 j z)
  · intro j
    rw [coeff_dilate]
    exact (h.2 j).smul (c ^ j)

theorem dilate_wall (h : Walls d) (s : ℚ) :
    dilate c (wall h s) = wall (Walls.scale c h) s := by
  ext m z
  rw [coeff_dilate, Pi.mul_apply, Pi.pow_apply]
  simp only [wall,coeff_mk,Walls.entry,Walls.scale]
  split_ifs <;> simp [mul_assoc]

theorem dilate_euler (F : Series) : dilate c (euler F) = euler (dilate c F) := by
  ext m
  rw [coeff_dilate, coeff_euler, coeff_euler, coeff_dilate, mul_left_comm]

theorem dilate_d (F : Series) :
    dilate c (liftCoeff poleDerivative F) = liftCoeff poleDerivative (dilate c F) := by
  ext m z
  rw [coeff_dilate, Pi.mul_apply, Pi.pow_apply, liftCoeff, liftCoeff, coeff_mk, coeff_mk,
    coeff_dilate, poleDerivative, poleDerivative, Pi.mul_def,
    Pi.pow_def, deriv_const_mul_field, mul_div_assoc]

theorem dilate_ad (a : ℕ) (B F : Series) :
    dilate c (ad poleDerivative a B F) =
      ad poleDerivative a (dilate c B) (dilate c F) := by
  simp only [ad,map_sub,map_mul,map_nsmul,dilate_d,dilate_euler]

theorem dilate_flow (a : ℕ) (B F : Series) :
    dilate c (poleFlow a B F) = poleFlow a (dilate c B) (dilate c F) := by
  have he : Function.Semiconj (dilate c) (ad poleDerivative a B) (ad poleDerivative a (dilate c B)) :=
    dilate_ad c a B
  change dilate c (flow poleDerivative a B F) = flow poleDerivative a _ _
  apply PowerSeries.ext
  intro m
  rw [coeff_dilate,coeff_flow,coeff_flow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [← he.iterate_right i F,coeff_dilate,mul_smul_comm]

theorem dilate_step (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) :
    dilate c (poleStandardStep h ss a F) =
      poleStandardStep (Walls.scale c h) ss a (dilate c F) := by
  induction ss with
  | nil =>
    change dilate c (deckNumerator d a F) = deckNumerator d a (dilate c F)
    ext j z
    rw [coeff_dilate, Pi.mul_apply, coeff_mk, coeff_mk, coeff_dilate, Pi.mul_apply,
      Pi.pow_apply, Pi.pow_apply, mul_left_comm]
  | cons s ss ih => rw [poleStandardStep_cons,poleStandardStep_cons,dilate_flow,ih,dilate_wall]

theorem dilate_pole {h : Walls d} {F : Series} (hf : IsPoleNumerator h μ m F) :
    IsPoleNumerator (Walls.scale c h) μ m (dilate c F) := by
  obtain ⟨hEntire,hPeriodic⟩ := dilate_regular c ⟨hf.1,hf.2.1⟩
  refine ⟨hEntire,hPeriodic,fun M ss hs ↦ ?_⟩
  have he := hf.2.2 M ss hs
  rw [EqBelow,jet_eq_jet_iff] at he ⊢
  intro j hj
  rw [← dilate_step,coeff_dilate,coeff_dilate,he j hj]

end FormalNeighborhoods
