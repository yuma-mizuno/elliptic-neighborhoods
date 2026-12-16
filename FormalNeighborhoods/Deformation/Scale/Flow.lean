module

public import FormalNeighborhoods.Deformation.Input
public import FormalNeighborhoods.Completion.Weight

/-!
# Dilation of wall flows and pole numerators

Transverse dilation scales the wall coefficients by their weights and intertwines the resulting wall actions. It therefore takes pole numerators to pole numerators for the dilated wall sequence.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Deformation
open MvPolynomial
variable {d : Data} {μ : ℝ} {m n : ℕ} {r k : ℕ}
open PowerSeries WallConstantTerm
variable (c : ℂ)

/-- The ring endomorphism that sends the transverse variable to `c` times that variable. -/
def dilate : Series →+* Series := PowerSeries.rescale (fun _ ↦ c)

theorem coeff_dilate (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (dilate c F) z = c^m * coeff m F z := by
  simp [dilate,coeff_rescale]

theorem dilate_wall (h : Walls d) (s : ℚ) :
    dilate c (wall h s) = wall (Walls.scale c h) s := by
  ext m z
  rw [coeff_dilate]
  simp only [wall,coeff_mk,Walls.entry,Walls.scale]
  split_ifs <;> simp [mul_assoc]

theorem dilate_euler (F : Series) : dilate c (euler F) = euler (dilate c F) := by
  ext m
  rw [dilate,coeff_rescale,coeff_euler,coeff_euler,coeff_rescale,mul_left_comm]

theorem dilate_d (F : Series) :
    dilate c (liftCoeff poleDerivative F) = liftCoeff poleDerivative (dilate c F) := by
  ext m z
  rw [coeff_dilate,liftCoeff,liftCoeff,coeff_mk,coeff_mk]
  have h : coeff m (dilate c F) = fun t ↦ c^m * coeff m F t := funext (coeff_dilate c F m)
  rw [h,poleDerivative,poleDerivative,deriv_const_mul_field,mul_div_assoc]

theorem dilate_ad (a : ℕ) (B F : Series) :
    dilate c (ad poleDerivative a B F) =
      ad poleDerivative a (dilate c B) (dilate c F) := by
  simp only [ad,map_sub,map_mul,map_nsmul,dilate_d,dilate_euler]

theorem dilate_flow (a : ℕ) (B F : Series) :
    dilate c (poleFlow a B F) = poleFlow a (dilate c B) (dilate c F) := by
  have he (i : ℕ) : dilate c ((ad poleDerivative a B)^[i] F) =
      (ad poleDerivative a (dilate c B))^[i] (dilate c F) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',dilate_ad,ih,Function.iterate_succ_apply']
  change dilate c (flow poleDerivative a B F) = flow poleDerivative a _ _
  apply PowerSeries.ext
  intro m
  rw [dilate,coeff_rescale,coeff_flow,coeff_flow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [← he,dilate,coeff_rescale,mul_smul_comm]

theorem dilate_step (h : Walls d) (ss : List ℚ) (a : ℕ) (F : Series) :
    dilate c (poleStandardStep h ss a F) =
      poleStandardStep (Walls.scale c h) ss a (dilate c F) := by
  induction ss with
  | nil =>
    change dilate c (deckNumerator d a F) = deckNumerator d a (dilate c F)
    ext j z
    rw [coeff_dilate,coeff_mk,coeff_mk,coeff_dilate,mul_left_comm]
  | cons s ss ih => rw [poleStandardStep_cons,poleStandardStep_cons,dilate_flow,ih,dilate_wall]

theorem dilate_pole {h : Walls d} {F : Series} (hf : IsPoleNumerator h μ m F) :
    IsPoleNumerator (Walls.scale c h) μ m (dilate c F) := by
  refine ⟨?_,?_,fun M ss hs ↦ ?_⟩
  · intro j z
    rw [show coeff j (dilate c F) = fun u ↦ c^j * coeff j F u from funext (coeff_dilate c F j)]
    exact analyticAt_const.mul (hf.1 j z)
  · intro j z
    rw [coeff_dilate,coeff_dilate,hf.2.1 j z]
  · have he := hf.2.2 M ss hs
    rw [EqBelow,jet_eq_jet_iff] at he ⊢
    intro j hj
    rw [← dilate_step,dilate,coeff_rescale,coeff_rescale,he j hj]

end FormalNeighborhoods.Deformation
