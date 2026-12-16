module

public import FormalNeighborhoods.Naturality.Marking.Defs
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import FormalNeighborhoods.DegreeNine.Bridge
public import FormalNeighborhoods.DegreeNine.Theta.Inversion
import TauCeti.Analysis.Complex.Sqrt
import FormalNeighborhoods.Analysis.QParam

/-! # The two modular markings of the degree-nine curve -/
@[expose] public section
noncomputable section

namespace DegreeNine

open FormalNeighborhoods

local notation "e" => Function.Periodic.qParam 1

theorem translate_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ+1).im := by simpa using hτ

/-- The integer lattice coordinate change associated to replacing the period `τ` by `τ + 1`. -/
def translateLattice : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun l := (l.1-l.2,l.2)
  invFun l := (l.1+l.2,l.2)
  left_inv l := by simp
  right_inv l := by simp
  map_add' l k := by ext <;> simp; ring

/-- The integer lattice coordinate change associated to replacing the period `τ` by `-1 / τ`. -/
def invertLattice : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun l := (l.2,-l.1)
  invFun l := (-l.2,l.1)
  left_inv l := by simp
  right_inv l := by simp
  map_add' l k := by ext <;> simp [add_comm]

/-- The theta marking for the real period shift uses the half-period shift of the additive coordinate. -/
def translateMarking (τ : ℂ) (hτ : 0 < τ.im) :
    Marking (data τ hτ) (data (τ+1) (translate_im_pos hτ)) where
  degree := rfl
  α := 1
  t := -1/2
  r := 1
  L := translateLattice
  scale := one_ne_zero
  regular := differentiable_const _
  unit := fun _ ↦ one_ne_zero
  base := by
    intro l z
    simp [Data.shift, translateLattice]
    ring
  normal := by
    intro l z
    simp only [Pi.one_apply, mul_one, one_mul, Data.factor]
    rw [TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, Complex.exp_eq_exp_iff_exists_int]
    obtain ⟨j,hj⟩ := Int.even_mul_pred_self l.2
    have hJ : (l.2 : ℂ) * ((l.2 : ℂ)-1) = j+j := by exact_mod_cast hj
    refine ⟨9*j, ?_⟩
    simp only [translateLattice, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    norm_num
    linear_combination 9 * (Real.pi : ℂ) * Complex.I * hJ

theorem J_ne_zero_of_im_pos {τ : ℂ} (hτ : 0 < τ.im) : J τ ≠ 0 := by
  intro he
  have h := Complex.sq_sqrt (-Complex.I*τ)
  change J τ ^ 2 = _ at h
  rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (fun h ↦ hτ.ne' (by simp [h])) h.symm

private theorem level_nine_factor (τ : ℂ) (hτ : 0 < τ.im) (l : ℤ × ℤ) (z : ℂ) :
    (data τ hτ).factor l z = Complex.exp (-κ * 9 * ((l.2 : ℂ)^2 * τ / 2 + l.2 * z)) := by
  rw [Data.factor, TauCeti.thetaFactor_def]
  congr 1
  norm_num [κ]
  ring

/-- The theta marking for inversion with the normal scalar fixed by the seed. -/
def invertMarking (τ : ℂ) (hτ : 0 < τ.im) :
    Marking (data τ hτ) (data (-1/τ) (TauCeti.im_neg_one_div_pos hτ)) where
  degree := rfl
  α := τ⁻¹
  t := 0
  r := fun z ↦ (-(J τ)^3)⁻¹ * Complex.exp (κ * 9 * z^2 / (2*τ))
  L := invertLattice
  scale := inv_ne_zero (fun h ↦ hτ.ne' (by simp [h]))
  regular := by fun_prop
  unit := fun _ ↦ mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (J_ne_zero_of_im_pos hτ))))
    (Complex.exp_ne_zero _)
  base := by
    intro l z
    have hn : τ ≠ 0 := fun h ↦ hτ.ne' (by simp [h])
    simp [Data.shift, invertLattice]
    field_simp
    ring
  normal := by
    intro l z
    have hn : τ ≠ 0 := fun h ↦ hτ.ne' (by simp [h])
    rw [level_nine_factor, level_nine_factor]
    let c := (-(J τ)^3)⁻¹
    let E := κ * 9 * (z + l.1 + l.2*τ)^2 / (2*τ)
    let F := -κ * 9 * ((l.2 : ℂ)^2 * τ / 2 + l.2 * z)
    let G := -κ * 9 * (((-l.1 : ℤ) : ℂ)^2 * (-1/τ) / 2 + ((-l.1 : ℤ) : ℂ) * (τ⁻¹*z))
    let H := κ * 9 * z^2 / (2*τ)
    have h : Complex.exp (E+F) = Complex.exp (G+H) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨9*l.1*l.2, ?_⟩
      dsimp only [E,F,G,H,κ]
      push_cast
      field_simp
      ring
    simp only [Data.shift, add_zero]
    change c * Complex.exp E * Complex.exp F = Complex.exp G * (c * Complex.exp H)
    rw [mul_assoc, ← Complex.exp_add, h, Complex.exp_add]
    ring

/-- The Gaussian-normalized basis transforms diagonally under the real period shift. -/
theorem theta_translate (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) (z : ℂ) :
    (theta (τ+1) (translate_im_pos hτ) i).val (z-1/2) =
      e (phase a i.val : ℂ) * (theta τ hτ i).val z := by
  refine (theta_summand (τ+1) (translate_im_pos hτ) i (z-1/2)).unique
    (((theta_summand τ hτ i z).mul_left (e (phase a i.val : ℂ))).congr_fun fun n ↦ ?_)
  obtain ⟨j,hj⟩ := Int.even_mul_pred_self n
  have hJ : (n : ℂ) * ((n : ℂ)-1) = j+j := by exact_mod_cast hj
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  let l := (i.val : ℂ) + a*n
  let p : ℤ := (i.val : ℤ)*n + a*j
  have he : (τ+1) * l^2 / (2*a) + l*(z-1/2) =
      (phase a i.val : ℂ) + (τ*l^2/(2*a)+l*z) + p := by
    simp only [l, p, phase, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    push_cast
    field_simp
    linear_combination (a : ℂ)^2 * hJ
  change e ((τ+1)*l^2/(2*a) + l*(z-1/2)) = e (phase a i.val : ℂ) * e (τ*l^2/(2*a)+l*z)
  rw [he, Function.Periodic.qParam_one_add _ (p : ℂ), Function.Periodic.qParam_one_intCast,
    mul_one, Function.Periodic.qParam_one_add]

end DegreeNine
