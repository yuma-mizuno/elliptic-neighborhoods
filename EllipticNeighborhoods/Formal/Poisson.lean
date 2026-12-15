module

public import EllipticNeighborhoods.Formal.Order
public import EllipticNeighborhoods.Walls.Standard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Derivation.Basic

/-! The two commuting derivations on series with entire coefficient functions. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries

/-- The coefficient functions are entire on the covering plane. -/
@[expose] def Entire (F : Series) : Prop :=
  ∀ j z, AnalyticAt ℂ (coeff j F) z

theorem Entire.zero : Entire 0 := by
  intro j z
  rw [map_zero]
  exact analyticAt_const

theorem Entire.add {F G : Series} (hF : Entire F) (hG : Entire G) : Entire (F + G) := by
  intro j z
  rw [map_add]
  exact (hF j z).add (hG j z)

theorem Entire.neg {F : Series} (hF : Entire F) : Entire (-F) := by
  intro j z
  rw [map_neg]
  exact (hF j z).neg

theorem Entire.mul {F G : Series} (hF : Entire F) (hG : Entire G) : Entire (F * G) := by
  intro j z
  rw [coeff_mul]
  exact Finset.analyticAt_sum _ fun p _ ↦ (hF p.1 z).mul (hG p.2 z)

theorem Entire.scalar (r : ℂ) : Entire (algebraMap ℂ Series r) := by
  intro j z
  rw [PowerSeries.algebraMap_apply, coeff_C]
  split_ifs <;> exact analyticAt_const

@[expose] def entireSeries : Subalgebra ℂ Series where
  carrier := {F | Entire F}
  zero_mem' := Entire.zero
  one_mem' := map_one (algebraMap ℂ Series) ▸ Entire.scalar 1
  add_mem' := Entire.add
  mul_mem' := Entire.mul
  algebraMap_mem' := Entire.scalar

theorem coeff_dz (F : Series) (j : ℕ) : coeff j (dz F) = deriv (coeff j F) :=
  coeff_mk _ _

theorem Entire.dz {F : Series} (hF : Entire F) : Entire (dz F) := by
  intro j z
  rw [coeff_dz]
  exact (hF j z).deriv

theorem Entire.euler {F : Series} (hF : Entire F) : Entire (euler F) := by
  intro j z
  rw [coeff_euler]
  exact analyticAt_const.mul (hF j z)

theorem euler_mul (F G : Series) : euler (F * G) = euler F * G + F * euler G := by
  unfold euler
  rw [X_mul_derivative_mul]

theorem dz_mul {F G : Series} (hF : Entire F) (hG : Entire G) :
    dz (F * G) = dz F * G + F * dz G := by
  ext j z
  simp only [coeff_dz, coeff_mul, map_add, Pi.add_apply, Finset.sum_apply]
  have hdf i : DifferentiableAt ℂ (coeff i F) z := (hF i z).differentiableAt
  have hdg i : DifferentiableAt ℂ (coeff i G) z := (hG i z).differentiableAt
  rw [deriv_sum (fun p _ ↦ (hdf p.1).mul (hdg p.2)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ deriv_mul (hdf p.1) (hdg p.2)

theorem euler_dz (F : Series) : euler (dz F) = dz (euler F) := by
  ext j z
  rw [coeff_euler, coeff_dz, coeff_dz, coeff_euler]
  exact (deriv_const_mul_field (v := coeff j F) (j : ℂ)).symm

private theorem euler_add (F G : Series) : euler (F + G) = euler F + euler G := by
  ext j z
  simp only [coeff_euler, map_add, Pi.mul_apply, Pi.add_apply, mul_add]

private theorem euler_scalar (r : ℂ) : euler (algebraMap ℂ Series r) = 0 := by
  ext j z
  rw [coeff_euler, PowerSeries.algebraMap_apply, coeff_C]
  split_ifs with h
  · subst j
    simp
  · simp

private theorem dz_add {F G : Series} (hF : Entire F) (hG : Entire G) :
    dz (F + G) = dz F + dz G := by
  ext j z
  simp only [coeff_dz, map_add, Pi.add_apply]
  exact deriv_add (hF j z).differentiableAt (hG j z).differentiableAt

private theorem dz_scalar (r : ℂ) : dz (algebraMap ℂ Series r) = 0 := by
  ext j z
  rw [coeff_dz, PowerSeries.algebraMap_apply, coeff_C]
  split_ifs <;> exact deriv_const _ _

def eulerDerivation : Derivation ℂ entireSeries entireSeries where
  toFun F := ⟨euler F.val, F.property.euler⟩
  map_add' F G := Subtype.ext (euler_add F.val G.val)
  map_smul' r F := Subtype.ext (by
    change euler (r • F.val) = r • euler F.val
    rw [Algebra.smul_def, Algebra.smul_def, euler_mul, euler_scalar, zero_mul, zero_add])
  map_one_eq_zero' := Subtype.ext (by
    change euler 1 = 0
    simpa only [map_one] using euler_scalar 1)
  leibniz' F G := Subtype.ext (by
    change euler (F.val * G.val) = F.val * euler G.val + G.val * euler F.val
    rw [euler_mul, mul_comm G.val, add_comm])

def dzDerivation : Derivation ℂ entireSeries entireSeries where
  toFun F := ⟨dz F.val, F.property.dz⟩
  map_add' F G := Subtype.ext (dz_add F.property G.property)
  map_smul' r F := Subtype.ext (by
    change dz (r • F.val) = r • dz F.val
    rw [Algebra.smul_def, Algebra.smul_def, dz_mul (Entire.scalar r) F.property, dz_scalar,
      zero_mul, zero_add])
  map_one_eq_zero' := Subtype.ext (by
    change dz 1 = 0
    simpa only [map_one] using dz_scalar 1)
  leibniz' F G := Subtype.ext (by
    change dz (F.val * G.val) = F.val * dz G.val + G.val * dz F.val
    rw [dz_mul F.property G.property, mul_comm G.val, add_comm])

theorem eulerDerivation_dzDerivation (F : entireSeries) :
    eulerDerivation (dzDerivation F) = dzDerivation (eulerDerivation F) :=
  Subtype.ext (euler_dz F.val)

theorem coe_eulerDerivation (F : entireSeries) : (eulerDerivation F).val = euler F.val := by
  unfold eulerDerivation
  rfl

theorem coe_dzDerivation (F : entireSeries) : (dzDerivation F).val = dz F.val := by
  unfold dzDerivation
  rfl

theorem bracket_leibniz {H F G : Series} (hF : Entire F) (hG : Entire G) :
    bracket H (F * G) = bracket H F * G + F * bracket H G := by
  unfold bracket
  rw [euler_mul, dz_mul hF hG]
  ring

theorem bracket_antisymm (F G : Series) : bracket F G = -bracket G F := by
  unfold bracket
  ring

def hamiltonianDerivation (H : entireSeries) : Derivation ℂ entireSeries entireSeries :=
  kappa⁻¹ • (eulerDerivation H • dzDerivation - dzDerivation H • eulerDerivation)

theorem hamiltonianDerivation_apply (H F : entireSeries) :
    (hamiltonianDerivation H F).val = bracket H.val F.val := by
  simp only [hamiltonianDerivation, smul_apply, sub_apply, smul_eq_mul,
    Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_mul, coe_eulerDerivation, coe_dzDerivation]
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
  rfl

theorem hamiltonian_jacobi (H F G : entireSeries) :
    hamiltonianDerivation H (hamiltonianDerivation F G) =
      hamiltonianDerivation (hamiltonianDerivation H F) G +
        hamiltonianDerivation F (hamiltonianDerivation H G) := by
  simp only [hamiltonianDerivation, smul_apply, sub_apply, smul_eq_mul,
    map_sub, Derivation.leibniz, eulerDerivation_dzDerivation, Algebra.smul_def,
    Derivation.map_algebraMap, mul_zero, add_zero]
  ring

def poissonBracket : entireSeries →ₗ[ℂ] entireSeries →ₗ[ℂ] entireSeries where
  toFun H := (hamiltonianDerivation H).toLinearMap
  map_add' F G := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (hamiltonianDerivation (F + G) X).val =
      (hamiltonianDerivation F X + hamiltonianDerivation G X).val
    simp only [hamiltonianDerivation_apply, Subalgebra.coe_add, bracket]
    rw [euler_add, dz_add F.property G.property]
    ring
  map_smul' r F := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (hamiltonianDerivation (r • F) X).val =
      (r • hamiltonianDerivation F X).val
    simp only [hamiltonianDerivation_apply, Subalgebra.coe_smul]
    unfold bracket
    rw [Algebra.smul_def, Algebra.smul_def]
    rw [euler_mul, dz_mul (Entire.scalar r) F.property, euler_scalar, dz_scalar,
      zero_mul]
    ring

theorem poissonBracket_apply (F G : entireSeries) :
    (poissonBracket F G).val = bracket F.val G.val := by
  exact hamiltonianDerivation_apply F G

theorem poissonBracket_eq_hamiltonian (F G : entireSeries) :
    poissonBracket F G = hamiltonianDerivation F G := by
  unfold poissonBracket
  rfl

theorem EqBelow.dz {k : ℕ} {F G : Series} (h : EqBelow k F G) : EqBelow k (dz F) (dz G) := by
  intro j hj
  rw [coeff_dz, coeff_dz, h j hj]

theorem EqBelow.bracket {k : ℕ} {F F' G G' : Series} (hf : EqBelow k F F')
    (hg : EqBelow k G G') : EqBelow k (bracket F G) (bracket F' G') := by
  intro j hj
  unfold EllipticNeighborhoods.bracket
  rw [coeff_C_mul, coeff_C_mul, map_sub, map_sub,
    hf.euler.mul hg.dz j hj, hf.dz.mul hg.euler j hj]

theorem bracket_order {a b : ℕ} {H F : Series}
    (hH : EqBelow a H 0) (hF : EqBelow b F 0) : EqBelow (a + b) (bracket H F) 0 := by
  have he (k : ℕ) {G : Series} (h : EqBelow k G 0) : EqBelow k (euler G) 0 := by
    intro j hj
    rw [coeff_euler, h j hj, map_zero, mul_zero]
  have hd (k : ℕ) {G : Series} (h : EqBelow k G 0) : EqBelow k (dz G) 0 := by
    intro j hj
    rw [coeff_dz, h j hj, map_zero]
    ext z
    exact deriv_const z 0
  intro j hj
  rw [bracket, coeff_C_mul, map_sub, order_mul (he _ hH) (hd _ hF) j hj,
    order_mul (hd _ hH) (he _ hF) j hj, sub_self, map_zero, mul_zero]

/-- The monomial (x^{-p} v^a) expressed on the additive covering plane. -/
@[expose] def wallMonomial (p : ℤ) (a : ℕ) : Series :=
  monomial a fun z ↦ Complex.exp (-(kappa * (p : ℂ)) * z)

theorem euler_monomial (a : ℕ) (f : ℂ → ℂ) :
    euler (monomial a f) = monomial a ((a : ℂ → ℂ) * f) := by
  apply PowerSeries.ext
  intro j
  simp only [coeff_euler, coeff_monomial]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem dz_monomial (a : ℕ) (f : ℂ → ℂ) :
    dz (monomial a f) = monomial a (deriv f) := by
  apply PowerSeries.ext
  intro j
  simp only [coeff_dz, coeff_monomial]
  split_ifs
  · rfl
  · exact funext fun z ↦ deriv_const z 0

private theorem dz_wallCoefficient (p : ℤ) :
    deriv (fun z : ℂ ↦ Complex.exp (-(kappa * (p : ℂ)) * z)) =
      (fun z ↦ (-(kappa * (p : ℂ))) * Complex.exp (-(kappa * (p : ℂ)) * z)) := by
  funext z
  have h : DifferentiableAt ℂ (fun w : ℂ ↦ -(kappa * (p : ℂ)) * w) z := by fun_prop
  rw [deriv_cexp h, deriv_const_mul_field,
    deriv_id'', mul_one, mul_comm]

theorem kappa_ne_zero : kappa ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- The sign is fixed by the convention `{H,F} = (LH)(X F) - (X H)(LF)`. -/
theorem bracket_monomial (p r : ℤ) (a b : ℕ) :
    bracket (wallMonomial p a) (wallMonomial r b) =
      C (fun _ ↦ (p : ℂ) * b - a * (r : ℂ)) * wallMonomial (p + r) (a + b) := by
  simp only [wallMonomial, bracket, euler_monomial, dz_monomial, dz_wallCoefficient,
    monomial_mul_monomial, ← map_sub]
  simp only [monomial_eq_C_mul_X_pow, ← mul_assoc, ← map_mul]
  congr 2
  funext z
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.natCast_apply, Int.cast_add,
    show -(kappa * ((p : ℂ) + r)) * z = -(kappa * (p : ℂ)) * z + -(kappa * (r : ℂ)) * z by ring,
    Complex.exp_add]
  have hκ := kappa_ne_zero
  field_simp
  ring

theorem entire_wall {d : Data} (h : Walls d) (s : ℚ) : Entire (wall h s) := by
  intro j z
  rw [wall, coeff_mk]
  dsimp only
  split_ifs
  · fun_prop
  · exact analyticAt_const

theorem wall_positive {d : Data} (h : Walls d) (s : ℚ) : EqBelow 1 (wall h s) 0 :=
  (eqBelow_one_iff _ _).mpr (by rw [wall, coeff_mk, map_zero]; rfl)

theorem dz_wall_eq_euler {d : Data} (h : Walls d) (s : ℚ) :
    dz (wall h s) = C (fun _ ↦ -(kappa * (s : ℂ))) * euler (wall h s) := by
  ext m z
  rw [coeff_dz, coeff_C_mul, coeff_euler, wall, coeff_mk]
  let p : ℤ := ⌊s * m⌋
  change deriv (fun w : ℂ ↦ if 0 < m ∧ (p : ℚ) = s * m then
    h.entry m p * Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * w)) else 0) z =
      (-(kappa * (s : ℂ))) * ((m : ℂ) * (if 0 < m ∧ (p : ℚ) = s * m then
        h.entry m p * Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z)) else 0))
  by_cases hp : 0 < m ∧ (p : ℚ) = s * m
  · simp only [ite_eq_left hp]
    have h₁ : HasDerivAt
        (fun w : ℂ ↦ -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * w))
        (-kappa * (p : ℂ)) z := by
      simpa only [mul_one, id_eq] using (((hasDerivAt_id z).const_mul (p : ℂ)).const_add
        (d.τ * (p : ℂ)^2 / (2 * d.n * m))).const_mul (-kappa)
    rw [((h₁.cexp).const_mul (h.entry m p)).deriv]
    have hp' : (p : ℂ) = (s : ℂ) * (m : ℂ) := by exact_mod_cast hp.2
    rw [hp']
    ring
  · simp only [ite_eq_right hp, deriv_const, mul_zero]

theorem bracket_walls_same_slope {d : Data} (h k : Walls d) (s : ℚ) :
    bracket (wall h s) (wall k s) = 0 := by
  rw [bracket, dz_wall_eq_euler, dz_wall_eq_euler]
  ring

theorem wall_add {d : Data} (h k : Walls d) (s : ℚ) :
    wall (h + k) s = wall h s + wall k s := by
  ext m z
  simp only [wall, coeff_mk, map_add, Pi.add_apply]
  split_ifs with hp
  · rw [← add_mul]
    unfold Walls.entry
    split_ifs <;> simp
  · simp

example : bracket (wallMonomial 1 1) (wallMonomial 2 1) = -wallMonomial 3 2 := by
  rw [bracket_monomial]
  norm_num
  have h : (fun _ : ℂ ↦ (-1 : ℂ)) = -1 := rfl
  rw [h, map_neg, map_one, neg_one_mul]

end EllipticNeighborhoods
