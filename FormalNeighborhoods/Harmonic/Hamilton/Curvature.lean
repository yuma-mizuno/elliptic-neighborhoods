module

public import FormalNeighborhoods.Harmonic.Hamilton.Fields.Equations
public import FormalNeighborhoods.Harmonic.Formal.Substitution
public import FormalNeighborhoods.Harmonic.Formal.Flatness

/-! The three field identities in the strict transverse coordinate. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter
open scoped Topology

/-- The operator `2πi x ∂ₓ` on a family of formal power series. -/
def seriesZ (F : ℂ → ℂ⟦X⟧) (x : ℂ) : ℂ⟦X⟧ := C (kappa * x) * seriesDeriv F x

theorem coeff_seriesZ (F : ℂ → ℂ⟦X⟧) (x : ℂ) (m : ℕ) :
    coeff m (seriesZ F x) = kappa * logarithmicDeriv (fun w ↦ coeff m (F w)) x := by
  rw [seriesZ, coeff_C_mul, coeff_seriesDeriv, logarithmicDeriv, mul_assoc]

/-- The logarithm of the ratio of the two transverse coordinates. -/
def transverseLog (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : ℂ⟦X⟧ :=
  C (d.τ - u)⁻¹ * fieldA d ξ s u x

theorem constantCoeff_transverseLog (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) :
    constantCoeff (transverseLog d ξ s u x) = 0 := by
  rw [transverseLog, map_mul, ← coeff_zero_eq_constantCoeff_apply (fieldA d ξ s u x)]
  simp [coeff_fieldA]

/-- The strict normal coordinate `v' = v exp(A/(τ-u))`. -/
def fieldCoordinate (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : TauCeti.FormalCoordinate ℂ :=
  exponentialCoordinate (transverseLog d ξ s u x) (constantCoeff_transverseLog d ξ s u x)

/-- The horizontal field expressed in the modified transverse coordinate. -/
def primedFieldA (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : ℂ⟦X⟧ :=
  (fieldCoordinate d ξ s u x).substAlgEquiv.symm (fieldA d ξ s u x)

/-- The vertical field expressed in the modified transverse coordinate. -/
def primedFieldU (d : Data) (ξ : Walls d) (s : ℝ) (u x : ℂ) : ℂ⟦X⟧ :=
  (fieldCoordinate d ξ s u x).substAlgEquiv.symm (fieldU d ξ s u x)

private theorem euler_C_mul (a : ℂ) (F : ℂ⟦X⟧) : euler (C a * F) = C a * euler F := by
  ext m
  simp only [coeff_euler, coeff_C_mul]
  ring

private theorem period_sub_ne_zero' (d : Data) {u : ℂ} (hu : u.im < 0) : d.τ - u ≠ 0 := by
  intro he
  have him := congrArg Complex.im (sub_eq_zero.mp he)
  linarith [d.hτ]

theorem period_inv_hasDerivAt (d : Data) {u : ℂ} (hu : u.im < 0) :
    HasDerivAt (fun v ↦ (d.τ - v)⁻¹) ((d.τ - u)⁻¹ ^ 2) u := by
  refine (((hasDerivAt_id u).const_sub d.τ).inv (period_sub_ne_zero' d hu)).congr_deriv ?_
  simp [div_eq_mul_inv, inv_pow]

theorem seriesDeriv_unprimed_u (d : Data) {h : Walls d} {H : ℂ → Walls d}
    (hH : IsCompletion h H) (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    HasSeriesDerivAt (fun v ↦ fieldA d (H v) s v x)
      (seriesDeriv (fun r : ℝ ↦ fieldU d (H u) r u x) s +
        C (1 / (2 * (d.τ - u) ^ 2)) * (fieldA d (H u) s u x * euler (fieldA d (H u) s u x))) u := by
  intro m
  simpa only [map_add, coeff_seriesDeriv, coeff_C_mul, one_div, div_eq_mul_inv, one_mul,
    mul_comm ((2 * (d.τ - u) ^ 2)⁻¹)] using field_vertical_equation d hH m s hu hx

/-- The pulled-back bracket numerator is independent of the parameter contribution to
the logarithmic derivative. -/
theorem bracket_subst {R : Type*} [CommRing R] (J a b Aζ Uζ La Lu Za Zu Lζ : R)
    (ha : J * La = a) (hb : J * Lu = b)
    (hA : Aζ = Za + Lζ * La) (hU : Uζ = Zu + Lζ * Lu) :
    J * (La * Zu - Za * Lu) = a * Uζ - Aζ * b := by
  rw [← ha, ← hb, hA, hU]
  ring

/-- The Hamiltonian curvature vanishes after passing to the strict transverse coordinate. -/
theorem flat (d : Data) {h : Walls d} {H : ℂ → Walls d} (hH : IsCompletion h H)
    (s : ℝ) {u x : ℂ} (hu : u.im < 0) (hx : x ≠ 0) :
    let ξ := H u
    let Au := fun v ↦ primedFieldA d (H v) s v x
    let Us := fun r : ℝ ↦ primedFieldU d ξ r u x
    let Ax := fun w ↦ primedFieldA d ξ s u w
    let Ux := fun w ↦ primedFieldU d ξ s u w
    seriesDeriv Au u - seriesDeriv Us s -
      (euler (Ax x) * seriesZ Ux x - seriesZ Ax x * euler (Ux x)) = 0 := by
  let t := C ((d.τ - u)⁻¹)
  let c := C (kappa * d.n * (s : ℂ))
  let A := fieldA d (H u) s u x
  let U := fieldU d (H u) s u x
  let a := euler A
  let b := euler U
  let B := C (1 / (2 * (d.τ - u) ^ 2)) * A
  let Au := seriesDeriv (fun v ↦ fieldA d (H v) s v x) u
  let Us := seriesDeriv (fun r : ℝ ↦ fieldU d (H u) r u x) s
  let As := seriesDeriv (fun r : ℝ ↦ fieldA d (H u) r u x) s
  let Aζ := seriesZ (fun w ↦ fieldA d (H u) s u w) x
  let Uζ := seriesZ (fun w ↦ fieldU d (H u) s u w) x
  let φ := fieldCoordinate d (H u) s u x
  let I := φ.substAlgEquiv
  let A' := primedFieldA d (H u) s u x
  let U' := primedFieldU d (H u) s u x
  let P := I (seriesDeriv (fun v ↦ primedFieldA d (H v) s v x) u)
  let Q := I (seriesDeriv (fun r : ℝ ↦ primedFieldU d (H u) r u x) s)
  let A'ζ := I (seriesZ (fun w ↦ primedFieldA d (H u) s u w) x)
  let U'ζ := I (seriesZ (fun w ↦ primedFieldU d (H u) s u w) x)
  let a' := I (euler A')
  let b' := I (euler U')
  let J := 1 + t * a
  have hA : Aζ + t * As = c * a := by
    ext m
    simp only [Aζ, t, As, c, a, A, map_add, coeff_seriesZ, coeff_C_mul, coeff_seriesDeriv, coeff_euler]
    have h := (field_horizontal_equations d (H u) m s hu hx).1
    linear_combination h
  have hU : Uζ + t * Us = c * b - B := by
    ext m
    simp only [Uζ, t, Us, c, b, B, U, A, map_add, map_sub, coeff_seriesZ, coeff_C_mul,
      coeff_seriesDeriv, coeff_euler, div_eq_mul_inv, one_mul]
    have h := (field_horizontal_equations d (H u) m s hu hx).2
    simp only [div_eq_mul_inv] at h
    linear_combination h
  have hflowD := seriesDeriv_unprimed_u d hH s hu hx
  have hflow : Au - Us = B * a := by
    rw [show Au = Us + B * a by simpa only [Au, Us, B, a, A, mul_assoc] using hflowD.seriesDeriv_eq]
    ring
  have hlogEuler : euler (transverseLog d (H u) s u x) = t * a :=
    euler_C_mul _ _
  have hJ : IsUnit J := by
    change IsUnit (1 + t * a)
    rw [← hlogEuler]
    exact isUnit_exponentialJacobian
  have hLa : J * a' = a := by
    have he := euler_subst_exponentialCoordinate A'
      (constantCoeff_transverseLog d (H u) s u x)
    change euler (I A') = (1 + euler _) * a' at he
    rw [show I A' = A from I.apply_symm_apply _, hlogEuler] at he
    exact he.symm
  have hLu : J * b' = b := by
    have he := euler_subst_exponentialCoordinate U'
      (constantCoeff_transverseLog d (H u) s u x)
    change euler (I U') = (1 + euler _) * b' at he
    rw [show I U' = U from I.apply_symm_apply _, hlogEuler] at he
    exact he.symm
  have hAdu : HasSeriesDerivAt (fun v ↦ fieldA d (H v) s v x) Au u := by
    change HasSeriesDerivAt (fun v ↦ fieldA d (H v) s v x)
      (seriesDeriv (fun v ↦ fieldA d (H v) s v x) u) u
    rw [hflowD.seriesDeriv_eq]
    exact hflowD
  have hlogdu : HasSeriesDerivAt (fun v ↦ transverseLog d (H v) s v x)
      (C ((d.τ - u)⁻¹ ^ 2) * A + t * Au) u :=
    (HasSeriesDerivAt.C (period_inv_hasDerivAt d hu)).mul hAdu
  have hchainu := (subst_parameter_seriesDeriv hAdu hlogdu
    (fun v ↦ constantCoeff_transverseLog d (H v) s v x)).2
  change Au = P + (C ((d.τ - u)⁻¹ ^ 2) * A + t * Au) * a' at hchainu
  have hP : J * P = Au - 2 * B * a := by
    have h1 : C ((d.τ - u)⁻¹ ^ 2) * A = 2 * B := by
      unfold B
      rw [← mul_assoc, ← map_ofNat C, ← map_mul]
      congr 2
      field_simp [period_sub_ne_zero' d hu]
    rw [h1] at hchainu
    dsimp only [J] at hLa hLu ⊢
    linear_combination - (1 + t * a) * hchainu - (2 * B + t * Au) * hLa
  have hUds : HasSeriesDerivAt (fun r : ℝ ↦ fieldU d (H u) r u x) Us s :=
    HasSeriesDerivAt.of_differentiable (fun m ↦ differentiableAt_fieldU_s d (H u) m s hu hx)
  have hAds : HasSeriesDerivAt (fun r : ℝ ↦ fieldA d (H u) r u x) As s :=
    HasSeriesDerivAt.of_differentiable (fun m ↦ differentiableAt_fieldA_s d (H u) m s hu hx)
  have hlogds : HasSeriesDerivAt (fun r : ℝ ↦ transverseLog d (H u) r u x) (t * As) s := by
    simpa only [transverseLog, zero_mul, zero_add] using (HasSeriesDerivAt.const t s).mul hAds
  have hchains := (subst_parameter_seriesDeriv hUds hlogds
    (fun r ↦ constantCoeff_transverseLog d (H u) r u x)).2
  change Us = Q + (t * As) * b' at hchains
  have hQ : J * Q = J * Us - t * b * As := by
    linear_combination -J * hchains - t * As * hLu
  have hAdx := HasSeriesDerivAt.of_differentiable (fun m ↦ differentiableAt_fieldA_x d (H u) m s hu hx)
  have hUdx := HasSeriesDerivAt.of_differentiable (fun m ↦ differentiableAt_fieldU_x d (H u) m s hu hx)
  let D := seriesDeriv (fun w ↦ fieldA d (H u) s u w) x
  have hlogdx : HasSeriesDerivAt (fun w ↦ transverseLog d (H u) s u w) (t * D) x := by
    simpa only [transverseLog, zero_mul, zero_add] using (HasSeriesDerivAt.const t x).mul hAdx
  have hchainxA := (subst_parameter_seriesDeriv hAdx hlogdx
    (fun w ↦ constantCoeff_transverseLog d (H u) s u w)).2
  have hchainxU := (subst_parameter_seriesDeriv hUdx hlogdx
    (fun w ↦ constantCoeff_transverseLog d (H u) s u w)).2
  change D = I (seriesDeriv (fun w ↦ primedFieldA d (H u) s u w) x) + (t * D) * a' at hchainxA
  change seriesDeriv (fun w ↦ fieldU d (H u) s u w) x =
    I (seriesDeriv (fun w ↦ primedFieldU d (H u) s u w) x) + (t * D) * b' at hchainxU
  have hcoeff : I (C (kappa * x)) = C (kappa * x) := I.commutes _
  have hchainζA : Aζ = A'ζ + (t * Aζ) * a' := by
    dsimp only [Aζ, A'ζ, seriesZ]
    rw [map_mul I (C (kappa * x)), hcoeff]
    linear_combination C (kappa * x) * hchainxA
  have hchainζU : Uζ = U'ζ + (t * Aζ) * b' := by
    dsimp only [Uζ, U'ζ, Aζ, seriesZ]
    rw [map_mul I (C (kappa * x)), hcoeff]
    linear_combination C (kappa * x) * hchainxU
  have hK : J * (a' * U'ζ - A'ζ * b') = a * Uζ - Aζ * b :=
    bracket_subst J a b Aζ Uζ a' b' A'ζ U'ζ (t * Aζ) hLa hLu hchainζA hchainζU
  have hflat := primed_curvature t c B a b Aζ As Au Uζ Us P Q (a' * U'ζ - A'ζ * b')
    hA hU hflow hJ hP hQ hK
  dsimp only
  apply I.injective
  simp only [map_sub, map_mul, map_zero]
  exact hflat

end FormalNeighborhoods
