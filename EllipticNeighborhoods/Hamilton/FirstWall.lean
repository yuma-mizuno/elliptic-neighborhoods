module

public import EllipticNeighborhoods.Hamilton.SingleWall
public import EllipticNeighborhoods.Geometry.CoverComparison

/-! The leading changes of the two coordinates across a single Fourier mode. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter
open scoped Topology

variable {d : Data} {m : ℕ} {p : ℤ} {q : ℚ} {a b : ℝ}

/-- The scalar multiplying the monomial of height `m` and Fourier index `p`. -/
def wallModeAmplitude (h : Walls d) (m : ℕ) (p : ℤ) : ℂ :=
  h.entry m p * Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m)))

theorem wall_eq_singleMode (h : Walls d) (hm : 0 < m) (hp : q * m = (p : ℚ))
    (hOnly : ∀ j, j ≠ m → h j = 0) :
    wall h q = C (fun _ ↦ wallModeAmplitude h m p) * wallMonomial p m := by
  ext j z
  rw [coeff_C_mul, wallMonomial, coeff_monomial, wall, coeff_mk]
  by_cases hj : j = m
  · subst j
    simp only [hp, Int.floor_intCast, hm, and_self, ite_true, Pi.mul_apply, wallModeAmplitude]
    rw [show -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * z) =
      -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m)) + -(kappa * (p : ℂ)) * z by ring,
      Complex.exp_add]
    exact (mul_assoc _ _ _).symm
  · simp only [hj, ↓reduceIte, Pi.mul_apply, Pi.zero_apply, mul_zero]
    split
    · simp [Walls.entry, hOnly j hj]
    · rfl

private def entireWallMonomial (r : ℤ) (k : ℕ) : entireSeries :=
  ⟨wallMonomial r k, fun j z ↦ by
    rw [wallMonomial, coeff_monomial]
    split
    · fun_prop
    · exact analyticAt_const⟩

private theorem expBase_eq_wallMonomial : expBase = wallMonomial (-1) 0 := by
  rw [expBase, wallMonomial, monomial_eq_C_mul_X_pow, pow_zero, mul_one]
  congr 1
  funext z
  simp

private theorem X_eq_wallMonomial : (X : Series) = wallMonomial 0 1 := by
  simp only [wallMonomial, monomial_eq_C_mul_X_pow, Int.cast_zero, mul_zero, neg_zero,
    zero_mul, Complex.exp_zero, pow_one]
  change X = C (1 : ℂ → ℂ) * X
  rw [map_one, one_mul]

private theorem bracket_scalar_monomial (α : ℂ) (p r : ℤ) (m k : ℕ) :
    bracket (C (fun _ ↦ α) * wallMonomial p m) (wallMonomial r k) =
      C (fun _ ↦ α * ((p : ℂ) * k - m * (r : ℂ))) * wallMonomial (p + r) (m + k) := by
  have hl := congrArg Subtype.val
    (LinearMap.congr_fun (map_smul poissonBracket α (entireWallMonomial p m))
      (entireWallMonomial r k))
  simp only [LinearMap.smul_apply, poissonBracket_apply, Subalgebra.coe_smul,
    entireWallMonomial] at hl
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply] at hl
  change bracket (C (fun _ ↦ α) * wallMonomial p m) (wallMonomial r k) =
    C (fun _ ↦ α) * bracket (wallMonomial p m) (wallMonomial r k) at hl
  rw [hl, bracket_monomial, ← mul_assoc, ← map_mul]
  rfl

private theorem flow_monomial_leading (α : ℂ) (r : ℤ) (k : ℕ) (hm : 0 < m) :
    EqBelow (m + k + 1) (flow (C (fun _ ↦ α) * wallMonomial p m) (wallMonomial r k))
      (wallMonomial r k +
        C (fun _ ↦ α * ((p : ℂ) * k - m * (r : ℂ))) * wallMonomial (p + r) (m + k)) := by
  rw [← bracket_scalar_monomial]
  apply flow_leading hm
  · intro j hj
    simp [wallMonomial, coeff_C_mul, coeff_monomial, Nat.ne_of_lt hj]
  · intro j hj
    simp [wallMonomial, coeff_monomial, Nat.ne_of_lt hj]

private theorem scaledWall_eq_singleMode {h : Walls d} {α : ℂ}
    (hMode : wall h q = C (fun _ ↦ α) * wallMonomial p m) (w : ℕ → ℂ) :
    (scaledWall h q w).val = C (fun _ ↦ w m * α) * wallMonomial p m := by
  ext j z
  rw [coeff_scaledWall, hMode, coeff_C_mul, coeff_C_mul, wallMonomial, coeff_monomial]
  by_cases hj : j = m
  · simp [hj, mul_assoc]
  · simp [hj]

private theorem firstWall_monomial {h : Walls d} {α : ℂ}
    (hMode : wall h q = C (fun _ ↦ α) * wallMonomial p m)
    (hm : 0 < m) (ha : a < wallCenter d q) (hb : wallCenter d q < b) (r : ℤ) (k : ℕ) :
    let c : ℂ := α * ((p : ℂ) * k - m * (r : ℂ))
    (∀ t, EqBelow (m + k + 1) (transport (singleWall h q t) a b (entireWallMonomial r k)).val
      (wallMonomial r k + C (fun _ ↦ wallMass d q a t m b * c) * wallMonomial (p + r) (m + k))) ∧
    EqBelow (m + k + 1) (wallFlow h q (wallMonomial r k))
      (wallMonomial r k + C (fun _ ↦ c) * wallMonomial (p + r) (m + k)) ∧
    ∀ z, Tendsto (fun t ↦ coeff (m + k) (transport (singleWall h q t) a b
      (entireWallMonomial r k)).val z) atTop
      (𝓝 (coeff (m + k) (wallFlow h q (wallMonomial r k)) z)) := by
  dsimp only
  have hTransport t : EqBelow (m + k + 1)
      (transport (singleWall h q t) a b (entireWallMonomial r k)).val
      (wallMonomial r k + C (fun _ ↦ wallMass d q a t m b *
        (α * ((p : ℂ) * k - m * (r : ℂ)))) * wallMonomial (p + r) (m + k)) := by
    rw [transport_singleWall, integratedWall, transport_constant, scaledWall_eq_singleMode hMode]
    simpa only [entireWallMonomial, mul_assoc] using
      (flow_monomial_leading (p := p) (wallMass d q a t m b * α) r k hm)
  have hWall : EqBelow (m + k + 1) (wallFlow h q (wallMonomial r k))
      (wallMonomial r k + C (fun _ ↦ α * ((p : ℂ) * k - m * (r : ℂ))) *
        wallMonomial (p + r) (m + k)) := by
    rw [wallFlow_eq_flow, hMode]
    exact flow_monomial_leading α r k hm
  refine ⟨hTransport, hWall, fun z ↦ ?_⟩
  simp_rw [hTransport _ _ (Nat.lt_succ_self _), hWall _ (Nat.lt_succ_self _),
    map_add, Pi.add_apply, coeff_C_mul, Pi.mul_apply]
  simpa only [one_mul] using
    (tendsto_const_nhds.add (((wallMass_tendsto ha hb hm).mul tendsto_const_nhds).mul
      tendsto_const_nhds))

/-- The leading correction of `x` has coefficient `m` and normal order `m`. -/
theorem firstWall_x (h : Walls d) (hm : 0 < m) (hp : q * m = (p : ℚ))
    (hOnly : ∀ j, j ≠ m → h j = 0) (ha : a < wallCenter d q) (hb : wallCenter d q < b) :
    let F : entireSeries := ⟨expBase, entire_expBase⟩
    let c : ℂ := wallModeAmplitude h m p * m
    (∀ t, EqBelow (m + 1) (transport (singleWall h q t) a b F).val
      (expBase + C (fun _ ↦ wallMass d q a t m b * c) * wallMonomial (p - 1) m)) ∧
    EqBelow (m + 1) (wallFlow h q expBase)
      (expBase + C (fun _ ↦ c) * wallMonomial (p - 1) m) ∧
    ∀ z, Tendsto (fun t ↦ coeff m (transport (singleWall h q t) a b F).val z) atTop
      (𝓝 (coeff m (wallFlow h q expBase) z)) := by
  have hF : entireWallMonomial (-1) 0 = (⟨expBase, entire_expBase⟩ : entireSeries) :=
    Subtype.ext expBase_eq_wallMonomial.symm
  simpa only [← expBase_eq_wallMonomial, hF, Nat.cast_zero, mul_zero, Int.cast_neg,
    Int.cast_one, mul_neg, mul_one, zero_sub, neg_neg, zero_add, Nat.add_zero, sub_eq_add_neg] using
      firstWall_monomial (wall_eq_singleMode h hm hp hOnly) hm ha hb (-1) 0

/-- The leading correction of `v` has coefficient `p` and normal order `m + 1`. -/
theorem firstWall_v (h : Walls d) (hm : 0 < m) (hp : q * m = (p : ℚ))
    (hOnly : ∀ j, j ≠ m → h j = 0) (ha : a < wallCenter d q) (hb : wallCenter d q < b) :
    let F : entireSeries := ⟨X, entire_X⟩
    let c : ℂ := wallModeAmplitude h m p * p
    (∀ t, EqBelow (m + 2) (transport (singleWall h q t) a b F).val
      (X + C (fun _ ↦ wallMass d q a t m b * c) * wallMonomial p (m + 1))) ∧
    EqBelow (m + 2) (wallFlow h q X) (X + C (fun _ ↦ c) * wallMonomial p (m + 1)) ∧
    ∀ z, Tendsto (fun t ↦ coeff (m + 1) (transport (singleWall h q t) a b F).val z) atTop
      (𝓝 (coeff (m + 1) (wallFlow h q X) z)) := by
  have hF : entireWallMonomial 0 1 = (⟨X, entire_X⟩ : entireSeries) :=
    Subtype.ext X_eq_wallMonomial.symm
  simpa only [← X_eq_wallMonomial, hF, Nat.cast_one, mul_one, Int.cast_zero, mul_zero,
    sub_zero, add_zero, Nat.add_assoc] using
      firstWall_monomial (wall_eq_singleMode h hm hp hOnly) hm ha hb 0 1

end EllipticNeighborhoods
