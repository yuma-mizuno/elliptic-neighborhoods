module

public import FormalNeighborhoods.Harmonic.Projection.Period.Variation
public import FormalNeighborhoods.Harmonic.Projection.Strict.Residue
public import FormalNeighborhoods.Harmonic.Projection.Pole.Transport

/-! Identification of pole-cleared transport with strict Laurent substitution. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set Series
open scoped LaurentSeries ComplexConjugate Topology Interval

/-- Regard a power series as a Laurent numerator hamiltonDivided by the m-th power of the
normal coordinate. -/
def poleTerm (m : ℕ) (F : ℂ⟦X⟧) : ℂ⸨X⸩ :=
  (F : ℂ⸨X⸩) * HahnSeries.single (-(m : ℤ)) 1

theorem coeff_zero_poleTerm (m : ℕ) (F : ℂ⟦X⟧) : (poleTerm m F).coeff 0 = coeff m F := by
  rw [poleTerm, HahnSeries.coeff_mul_single]
  simp [LaurentSeries.coeff_coe_powerSeries]

theorem mul_poleTerm (m : ℕ) (G F : ℂ⟦X⟧) :
    (G : ℂ⸨X⸩) * poleTerm m F = poleTerm m (G*F) := by
  rw [poleTerm, poleTerm, PowerSeries.coe_mul, mul_assoc]

private theorem poleTerm_mul_X_pow (m : ℕ) (F : ℂ⟦X⟧) :
    poleTerm m F * ((X : ℂ⟦X⟧) : ℂ⸨X⸩)^m = (F : ℂ⸨X⸩) := by
  rw [poleTerm,mul_assoc,PowerSeries.coe_X,HahnSeries.single_pow,HahnSeries.single_mul_single]
  simp

/-- The factor left by substituting the strict normal coordinate into a regular normal
factor determines the substituted Laurent series at every finite pole bound. -/
theorem strictPolePullback {L R P A : ℂ⟦X⟧} (hL : constantCoeff L = 0)
    (hR : constantCoeff R = 1) (m : ℕ)
    (hA : (seriesExp L * (exponentialCoordinate L hL).substAlgEquiv R)^m * A =
      (exponentialCoordinate L hL).substAlgEquiv (R^m * P)) :
    TauCeti.LaurentSeries.substAlgEquiv (exponentialCoordinate L hL) (poleTerm m P) = poleTerm m A := by
  let φ := exponentialCoordinate L hL
  let σ := TauCeti.LaurentSeries.substAlgEquiv φ
  let I := φ.substAlgEquiv
  let v : ℂ⸨X⸩ := (X : ℂ⟦X⟧)
  let Φ : ℂ⸨X⸩ := φ.toPowerSeries
  have hΦ : Φ ≠ 0 := (TauCeti.LaurentSeries.isUnit_coe_toPowerSeries φ).ne_zero
  have hσ : σ v = Φ := by
    change TauCeti.LaurentSeries.substAlgEquiv φ (X : ℂ⟦X⟧) = _
    rw [PowerSeries.coe_X,TauCeti.LaurentSeries.substAlgEquiv_single_one]
  have hU : IsUnit (I R) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [show I = φ.substAlgEquiv from rfl, TauCeti.FormalCoordinate.constantCoeff_substAlgEquiv,hR]
    exact isUnit_one
  have h : (seriesExp L)^m * A = I P := by
    change (seriesExp L * I R)^m * A = I (R^m * P) at hA
    rw [mul_pow,map_mul,map_pow,mul_comm (seriesExp L ^ m),mul_assoc] at hA
    exact (hU.pow m).mul_right_inj.mp hA
  have hE : Φ = v * (seriesExp L : ℂ⸨X⸩) := by
    change ((X * seriesExp L : ℂ⟦X⟧) : ℂ⸨X⸩) = _
    rw [PowerSeries.coe_mul]
  change σ (poleTerm m P) = poleTerm m A
  apply mul_right_cancel₀ (pow_ne_zero m hΦ)
  calc
    _ = σ (poleTerm m P * v^m) := by rw [map_mul,map_pow,hσ]
    _ = (I P : ℂ⸨X⸩) := by
      rw [poleTerm_mul_X_pow]
      exact TauCeti.LaurentSeries.substAlgEquiv_coe φ P
    _ = (poleTerm m A) * Φ^m := by
      rw [← h,PowerSeries.coe_mul,PowerSeries.coe_pow,hE,mul_pow,← mul_assoc,poleTerm_mul_X_pow,mul_comm]

private theorem standardTransport_normal_zero {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b)
    (s : ℝ) :
    coeff 0 (standardTransport (completion_spec h) hs (realDepth d) s entireNormal).val = 0 := by
  have hh := standardTransport_order (completion_spec h) hs (realDepth d) s entireNormal (m := 1)
    (fun j hj ↦ by rw [show j = 0 by omega]; simp [entireNormal])
  exact (hh 0 (by decide)).trans (by simp [entireNormal])

private theorem standardTransport_normal_one {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b)
    (s : ℝ) :
    coeff 1 (standardTransport (completion_spec h) hs (realDepth d) s entireNormal).val = 1 := by
  have hh := standardTransport_order (completion_spec h) hs (realDepth d) s entireNormal (m := 1)
    (fun j hj ↦ by rw [show j = 0 by omega]; simp [entireNormal])
  exact (hh 1 (by decide)).trans (by simp [entireNormal])

/-- The pole-cleared horizontal transport of the pole-cleared vertical limit. -/
def periodPoleImage {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b) (m : ℕ)
    (F : entireSeries) (s : ℝ) : Series :=
  let V := verticalOperator hs (realDepth d) h
  let B := (gaussianRectangle d (completion_spec h)).horizontalPath (realDepth d)
  poleImage m (transportAlgEquiv B b s).toAlgHom
    ⟨poleImage m V F, entire_poleImage m V F⟩

theorem periodPoleImage_eq_standard {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b)
    (m : ℕ) (F : entireSeries) (s : ℝ) :
    periodPoleImage h hs m F s =
      poleImage m (standardTransport (completion_spec h) hs (realDepth d) s) F := by
  let D := (transportAlgEquiv ((gaussianRectangle d (completion_spec h)).horizontalPath (realDepth d))
    b s).toAlgHom
  let V := verticalOperator hs (realDepth d) h
  have he : JetEq 1 entireNormal.val 0 := fun j hj ↦ by rw [show j = 0 by omega]; simp [entireNormal]
  have hD := transport_order ((gaussianRectangle d (completion_spec h)).horizontalPath (realDepth d))
    b s entireNormal he
  have hV := verticalOperator_order hs (realDepth d) h 1 entireNormal he
  have hD₀ : coeff 0 (D entireNormal).val = 0 :=
    (congrArg (coeff 0) (congrArg Subtype.val (transportAlgEquiv_apply _ _ _ entireNormal))).trans
      ((hD 0 (by decide)).trans (by simp [entireNormal]))
  have hD₁ : coeff 1 (D entireNormal).val = 1 :=
    (congrArg (coeff 1) (congrArg Subtype.val (transportAlgEquiv_apply _ _ _ entireNormal))).trans
      ((hD 1 (by decide)).trans (by simp [entireNormal]))
  have hV₀ : coeff 0 (V entireNormal).val = 0 := (hV 0 (by decide)).trans (by simp [entireNormal])
  have hV₁ : coeff 1 (V entireNormal).val = 1 := (hV 1 (by decide)).trans (by simp [entireNormal])
  change poleImage m D ⟨poleImage m V F,entire_poleImage m V F⟩ = poleImage m (D.comp V) F
  exact poleImage_comp m D V F hD₀ hD₁ hV₀ hV₁ (standardTransport_normal_one h hs s)

private theorem depthCoordinate_eq (d : Data) (r s : ℝ) :
    d.s ((r : ℂ) + (s : ℂ)*d.τ) = s := by
  simp only [Data.s, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_add]
  exact mul_div_cancel_right₀ _ d.hτ.ne'

theorem strictTransport_poleTerm {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b)
    (m : ℕ) (F : entireSeries) (A : Series)
    (hA : tail (strictTransport (completion_spec h) hs entireNormal) ^ m * A =
      strictTransport (completion_spec h) hs F)
    (z : ℂ) :
    let s := d.s z
    let L := transverseLog d (completion h (conj d.τ)) s (conj d.τ) (exponentialBase z)
    let hL := constantCoeff_transverseLog d (completion h (conj d.τ)) s (conj d.τ) (exponentialBase z)
    TauCeti.LaurentSeries.substAlgEquiv (exponentialCoordinate L hL)
      (poleTerm m (evaluateSeries z (periodPoleImage h hs m F s))) =
        poleTerm m (evaluateSeries z A) := by
  intro s L hL
  let φ := exponentialCoordinate L hL
  let I := φ.substAlgEquiv
  let D := standardTransport (completion_spec h) hs (realDepth d) s
  let R := evaluateSeries z (poleDenominator D)
  let P := evaluateSeries z (poleImage m D F)
  have he : (D entireNormal).val = X * poleDenominator D := by
    have h₀ : coeff 0 (D entireNormal).val = 0 := standardTransport_normal_zero h hs s
    have h₁ : coeff 1 (D entireNormal).val = 1 := standardTransport_normal_one h hs s
    rw [poleDenominator_eq_tail D h₁]
    ext k w
    cases k with
    | zero => rw [coeff_zero_X_mul,h₀]
    | succ k => simp only [coeff_succ_X_mul, coeff_tail]
  have hN : evaluateSeries z (tail (strictTransport (completion_spec h) hs entireNormal)) =
      seriesExp L * I R := by
    apply X_mul_cancel
    have h₀ := strictTransport_zero (completion_spec h) hs entireNormal
    have hT : X * tail (strictTransport (completion_spec h) hs entireNormal) =
        strictTransport (completion_spec h) hs entireNormal := by
      ext k w
      cases k with
      | zero => rw [coeff_zero_X_mul,h₀]; simp [entireNormal]
      | succ k => simp [coeff_tail]
    have hX : evaluateSeries z (X : Series) = X := PowerSeries.map_X _
    rw [← hX, ← map_mul, hT, strictTransport_eval]
    change I (evaluateSeries z (D entireNormal).val) =
      evaluateSeries z (X : Series) * (seriesExp L * I R)
    rw [he,map_mul,map_mul,hX, TauCeti.FormalCoordinate.substAlgEquiv_X]
    change (X * seriesExp L) * I R = _
    rw [mul_assoc]
  have hp := congrArg (evaluateSeries z) (poleDenominator_mul_poleImage m D F)
  have hr : constantCoeff R = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (evaluateSeries z (poleDenominator D)) = 1
    rw [coeff_evaluateSeries,coeff_zero_eq_constantCoeff_apply,constantCoeff_poleDenominator]
    rfl
  rw [periodPoleImage_eq_standard]
  apply strictPolePullback hL hr m
  have hh := congrArg (evaluateSeries z) hA
  rw [map_mul,map_pow,hN,strictTransport_eval] at hh
  change _ = I (evaluateSeries z (D F).val) at hh
  rw [← hp] at hh
  simpa only [R,P,map_mul,map_pow] using hh

private theorem euler_C_mul_strict (c : ℂ) (A : ℂ⟦X⟧) :
    euler (C c * A) = C c * euler A := by
  ext j
  simp only [coeff_euler,coeff_C_mul]
  ring

private theorem strict_subst_C (φ : TauCeti.FormalCoordinate ℂ) (c : ℂ) :
    φ.substAlgEquiv (C c) = C c := by
  have he : algebraMap ℂ ℂ⟦X⟧ c = C c := by simp
  rw [← he, AlgEquiv.commutes]

/-- On the real slice, the pole-cleared horizontal initial-condition variation pairs
with the same Laurent functional as the unprimed theta-potential variation. -/
theorem period_variation_pairing_at {d : Data} {b : ℝ} (h ξ η : Walls d) (hs : Irrational b)
    (m : ℕ) (F : entireSeries) (A : Series)
    (hA : tail (strictTransport (completion_spec h) hs entireNormal) ^ m * A =
      strictTransport (completion_spec h) hs F)
    (hη : ∀ j k, HasDerivAt (fun t : ℂ ↦ completion (h+t • ξ) (conj d.τ) j k) (η j k) 0)
    (z : ℂ) :
    coeff m ((variationPath _ (varies_linePath h ξ (realDepth d))).field (d.s z) *
      periodPoleImage h hs m F (d.s z)) z =
      coeff (R := ℂ → ℂ) m (C (fun _ : ℂ ↦ -kappa) * thetaPotential η * A) z := by
  let s := d.s z
  let u := conj d.τ
  let x := exponentialBase z
  let L := transverseLog d (completion h u) s u x
  have hL : constantCoeff L = 0 := constantCoeff_transverseLog ..
  let φ := exponentialCoordinate L hL
  let I := φ.substAlgEquiv
  let V := (variationPath _ (varies_linePath h ξ (realDepth d))).field s
  let A' := C (-kappa) * fieldA d η s u x
  let B' := C (-kappa) * seriesDeriv (fun t : ℂ ↦ primedFieldA d (completion (h+t • ξ) u) s u x) 0
  have hb := primedFieldA_initial_variation h ξ η s u x hη
  have hV : evaluateSeries z V = B' := by
    ext j
    rw [coeff_evaluateSeries]
    change coeff j (variation (fun t ↦ ((linePath h ξ (realDepth d) t).field s))) z = coeff j B'
    dsimp only [B']
    rw [coeff_variation, coeff_C_mul]
    have he := (hb.1 j).const_mul (-kappa)
    rw [coeff_seriesDeriv]
    have hder := he.deriv
    have hline (t : ℂ) :
        coeff j ((linePath h ξ (realDepth d) t).field s) z =
          -kappa * coeff j (primedFieldA d (completion (h+t • ξ) u) s u x) := by
      simp only [linePath, HamiltonRectangle.horizontalPath, gaussianRectangle, gaussianHorizontal,
        coeff_C_mul, Pi.mul_apply, coeff_rectangleA, logVerticalParameter_realDepth, u, x]
    simp_rw [hline]
    simpa only [coeff_seriesDeriv] using hder
  have hJ : (1 + euler L) * I B' = A' := by
    change (1 + euler (C (d.τ-u)⁻¹ * fieldA d (completion h u) s u x)) *
      φ.substAlgEquiv (C (-kappa) * _) = _
    rw [euler_C_mul_strict,map_mul,strict_subst_C,mul_left_comm]
    have he : (1 + C (d.τ-u)⁻¹ * euler (fieldA d (completion h u) s u x)) *
      φ.substAlgEquiv (seriesDeriv (fun t : ℂ ↦ primedFieldA d (completion (h+t • ξ) u) s u x) 0) =
        fieldA d η s u x := hb.2.2
    rw [he]
  have hAp : A' = evaluateSeries z (C (fun _ ↦ -kappa) * thetaPotential η) := by
    rw [map_mul,evaluateSeries_C]
    change C (-kappa) * fieldA d η s u x = C (-kappa) * evaluateSeries z (thetaPotential η)
    congr 1
    ext j
    rw [coeff_evaluateSeries]
    exact potential_at_conj d η z j
  have hp := strictTransport_poleTerm h hs m F A hA z
  have hh := strict_variation_residue hL (poleTerm m (evaluateSeries z (periodPoleImage h hs m F s))) A' B' hJ
  change TauCeti.LaurentSeries.substAlgEquiv φ
    (poleTerm m (evaluateSeries z (periodPoleImage h hs m F s))) = poleTerm m (evaluateSeries z A) at hp
  rw [hp, mul_poleTerm, mul_poleTerm, coeff_zero_poleTerm, coeff_zero_poleTerm, ← hV, hAp,
    ← map_mul, ← map_mul, coeff_evaluateSeries, coeff_evaluateSeries] at hh
  exact hh

/-- At each point of the real slice, the strict pole residue differs from the original
residue by the logarithmic Jacobian term. -/
theorem period_scalar_pairing_at {d : Data} {b : ℝ} (h : Walls d) (hs : Irrational b)
    (m : ℕ) (F : entireSeries) (A : Series)
    (hA : tail (strictTransport (completion_spec h) hs entireNormal) ^ m * A =
      strictTransport (completion_spec h) hs F)
    (z : ℂ) :
    coeff m (periodPoleImage h hs m F (d.s z)) z =
      coeff m A z + (d.τ - conj d.τ)⁻¹ *
        coeff m (euler (thetaPotential (completion h (conj d.τ))) * A) z := by
  let u := conj d.τ
  let L := transverseLog d (completion h u) (d.s z) u (exponentialBase z)
  have hL : constantCoeff L = 0 := constantCoeff_transverseLog ..
  let φ := exponentialCoordinate L hL
  have hp := strictTransport_poleTerm h hs m F A hA z
  change TauCeti.LaurentSeries.substAlgEquiv φ (poleTerm m (evaluateSeries z
    (periodPoleImage h hs m F (d.s z)))) = poleTerm m (evaluateSeries z A) at hp
  have hAθ : L = C (d.τ - u)⁻¹ * evaluateSeries z (thetaPotential (completion h u)) := by
    change C (d.τ-u)⁻¹ * fieldA d (completion h u) (d.s z) u (exponentialBase z) = _
    congr 1
    ext j
    rw [coeff_evaluateSeries]
    exact potential_at_conj d (completion h u) z j
  have hh := (residue_substitution hL (poleTerm m (evaluateSeries z
    (periodPoleImage h hs m F (d.s z))))).symm
  change _ = (TauCeti.LaurentSeries.substAlgEquiv φ _ * ((1 + euler L : ℂ⟦X⟧) : ℂ⸨X⸩)).coeff 0 at hh
  rw [hp, mul_comm, mul_poleTerm, coeff_zero_poleTerm, coeff_zero_poleTerm,
    add_mul, one_mul, map_add, hAθ, euler_C_mul_strict, mul_assoc, ← evaluateSeries_euler] at hh
  simp only [← map_mul (evaluateSeries z), coeff_C_mul, coeff_evaluateSeries] at hh
  exact hh

end FormalNeighborhoods
