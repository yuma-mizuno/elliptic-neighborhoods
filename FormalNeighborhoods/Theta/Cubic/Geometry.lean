module

public import FormalNeighborhoods.Theta.Cubic.Presentation
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-! # The projective parametrization of the degree-three theta cubic -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open WeierstrassCurve
open scoped PeriodPair

private theorem eq_of_order_pos {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (ho : 0 < meromorphicOrderAt f z) : f z = 0 :=
  tendsto_nhds_unique hf.continuousAt.continuousWithinAt
    (tendsto_zero_of_meromorphicOrderAt_pos ho)

private theorem ne_zero_of_order_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (ho : meromorphicOrderAt f z = 0) : f z ≠ 0 := by
  obtain ⟨r, hr, hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hf.meromorphicAt ho
  rwa [tendsto_nhds_unique hf.continuousAt.continuousWithinAt hl]

theorem coordinate_zero_at_theta_zero (τ : UpperHalfPlane) {z : ℂ}
    (hz : EllipticPoleBasis.thetaOne τ z = 0) :
    coordinates τ 0 z = 0 ∧ coordinates τ 1 z = 0 ∧ coordinates τ 2 z ≠ 0 := by
  have ha (i : Fin 3) : AnalyticAt ℂ (coordinates τ i) z :=
    (TauCeti.mem_thetaSections_iff.mp (sectionAt τ i).property).1.analyticAt z
  refine ⟨eq_of_order_pos (ha 0) ?_, eq_of_order_pos (ha 1) ?_, ne_zero_of_order_zero (ha 2) ?_⟩
  · change 0 < meromorphicOrderAt (EllipticPoleBasis.monomialSection τ 3 0 0 (by decide)).val z
    rw [EllipticPoleBasis.monomialSection_order _ _ _ _ _ hz]
    decide
  · change 0 < meromorphicOrderAt (EllipticPoleBasis.monomialSection τ 3 1 0 (by decide)).val z
    rw [EllipticPoleBasis.monomialSection_order _ _ _ _ _ hz]
    decide
  · change meromorphicOrderAt (EllipticPoleBasis.monomialSection τ 3 0 1 (by decide)).val z = 0
    rw [EllipticPoleBasis.monomialSection_order _ _ _ _ _ hz]
    decide

theorem coordinates_baseFree (τ : UpperHalfPlane) (z : ℂ) :
    (fun i ↦ coordinates τ i z) ≠ 0 := by
  intro he
  by_cases hz : EllipticPoleBasis.thetaOne τ z = 0
  · exact (coordinate_zero_at_theta_zero τ hz).2.2 (congrFun he 2)
  · have h0 := congrFun he 0
    change (EllipticPoleBasis.monomialSection τ 3 0 0 (by decide)).val z = 0 at h0
    rw [EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hz] at h0
    exact (pow_ne_zero 3 hz) (by simpa [EllipticPoleBasis.monomial] using h0)

/-- The projective point of the cubic represented by the order-three theta coordinates at `z`. -/
def projectiveCoordinates (τ : UpperHalfPlane) (z : ℂ) :
    Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (fun i ↦ coordinates τ i z) (coordinates_baseFree τ z)

private def pointVector (τ : UpperHalfPlane) :
    τ.periodPair.weierstrassCurve.toAffine.Point → (Fin 3 → ℂ)
  | .zero => ![0,0,1]
  | .some x y _ => ![1,x,y]

private theorem pointVector_ne_zero (τ : UpperHalfPlane)
    (p : τ.periodPair.weierstrassCurve.toAffine.Point) : pointVector τ p ≠ 0 := by
  intro he
  cases p with
  | zero => have h := congrFun he 2; norm_num [pointVector] at h
  | some x y h => have h := congrFun he 0; norm_num [pointVector] at h

private def pointProjective (τ : UpperHalfPlane)
    (p : τ.periodPair.weierstrassCurve.toAffine.Point) : Projectivization ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (pointVector τ p) (pointVector_ne_zero τ p)

private theorem pointProjective_injective (τ : UpperHalfPlane) :
    Function.Injective (pointProjective τ) := by
  intro p q hpq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hpq
  have h0 := congrFun hc (0 : Fin 3)
  have h1 := congrFun hc (1 : Fin 3)
  have h2 := congrFun hc (2 : Fin 3)
  cases p <;> cases q
  · rfl
  · simp [pointVector] at h0 h2
    simp [h0] at h2
  · simp [pointVector] at h0
  · simp [pointVector] at h0 h1 h2
    simp [h0] at h1 h2
    subst_vars
    rfl

private theorem pointProjective_eq_coordinates (τ : UpperHalfPlane) (z : ℂ) :
    pointProjective τ (τ.periodPair.weierstrassPoint (z-EllipticPoleBasis.pole τ)) =
      projectiveCoordinates τ z := by
  symm
  by_cases hz : EllipticPoleBasis.thetaOne τ z = 0
  · rw [τ.periodPair.weierstrassPoint_of_mem ((EllipticPoleBasis.thetaOne_zero_iff τ z).mp hz)]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨coordinates τ 2 z, funext (fun i ↦ ?_)⟩
    obtain ⟨h0, h1, h2⟩ := coordinate_zero_at_theta_zero τ hz
    fin_cases i <;> simp [pointVector, h0, h1]
  · rw [τ.periodPair.weierstrassPoint_of_notMem ((EllipticPoleBasis.thetaOne_zero_iff τ z).not.mp hz)]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨EllipticPoleBasis.thetaOne τ z ^ 3, funext (fun i ↦ ?_)⟩
    fin_cases i
    · change _ = (EllipticPoleBasis.monomialSection τ 3 0 0 (by decide)).val z
      rw [EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hz]
      simp [pointVector, EllipticPoleBasis.monomial]
    · change _ = (EllipticPoleBasis.monomialSection τ 3 1 0 (by decide)).val z
      rw [EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hz]
      simp [pointVector, EllipticPoleBasis.monomial, EllipticPoleBasis.X]
    · change _ = (EllipticPoleBasis.monomialSection τ 3 0 1 (by decide)).val z
      rw [EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hz]
      simp [pointVector, EllipticPoleBasis.monomial, EllipticPoleBasis.Y]

theorem projectiveCoordinates_fibers (τ : UpperHalfPlane) (z t : ℂ) :
    projectiveCoordinates τ z = projectiveCoordinates τ t ↔ z-t ∈ τ.periodPair.lattice := by
  rw [← pointProjective_eq_coordinates, ← pointProjective_eq_coordinates,
    (pointProjective_injective τ).eq_iff, τ.periodPair.weierstrassPoint_eq_weierstrassPoint_iff]
  abel_nf

private theorem projective_mem_equation (τ : UpperHalfPlane) (z : ℂ) :
    projectiveCoordinates τ z ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ equation τ) := by
  apply (TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 3)
    (fun _ ↦ equation_homogeneous τ) _ _).mpr
  intro j
  rw [← evaluate_at, evaluate_equation, Pi.zero_apply]

theorem projectiveCoordinates_range (τ : UpperHalfPlane) :
    Set.range (projectiveCoordinates τ) = TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ equation τ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact projective_mem_equation τ z
  · intro P hP
    let p : Fin 3 → ℂ := P.rep
    have hp : p ≠ 0 := P.rep_ne_zero
    have he := (TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (d := fun _ ↦ 3)
      (fun _ ↦ equation_homogeneous τ) P).mp hP ()
    change MvPolynomial.eval p (equation τ) = 0 at he
    simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C] at he
    suffices h : ∃ q, P = pointProjective τ q by
      obtain ⟨q, hq⟩ := h
      obtain ⟨w, hw⟩ := τ.periodPair.weierstrassPoint_surjective q
      refine ⟨w + EllipticPoleBasis.pole τ, ?_⟩
      rw [← pointProjective_eq_coordinates, add_sub_cancel_right, hw, hq]
    by_cases h0 : p 0 = 0
    · have h1 : p 1 = 0 := by
        simpa [h0, pow_eq_zero_iff] using he
      refine ⟨.zero, ?_⟩
      rw [← P.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      exact ⟨p 2, funext (fun i ↦ by fin_cases i <;> simp [pointVector, p, ← show p = P.rep from rfl, h0, h1])⟩
    · let x := p 1 / p 0
      let y := p 2 / p 0
      have hxy : τ.periodPair.weierstrassCurve.toAffine.Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
          PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆]
        simp only [← neg_div]
        change y^2 + 0*x*y + 0*y = x^3 + 0*x^2 + cubicA τ*x + cubicB τ
        have hx : p 0*x = p 1 := by dsimp only [x]; rw [mul_comm, div_mul_cancel₀ _ h0]
        have hy : p 0*y = p 2 := by dsimp only [y]; rw [mul_comm, div_mul_cancel₀ _ h0]
        rw [← hx, ← hy] at he
        apply mul_left_cancel₀ (pow_ne_zero 3 h0)
        linear_combination he
      refine ⟨.some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hxy), ?_⟩
      rw [← P.mk_rep]
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨p 0, funext (fun i ↦ ?_)⟩
      change p 0 * pointVector τ _ i = p i
      fin_cases i <;> simp [pointVector, x, y, mul_comm (p 0), div_mul_cancel₀ _ h0]


theorem equation_pderiv_zero (τ : UpperHalfPlane) (p : Fin 3 → ℂ) :
    MvPolynomial.aeval p (MvPolynomial.pderiv 0 (equation τ)) =
      p 2 ^ 2 - 2 * cubicA τ * p 0 * p 1 - 3 * cubicB τ * p 0 ^ 2 := by
  norm_num [equation, MvPolynomial.pderiv_mul, Derivation.leibniz_pow, MvPolynomial.pderiv_C]
  ring

theorem equation_pderiv_one (τ : UpperHalfPlane) (p : Fin 3 → ℂ) :
    MvPolynomial.aeval p (MvPolynomial.pderiv 1 (equation τ)) =
      -3 * p 1 ^ 2 - cubicA τ * p 0 ^ 2 := by
  norm_num [equation, MvPolynomial.pderiv_mul, Derivation.leibniz_pow, MvPolynomial.pderiv_C]

theorem equation_pderiv_two (τ : UpperHalfPlane) (p : Fin 3 → ℂ) :
    MvPolynomial.aeval p (MvPolynomial.pderiv 2 (equation τ)) = 2 * p 0 * p 2 := by
  norm_num [equation, MvPolynomial.pderiv_mul, Derivation.leibniz_pow, MvPolynomial.pderiv_C]
  ring

/-- On the nonzero affine cone the partial derivatives of the cubic do not vanish simultaneously. -/
theorem equation_smooth (τ : UpperHalfPlane) (p : Fin 3 → ℂ) (hp : p ≠ 0)
    (he : MvPolynomial.aeval p (equation τ) = 0) :
    ∃ i, MvPolynomial.aeval p (MvPolynomial.pderiv i (equation τ)) ≠ 0 := by
  simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply] at he
  by_cases h0 : p 0 = 0
  · have h1 : p 1 = 0 := by simpa [h0, pow_eq_zero_iff] using he
    have h2 : p 2 ≠ 0 := by
      intro h2
      apply hp
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact ⟨0, by simpa [equation_pderiv_zero, h0] using pow_ne_zero 2 h2⟩
  · by_cases h2 : p 2 = 0
    · refine ⟨1, ?_⟩
      intro hderiv
      rw [equation_pderiv_one] at hderiv
      let x : ℂ := p 1 / p 0
      have hx : p 0*x = p 1 := by dsimp only [x]; rw [mul_comm, div_mul_cancel₀ _ h0]
      rw [← hx] at hderiv he
      have hA : cubicA τ = -3*x^2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 h0)
        linear_combination -hderiv
      have hB : cubicB τ = 2*x^3 := by
        rw [h2, hA] at he
        apply mul_left_cancel₀ (pow_ne_zero 3 h0)
        linear_combination -he
      apply cubic_discriminant τ
      rw [hA, hB]
      ring
    · exact ⟨2, by rw [equation_pderiv_two]; exact mul_ne_zero (mul_ne_zero (by norm_num) h0) h2⟩

end FormalNeighborhoods.CubicPresentation