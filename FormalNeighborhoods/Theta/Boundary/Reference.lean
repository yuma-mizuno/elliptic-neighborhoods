module

public import FormalNeighborhoods.Theta.Boundary.Orbits

/-!
# Boundary orbits for the standard theta presentations

Every nonzero point in the Weierstrass, cubic, and quartic presentations is a scaled theta evaluation. This gives geometric boundary points in any presentation of the same theta ring.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial EllipticPoleBasis
open scoped PeriodPair

variable {d : Data} {r k : ℕ}

private theorem thetaOne_at_pole (τ : UpperHalfPlane) : thetaOne τ (pole τ) = 0 := by
  apply (thetaOne_zero_iff τ _).mpr
  simp

private theorem affine_scale (a b : ℂ) (hb : b ≠ 0) (n : ℕ) :
    (a/b) ^ n * b ^ n = a ^ n := by
  rw [← mul_pow,div_mul_cancel₀ _ hb]

namespace WeierstrassPresentation

private theorem coordinates_off (d : Data) (e : Degree) (hd : d.n = baseDegree e)
    {z : ℂ} (hz : thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) (i : Fin 3) :
    (thetaCone d e hd).x i z =
      thetaOne ⟨d.τ,d.hτ⟩ z ^ (baseDegree e * weights e i) *
        ![1,EllipticPoleBasis.X ⟨d.τ,d.hτ⟩ z,Y ⟨d.τ,d.hτ⟩ z] i := by
  rw [(thetaCone_coordinate_formulas d e hd).2]
  fin_cases i <;> simp [weights,monomialSection_apply _ _ _ _ _ hz,EllipticPoleBasis.monomial]

private theorem orbit_off (d : Data) (e : Degree) (hd : d.n = baseDegree e) (y : Fin 3 → ℂ)
    (h₀ : y 0 ≠ 0) (he : eval y ((thetaCone d e hd).R 0) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d e hd).w i * (thetaCone d e hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let u := y 1 / y 0 ^ xWeight e
  let v := y 2 / y 0 ^ yWeight e
  have hu : y 0 ^ xWeight e * u = y 1 := by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ h₀)]
  have hv : y 0 ^ yWeight e * v = y 2 := by
    rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ h₀)]
  have hC : v ^ 2 = u ^ 3 + cubicA τ * u + cubicB τ := by
    rw [thetaCone_relation_eval] at he
    rw [← hu,← hv] at he
    apply mul_left_cancel₀ (pow_ne_zero (2*yWeight e) h₀)
    cases e <;> norm_num only [xWeight,yWeight] at he ⊢
    all_goals
      dsimp only [τ]
      linear_combination he
  obtain ⟨z,hz,hX,hY⟩ := exists_elliptic_coordinates τ u v hC
  let a := thetaOne τ z ^ baseDegree e
  have ha : a ≠ 0 := pow_ne_zero _ hz
  refine ⟨z,y 0/a, div_ne_zero h₀ ha,funext fun i ↦ ?_⟩
  rw [(thetaCone_coordinate_formulas d e hd).1, coordinates_off d e hd hz]
  change y i = (y 0/a) ^ weights e i *
    (thetaOne τ z ^ (baseDegree e * weights e i) * ![1,EllipticPoleBasis.X τ z,Y τ z] i)
  rw [pow_mul,← mul_assoc,affine_scale _ _ ha,hX,hY]
  fin_cases i
  · simp [weights]
  · exact hu.symm
  · exact hv.symm

private theorem orbit_one_at_pole (d : Data) (hd : d.n = 1) (y : Fin 3 → ℂ)
    (hy : y ≠ 0) (h₀ : y 0 = 0) (he : eval y ((thetaCone d .one hd).R 0) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d .one hd).w i * (thetaCone d .one hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let z := pole τ
  let D := thetaCone d .one hd
  let x (i : Fin 3) := D.x i z
  have hz : thetaOne τ z = 0 := thetaOne_at_pole τ
  have hx₀ : x 0 = 0 := by
    change (thetaCone d .one hd).x 0 z = 0
    rw [(thetaCone_coordinate_formulas d .one hd).2]
    exact monomialSection_zero_at_pole τ 1 0 0 (by decide) hz
  have hx₁ : x 1 ≠ 0 := by
    change (thetaCone d .one hd).x 1 z ≠ 0
    rw [(thetaCone_coordinate_formulas d .one hd).2]
    exact monomialSection_ne_zero_at_pole τ 2 1 0 (by decide) hz
  have hx₂ : x 2 ≠ 0 := by
    change (thetaCone d .one hd).x 2 z ≠ 0
    rw [(thetaCone_coordinate_formulas d .one hd).2]
    exact monomialSection_ne_zero_at_pole τ 3 0 1 (by decide) hz
  have hC : ∀ a : Fin 3 → ℂ, a 0 = 0 → eval a (D.R 0) = 0 → a 2 ^ 2 = a 1 ^ 3 := by
    intro a ha he
    change eval a ((thetaCone d .one hd).R 0) = 0 at he
    rw [thetaCone_relation_eval d .one hd a] at he
    simp [ha,xWeight,yWeight] at he
    exact sub_eq_zero.mp he
  have hX : x 2 ^ 2 = x 1 ^ 3 := hC x hx₀ (by
    rw [← evaluate_functions_at D.x _ z]
    have h : eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x (D.R 0) = 0 := by
      apply RingHom.mem_ker.mp
      rw [D.presentation.1]
      exact Ideal.subset_span (Set.mem_range_self 0)
    rw [h,Pi.zero_apply])
  have hY := hC y h₀ he
  have hy₁ : y 1 ≠ 0 := by
    intro h₁
    have h₂ : y 2 = 0 := by
      rw [h₁,zero_pow (by decide)] at hY
      by_contra hn
      exact pow_ne_zero _ hn hY
    apply hy
    funext i
    fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  have hy₂ : y 2 ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hY
    exact pow_ne_zero _ hy₁ hY.symm
  let a := y 1 / x 1
  let b := y 2 / x 2
  have ha : a ≠ 0 := div_ne_zero hy₁ hx₁
  have hb : b ≠ 0 := div_ne_zero hy₂ hx₂
  have hab : b ^ 2 = a ^ 3 := by
    simp only [a,b,div_pow,hX,hY]
  let c := b/a
  have hc₂ : c ^ 2 = a := by
    rw [div_pow,hab,div_eq_iff (pow_ne_zero 2 ha)]
    ring
  have hc₃ : c ^ 3 = b := by
    rw [pow_succ,hc₂]
    dsimp only [c]
    rw [mul_comm,div_mul_cancel₀ _ ha]
  refine ⟨z,c,div_ne_zero hb ha,funext fun i ↦ ?_⟩
  change y i = c ^ (thetaCone d .one hd).w i * x i
  rw [(thetaCone_coordinate_formulas d .one hd).1]
  fin_cases i
  · change y 0 = c ^ 1 * x 0
    rw [hx₀,mul_zero,h₀]
  · change y 1 = c ^ 2 * x 1
    rw [hc₂,div_mul_cancel₀ _ hx₁]
  · change y 2 = c ^ 3 * x 2
    rw [hc₃,div_mul_cancel₀ _ hx₂]

private theorem orbit_two_at_pole (d : Data) (hd : d.n = 2) (y : Fin 3 → ℂ)
    (hy : y ≠ 0) (h₀ : y 0 = 0) (he : eval y ((thetaCone d .two hd).R 0) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d .two hd).w i * (thetaCone d .two hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let z := pole τ
  let D := thetaCone d .two hd
  let x (i : Fin 3) := D.x i z
  have hz : thetaOne τ z = 0 := thetaOne_at_pole τ
  have hx₀ : x 0 = 0 := by
    change (thetaCone d .two hd).x 0 z = 0
    rw [(thetaCone_coordinate_formulas d .two hd).2]
    exact monomialSection_zero_at_pole τ 2 0 0 (by decide) hz
  have hx₁ : x 1 ≠ 0 := by
    change (thetaCone d .two hd).x 1 z ≠ 0
    rw [(thetaCone_coordinate_formulas d .two hd).2]
    exact monomialSection_ne_zero_at_pole τ 2 1 0 (by decide) hz
  have hx₂ : x 2 = 0 := by
    change (thetaCone d .two hd).x 2 z = 0
    rw [(thetaCone_coordinate_formulas d .two hd).2]
    exact monomialSection_zero_at_pole τ 4 0 1 (by decide) hz
  have hy₂ : y 2 = 0 := by
    rw [thetaCone_relation_eval d .two hd y] at he
    simpa [h₀,xWeight,yWeight] using he
  have hy₁ : y 1 ≠ 0 := by
    intro h₁
    apply hy
    funext i
    fin_cases i <;> first | exact h₀ | exact h₁ | exact hy₂
  let c := y 1 / x 1
  refine ⟨z,c,div_ne_zero hy₁ hx₁,funext fun i ↦ ?_⟩
  change y i = c ^ (thetaCone d .two hd).w i * x i
  rw [(thetaCone_coordinate_formulas d .two hd).1]
  fin_cases i
  · change y 0 = c ^ 1 * x 0
    rw [hx₀,mul_zero,h₀]
  · change y 1 = c ^ 1 * x 1
    rw [pow_one,div_mul_cancel₀ _ hx₁]
  · change y 2 = c ^ 2 * x 2
    rw [hx₂,mul_zero,hy₂]

theorem exists_scaled_point (d : Data) (e : Degree) (hd : d.n = baseDegree e)
    (y : Fin 3 → ℂ) (hy : y ≠ 0) (he : ∀ j, eval y ((thetaCone d e hd).R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d e hd).w i * (thetaCone d e hd).x i z := by
  by_cases h : y 0 = 0
  · cases e
    · exact orbit_one_at_pole d hd y hy h (he 0)
    · exact orbit_two_at_pole d hd y hy h (he 0)
  · exact orbit_off d e hd y h (he 0)

end WeierstrassPresentation

namespace QuarticPresentation

private theorem coordinates_off (d : Data) (hd : d.n = 4) {z : ℂ}
    (hz : thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) (i : Fin 4) :
    (thetaCone d hd).x i z = thetaOne ⟨d.τ,d.hτ⟩ z ^ 4 *
      ![1,EllipticPoleBasis.X ⟨d.τ,d.hτ⟩ z,Y ⟨d.τ,d.hτ⟩ z, EllipticPoleBasis.X ⟨d.τ,d.hτ⟩ z ^ 2] i := by
  rw [(thetaCone_coordinate_formulas d hd).2]
  fin_cases i <;> simp [monomialSection_apply _ _ _ _ _ hz,EllipticPoleBasis.monomial]

private theorem orbit_off (d : Data) (hd : d.n = 4) (y : Fin 4 → ℂ) (h₀ : y 0 ≠ 0)
    (he : ∀ j, eval y ((thetaCone d hd).R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d hd).w i * (thetaCone d hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let u := y 1 / y 0
  let v := y 2 / y 0
  have hu : y 0 * u = y 1 := by rw [mul_comm,div_mul_cancel₀ _ h₀]
  have hv : y 0 * v = y 2 := by rw [mul_comm,div_mul_cancel₀ _ h₀]
  have h₁ := (thetaCone_relations_eval d hd y).1.symm.trans (he 0)
  have h₂ := (thetaCone_relations_eval d hd y).2.symm.trans (he 1)
  have h₃ : y 0 * u^2 = y 3 := by
    apply mul_left_cancel₀ h₀
    rw [← hu] at h₁
    linear_combination h₁
  have hC : v ^ 2 = u ^ 3 + cubicA τ * u + cubicB τ := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [← hu,← hv,← h₃] at h₂
    dsimp only [τ]
    linear_combination h₂
  obtain ⟨z,hz,hX,hY⟩ := exists_elliptic_coordinates τ u v hC
  let a := thetaOne τ z ^ 4
  have ha : a ≠ 0 := pow_ne_zero _ hz
  refine ⟨z,y 0/a, div_ne_zero h₀ ha,funext fun i ↦ ?_⟩
  rw [(thetaCone_coordinate_formulas d hd).1, coordinates_off d hd hz]
  change y i = (y 0/a) ^ 1 * (a * ![1,EllipticPoleBasis.X τ z,Y τ z, EllipticPoleBasis.X τ z ^ 2] i)
  rw [pow_one,← mul_assoc,div_mul_cancel₀ _ ha,hX,hY]
  fin_cases i
  · simp
  · exact hu.symm
  · exact hv.symm
  · exact h₃.symm

private theorem orbit_at_pole (d : Data) (hd : d.n = 4) (y : Fin 4 → ℂ) (hy : y ≠ 0)
    (h₀ : y 0 = 0) (he : ∀ j, eval y ((thetaCone d hd).R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d hd).w i * (thetaCone d hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let z := pole τ
  let x (i : Fin 4) := (thetaCone d hd).x i z
  have hz : thetaOne τ z = 0 := thetaOne_at_pole τ
  have hx₀ : x 0 = 0 := by
    change (thetaCone d hd).x 0 z = 0
    rw [(thetaCone_coordinate_formulas d hd).2]
    exact monomialSection_zero_at_pole τ 4 0 0 (by decide) hz
  have hx₁ : x 1 = 0 := by
    change (thetaCone d hd).x 1 z = 0
    rw [(thetaCone_coordinate_formulas d hd).2]
    exact monomialSection_zero_at_pole τ 4 1 0 (by decide) hz
  have hx₂ : x 2 = 0 := by
    change (thetaCone d hd).x 2 z = 0
    rw [(thetaCone_coordinate_formulas d hd).2]
    exact monomialSection_zero_at_pole τ 4 0 1 (by decide) hz
  have hx₃ : x 3 ≠ 0 := by
    change (thetaCone d hd).x 3 z ≠ 0
    rw [(thetaCone_coordinate_formulas d hd).2]
    exact monomialSection_ne_zero_at_pole τ 4 2 0 (by decide) hz
  have hy₁ : y 1 = 0 := by
    have h := (thetaCone_relations_eval d hd y).1.symm.trans (he 0)
    simpa [h₀] using h
  have hy₂ : y 2 = 0 := by
    have h := (thetaCone_relations_eval d hd y).2.symm.trans (he 1)
    simpa [h₀,hy₁] using h
  have hy₃ : y 3 ≠ 0 := by
    intro h₃
    apply hy
    funext i
    fin_cases i <;> first | exact h₀ | exact hy₁ | exact hy₂ | exact h₃
  refine ⟨z,y 3/x 3,div_ne_zero hy₃ hx₃,funext fun i ↦ ?_⟩
  rw [(thetaCone_coordinate_formulas d hd).1]
  change y i = (y 3/x 3) ^ 1 * x i
  rw [pow_one]
  fin_cases i
  · change y 0 = y 3/x 3 * x 0
    rw [h₀,hx₀,mul_zero]
  · change y 1 = y 3/x 3 * x 1
    rw [hy₁,hx₁,mul_zero]
  · change y 2 = y 3/x 3 * x 2
    rw [hy₂,hx₂,mul_zero]
  · exact (div_mul_cancel₀ _ hx₃).symm

theorem exists_scaled_point (d : Data) (hd : d.n = 4)
    (y : Fin 4 → ℂ) (hy : y ≠ 0) (he : ∀ j, eval y ((thetaCone d hd).R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d hd).w i * (thetaCone d hd).x i z := by
  by_cases h : y 0 = 0
  · exact orbit_at_pole d hd y hy h he
  · exact orbit_off d hd y h he

end QuarticPresentation

namespace CubicPresentation

theorem exists_scaled_point (d : Data) (hd : d.n = 3)
    (y : Fin 3 → ℂ) (hy : y ≠ 0) (he : ∀ j, eval y ((thetaCone d hd).R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ (thetaCone d hd).w i * (thetaCone d hd).x i z := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let p := Projectivization.mk ℂ y hy
  have hp : p ∈ TauCeti.complexProjectiveZeroLocus (fun _ : Unit ↦ equation τ) := by
    apply (TauCeti.complexProjectiveZeroLocus_mk_iff (d := fun _ ↦ 3)
      (fun _ ↦ equation_homogeneous τ) y hy).mpr
    intro j
    exact (congrArg (eval y) (thetaCone_equation d hd)).symm.trans (he 0)
  rw [← projectiveCoordinates_range τ] at hp
  obtain ⟨z,hz⟩ := hp
  have hEq : Projectivization.mk ℂ y hy =
      Projectivization.mk ℂ (fun i ↦ coordinates τ i z) (coordinates_baseFree τ z) := hz.symm
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hEq
  have hc' : c ≠ 0 := by
    intro h
    apply hy
    exact hc.symm.trans (by rw [h,zero_smul])
  refine ⟨z, c, hc', funext fun i ↦ ?_⟩
  rw [thetaCone_coordinates d hd]
  have hw : (thetaCone d hd).w = (1 : Fin 3 → ℕ) :=
    List.ofFn_injective (thetaCone_weights d hd).1
  rw [hw,Pi.one_apply,pow_one]
  exact (congrFun hc i).symm

end CubicPresentation

/-- Every nonzero point satisfying the cone relations is a weighted dilation of a theta
evaluation. -/
theorem ThetaCone.exists_scaled_point (D : ThetaCone d r k) (y : Fin r → ℂ)
    (hy : y ≠ 0) (he : ∀ j, eval y (D.R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ D.w i * D.x i z := by
  have hn := D.degree_le_four
  have hd : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
  rcases hd with hd | hd | hd | hd
  · exact D.exists_scaled_point_of_reference _ (WeierstrassPresentation.exists_scaled_point d .one hd) y hy he
  · exact D.exists_scaled_point_of_reference _ (WeierstrassPresentation.exists_scaled_point d .two hd) y hy he
  · exact D.exists_scaled_point_of_reference _ (CubicPresentation.exists_scaled_point d hd) y hy he
  · exact D.exists_scaled_point_of_reference _ (QuarticPresentation.exists_scaled_point d hd) y hy he

end FormalNeighborhoods
