module

public import FormalNeighborhoods.Analytic.Boundary.Jets
import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Boundary points of a weighted theta cone

The regular part of the theta cone is described by evaluation at a point of the elliptic curve and a nonzero scale. The fibres of evaluation record the lattice identifications.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial EllipticPoleBasis
open scoped PeriodPair

variable {d : Data} {r k r' k' : ℕ}

namespace ThetaCone

/-- The total generator weight equals the total relation weight of a theta cone. -/
theorem sum_generator_weights (D : ThetaCone d r k) : (∑ i, D.w i) = ∑ j, D.e j := by
  have compare {r' k' : ℕ} (D₀ : ThetaCone d r' k') (e : ℕ) (he : ∀ j, D₀.e j = e)
      (hi : LinearIndependent ℂ D₀.R) (hs : (∑ i, D₀.w i) = ∑ j, D₀.e j) :
      (∑ i, D.w i) = ∑ j, D.e j := by
    have h := D.sums_of_weights_eq_of_reference D₀ e he hi Nat.cast
    have h' : (∑ j, D.e j) + ∑ i, D₀.w i = (∑ i, D.w i) + ∑ j, D₀.e j := by
      exact_mod_cast h
    omega
  have hn := D.degree_le_four
  have hd : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
  rcases hd with hd | hd | hd | hd
  · let D₀ := WeierstrassPresentation.thetaCone d .one hd
    apply compare D₀ (D₀.e 0) (WeierstrassPresentation.thetaCone_common_degree d .one hd)
      (WeierstrassPresentation.thetaCone_relations_independent d .one hd)
    have hh := WeierstrassPresentation.thetaCone_weights d .one hd
    rcases hh with hh | hh
    · rw [← List.sum_ofFn, ← List.sum_ofFn, hh.2.1, hh.2.2]
      rfl
    · omega
  · let D₀ := WeierstrassPresentation.thetaCone d .two hd
    apply compare D₀ (D₀.e 0) (WeierstrassPresentation.thetaCone_common_degree d .two hd)
      (WeierstrassPresentation.thetaCone_relations_independent d .two hd)
    have hh := WeierstrassPresentation.thetaCone_weights d .two hd
    rcases hh with hh | hh
    · omega
    · rw [← List.sum_ofFn, ← List.sum_ofFn, hh.2.1, hh.2.2]
      rfl
  · let D₀ := CubicPresentation.thetaCone d hd
    apply compare D₀ 3 (CubicPresentation.thetaCone_common_degree d hd)
      (CubicPresentation.thetaCone_relations_independent d hd)
    obtain ⟨hw,he⟩ := CubicPresentation.thetaCone_weights d hd
    rw [← List.sum_ofFn, ← List.sum_ofFn, hw, he]
    rfl
  · let D₀ := QuarticPresentation.thetaCone d hd
    apply compare D₀ 2 (QuarticPresentation.thetaCone_common_degree d hd)
      (QuarticPresentation.thetaCone_relations_independent d hd)
    obtain ⟨hw,he⟩ := QuarticPresentation.thetaCone_weights d hd
    rw [← List.sum_ofFn, ← List.sum_ofFn, hw, he]
    rfl

private theorem eval_eq_of_vanishing (D : ThetaCone d r k) {y : Fin r → ℂ}
    (hy : ∀ j, eval y (D.R j) = 0) {p : MvPolynomial (Fin r) ℂ}
    (hp : aeval D.x p = 0) : eval y p = 0 := by
  have hI : Ideal.span (Set.range D.R) ≤ RingHom.ker (eval y) :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact RingHom.mem_ker.mpr (hy j))
  apply RingHom.mem_ker.mp
  apply hI
  rw [← D.presentation.1]
  exact RingHom.mem_ker.mpr hp

private theorem eval_scale {ι : Type*} [Fintype ι] (w : ι → ℕ) (c : ℂ) (v : ι → ℂ)
    {p : MvPolynomial ι ℂ} {m : ℕ} (hp : p.IsWeightedHomogeneous w m) :
    eval (fun i ↦ c ^ w i * v i) p = c ^ m * eval v p := by
  simpa only [aeval_eq_eval] using aeval_weighted_scale hp c v

private theorem eval_scale_theta (D : ThetaCone d r k) (c z : ℂ)
    {p : MvPolynomial (Fin r) ℂ} {m : ℕ} (hp : p.IsWeightedHomogeneous D.w m) :
    eval (fun i ↦ c ^ D.w i * D.x i z) p = c ^ m * aeval D.x p z := by
  rw [eval_scale D.w c _ hp]
  exact congrArg (fun z ↦ c ^ m * z) (evaluate_functions_at D.x p z).symm

/-- The description of nonzero boundary points as scaled theta evaluations is independent of the
chosen theta presentation. -/
theorem exists_scaled_point_of_reference (D : ThetaCone d r k) (D₀ : ThetaCone d r' k')
    (hD₀ : ∀ y : Fin r' → ℂ, y ≠ 0 → (∀ j, eval y (D₀.R j) = 0) →
      ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ D₀.w i * D₀.x i z)
    (y : Fin r → ℂ) (hy : y ≠ 0) (hR : ∀ j, eval y (D.R j) = 0) :
    ∃ z c, c ≠ 0 ∧ y = fun i ↦ c ^ D.w i * D.x i z := by
  have hP (i : Fin r') : ∃ p : MvPolynomial (Fin r) ℂ,
      p.IsWeightedHomogeneous D.w (D₀.w i) ∧ aeval D.x p = D₀.x i :=
    (D.presentation.2 _).ge (D₀.generator_mem i)
  have hQ (i : Fin r) : ∃ q : MvPolynomial (Fin r') ℂ,
      q.IsWeightedHomogeneous D₀.w (D.w i) ∧ aeval D₀.x q = D.x i :=
    (D₀.presentation.2 _).ge (D.generator_mem i)
  choose P hPw hPe using hP
  choose Q hQw hQe using hQ
  let y₀ (i : Fin r') := eval y (P i)
  have hPX (p : MvPolynomial (Fin r') ℂ) : aeval D.x (aeval P p) = aeval D₀.x p := by
    rw [comp_aeval_apply, funext hPe]
  have hPy (p : MvPolynomial (Fin r') ℂ) : eval y (aeval P p) = eval y₀ p := by
    simp only [← aeval_eq_eval, comp_aeval_apply, y₀]
  have he (i : Fin r) : eval y₀ (Q i) = y i := by
    have h := D.eval_eq_of_vanishing hR (p := aeval P (Q i) - MvPolynomial.X i)
      (by rw [map_sub,hPX,hQe,aeval_X,sub_self])
    simpa only [map_sub,hPy,eval_X,sub_eq_zero] using h
  have hy₀ : y₀ ≠ 0 := by
    intro h₀
    apply hy
    funext i
    rw [← he i,h₀]
    have hz := eval_scale D₀.w 0 (0 : Fin r' → ℂ) (hQw i)
    have hh : (fun i ↦ (0 : ℂ)^D₀.w i * (0 : Fin r' → ℂ) i) = 0 := by ext; simp
    rwa [hh,zero_pow (D.positive i).ne',zero_mul] at hz
  have hR₀ (j : Fin k') : eval y₀ (D₀.R j) = 0 := by
    rw [← hPy]
    apply D.eval_eq_of_vanishing hR
    rw [hPX]
    apply RingHom.mem_ker.mp
    change D₀.R j ∈ RingHom.ker (eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D₀.x)
    rw [D₀.presentation.1]
    exact Ideal.subset_span (Set.mem_range_self j)
  obtain ⟨z,c,hc,hzc⟩ := hD₀ y₀ hy₀ hR₀
  exact ⟨z,c,hc,funext fun i ↦ by
    rw [← he i,hzc,D₀.eval_scale_theta c z (hQw i),hQe]⟩

private theorem scaled_sections (D : ThetaCone d r k) {c z' z : ℂ}
    (h : (fun i ↦ D.x i z') = fun i ↦ c ^ D.w i * D.x i z)
    {m : ℕ} (s : ThetaPiece d m) : s.val z' = c ^ m * s.val z := by
  obtain ⟨p,hp,he⟩ := (D.presentation.2 m).ge s.property
  change aeval D.x p = s.val at he
  rw [← he]
  rw [show aeval D.x p z' = eval (fun i ↦ D.x i z') p from evaluate_functions_at D.x p z',
    h,D.eval_scale_theta c z hp]

end ThetaCone

theorem monomialSection_zero_at_pole (τ : UpperHalfPlane) (n i j : ℕ) (h : 2*i+3*j < n)
    {z : ℂ} (hz : thetaOne τ z = 0) :
    (monomialSection τ n i j (Nat.le_of_lt h)).val z = 0 := by
  have ha := (TauCeti.mem_thetaSections_iff.mp
    (monomialSection τ n i j (Nat.le_of_lt h)).property).1 z
  have ho : 0 < meromorphicOrderAt (monomialSection τ n i j (Nat.le_of_lt h)).val z := by
    rw [monomialSection_order _ _ _ _ _ hz]
    exact_mod_cast (show (0 : ℤ) < (n : ℤ) - (2 * i + 3 * j : ℕ) by omega)
  exact tendsto_nhds_unique ha.continuousAt.continuousWithinAt (tendsto_zero_of_meromorphicOrderAt_pos ho)

theorem monomialSection_ne_zero_at_pole (τ : UpperHalfPlane) (n i j : ℕ) (h : 2*i+3*j = n)
    {z : ℂ} (hz : thetaOne τ z = 0) :
    (monomialSection τ n i j h.le).val z ≠ 0 := by
  have ha := (TauCeti.mem_thetaSections_iff.mp (monomialSection τ n i j h.le).property).1.analyticAt z
  have ho : meromorphicOrderAt (monomialSection τ n i j h.le).val z = 0 := by
    rw [monomialSection_order _ _ _ _ _ hz]
    exact_mod_cast (show (n : ℤ) - (2*i+3*j : ℕ) = 0 by exact sub_eq_zero.mpr (congrArg (fun m : ℕ ↦ (m : ℤ)) h.symm))
  obtain ⟨a,ha',hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero ha.meromorphicAt ho
  rwa [tendsto_nhds_unique ha.continuousAt.continuousWithinAt hl]

theorem exists_elliptic_coordinates (τ : UpperHalfPlane) (x y : ℂ)
    (h : y ^ 2 = x ^ 3 + cubicA τ * x + cubicB τ) :
    ∃ z, thetaOne τ z ≠ 0 ∧ EllipticPoleBasis.X τ z = x ∧ Y τ z = y := by
  have he : τ.periodPair.weierstrassCurve.toAffine.Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄, PeriodPair.weierstrassCurve_a₆]
    simp only [← neg_div]
    change y^2 + 0*x*y + 0*y = x^3 + 0*x^2 + cubicA τ*x + cubicB τ
    simpa only [zero_mul,add_zero,zero_add] using h
  let Q : τ.periodPair.weierstrassCurve.toAffine.Point :=
    .some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp he)
  obtain ⟨w,hw⟩ := τ.periodPair.weierstrassPoint_surjective Q
  have hw₀ : w ∉ τ.periodPair.lattice := by
    intro hmem
    rw [τ.periodPair.weierstrassPoint_of_mem hmem] at hw
    simp [Q] at hw
  rw [τ.periodPair.weierstrassPoint_of_notMem hw₀] at hw
  have hh : τ.periodPair.weierstrassP w = x ∧ τ.periodPair.derivWeierstrassP w / 2 = y := by
    simpa only [Q, WeierstrassCurve.Affine.Point.some.injEq] using hw
  refine ⟨w + pole τ, ?_, ?_, ?_⟩
  · intro hn
    apply hw₀
    simpa only [add_sub_cancel_right] using (thetaOne_zero_iff τ _).mp hn
  · simpa only [EllipticPoleBasis.X,add_sub_cancel_right] using hh.1
  · simpa only [Y,add_sub_cancel_right] using hh.2

private theorem exists_thetaPiece_nonzero (d : Data) {m : ℕ} (hm : 3 ≤ m) (z : ℂ) :
    ∃ u : ThetaPiece d m, u.val z ≠ 0 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let N := d.n*m
  have hN : 3 ≤ N := hm.trans (Nat.le_mul_of_pos_left _ d.hn)
  by_cases hz : thetaOne τ z = 0
  · by_cases h : N%2 = 0
    · have h₀ : 2*(N/2)+3*0 = N := by omega
      exact ⟨monomialSection τ N (N/2) 0 h₀.le, monomialSection_ne_zero_at_pole _ _ _ _ h₀ hz⟩
    · have h₀ : 2*((N-3)/2)+3*1 = N := by omega
      exact ⟨monomialSection τ N ((N-3)/2) 1 h₀.le, monomialSection_ne_zero_at_pole _ _ _ _ h₀ hz⟩
  · refine ⟨monomialSection τ N 0 0 (by omega),?_⟩
    rw [monomialSection_apply _ _ _ _ _ hz]
    simpa only [EllipticPoleBasis.monomial,pow_zero,one_mul,mul_one,Pi.one_apply] using pow_ne_zero N hz

namespace ThetaCone

theorem point_nonzero (D : ThetaCone d r k) (z : ℂ) : (fun i ↦ D.x i z) ≠ 0 := by
  intro h
  obtain ⟨i,j,hij⟩ := D.tangent_minor z
  exact hij (by rw [congrFun h i, congrFun h j]; simp)

/-- Two theta evaluations agree after a nonzero weighted dilation exactly when their base points
and scales differ by a lattice transformation. -/
theorem point_fibers (D : ThetaCone d r k) (z z' c : ℂ) (hc : c ≠ 0) :
    ((fun i ↦ D.x i z') = fun i ↦ c ^ D.w i * D.x i z) ↔
      ∃ l, z' = d.shift l z ∧ c = d.factor l z := by
  constructor
  · intro h
    let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
    have hN : 3 ≤ d.n*3 := Nat.le_mul_of_pos_left _ d.hn
    have hlat : z'-z ∈ τ.periodPair.lattice := by
      have h₀ (p : ℂ) :
          (monomialSection τ (d.n*3) 0 0 (by omega)).val p = thetaOne τ p ^ (d.n*3) := by
        by_cases hp : thetaOne τ p = 0
        · rw [monomialSection_zero_at_pole _ _ _ _ (by omega) hp, hp, zero_pow (by omega)]
        · rw [monomialSection_apply _ _ _ _ _ hp]
          simp [EllipticPoleBasis.monomial]
      have hf₀ := D.scaled_sections h (m := 3) (monomialSection τ (d.n*3) 0 0 (by omega))
      change (monomialSection τ (d.n*3) 0 0 (by omega)).val z' =
        c ^ 3 * (monomialSection τ (d.n*3) 0 0 (by omega)).val z at hf₀
      rw [h₀,h₀] at hf₀
      by_cases hz : thetaOne τ z = 0
      · have hz' : thetaOne τ z' = 0 := by
          rw [hz,zero_pow (by omega),mul_zero] at hf₀
          by_contra hn
          exact pow_ne_zero _ hn hf₀
        have he := sub_mem ((thetaOne_zero_iff τ _).mp hz') ((thetaOne_zero_iff τ _).mp hz)
        convert he using 1; ring
      · have hz' : thetaOne τ z' ≠ 0 := by
          intro hh
          rw [hh,zero_pow (by omega)] at hf₀
          exact (mul_ne_zero (pow_ne_zero 3 hc) (pow_ne_zero _ hz)) hf₀.symm
        have hf₁ := D.scaled_sections h (m := 3) (monomialSection τ (d.n*3) 1 0 (by omega))
        have hf₂ := D.scaled_sections h (m := 3) (monomialSection τ (d.n*3) 0 1 (by omega))
        change (monomialSection τ (d.n*3) 1 0 (by omega)).val z' =
          c ^ 3 * (monomialSection τ (d.n*3) 1 0 (by omega)).val z at hf₁
        change (monomialSection τ (d.n*3) 0 1 (by omega)).val z' =
          c ^ 3 * (monomialSection τ (d.n*3) 0 1 (by omega)).val z at hf₂
        rw [monomialSection_apply _ _ _ _ _ hz',monomialSection_apply _ _ _ _ _ hz] at hf₁ hf₂
        simp only [EllipticPoleBasis.monomial,pow_zero,pow_one,mul_one,one_mul] at hf₁ hf₂
        have hX : EllipticPoleBasis.X τ z' = EllipticPoleBasis.X τ z := by
          apply mul_left_cancel₀ (pow_ne_zero (d.n*3) hz')
          rw [hf₁,hf₀,mul_assoc]
        have hY : Y τ z' = Y τ z := by
          apply mul_left_cancel₀ (pow_ne_zero (d.n*3) hz')
          rw [hf₂,hf₀,mul_assoc]
        have he : τ.periodPair.weierstrassPoint (z'-pole τ) = τ.periodPair.weierstrassPoint (z-pole τ) := by
          rw [τ.periodPair.weierstrassPoint_of_notMem ((thetaOne_zero_iff τ _).not.mp hz'),
            τ.periodPair.weierstrassPoint_of_notMem ((thetaOne_zero_iff τ _).not.mp hz),
            WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨hX,hY⟩
        convert (τ.periodPair.weierstrassPoint_eq_weierstrassPoint_iff.mp he) using 1; ring
    obtain ⟨a,b,hab⟩ := PeriodPair.mem_lattice.mp hlat
    have hl : z' = d.shift (b,a) z := by
      simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hab
      change z' = z + (b : ℂ) + (a : ℂ)*d.τ
      change (a : ℂ)*d.τ + (b : ℂ) = z'-z at hab
      linear_combination -hab
    have eqpow (m : ℕ) (hm : 3 ≤ m) : c ^ m = d.factor (b,a) z ^ m := by
      obtain ⟨s,hs⟩ := exists_thetaPiece_nonzero d hm z
      apply mul_right_cancel₀ hs
      rw [← D.scaled_sections h s,hl,(thetaPiece_mem_iff.mp s.property).2]
    refine ⟨(b,a),hl,?_⟩
    apply mul_right_cancel₀ (pow_ne_zero 3 (d.factor_nonzero (b,a) z))
    calc
      c * d.factor (b,a) z ^ 3 = c ^ 4 := by rw [← eqpow 3 (by decide)]; exact (pow_succ' c 3).symm
      _ = d.factor (b,a) z ^ 4 := eqpow 4 (by decide)
      _ = _ := pow_succ' _ _
  · rintro ⟨l,rfl,rfl⟩
    exact funext fun i ↦ (thetaPiece_mem_iff.mp (D.generator_mem i)).2 l z

end ThetaCone
end FormalNeighborhoods
