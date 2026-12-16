module

public import FormalNeighborhoods.Theta.Bracket.Euler
public import FormalNeighborhoods.Theta.Cubic.Geometry
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

/-!
# Nonvanishing tangent minors along the theta curve

The weighted Euler vector and the derivative of theta evaluation are linearly independent. A nonzero two-coordinate minor expresses this independence at every point.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open Filter MvPolynomial
open scoped PeriodPair Topology

variable {d : Data} {r k : ℕ}

private theorem first_deriv_ne_zero_of_order_one {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (ho : meromorphicOrderAt f z = 1) : deriv f z ≠ 0 := by
  have hh : analyticOrderAt f z = 1 := by
    have he := hf.meromorphicOrderAt_eq
    rw [ho] at he
    change 1 = ENat.map (fun n : ℕ ↦ (n : ℤ)) (analyticOrderAt f z) at he
    revert he
    cases analyticOrderAt f z with
    | top => simp
    | coe n =>
      intro hn
      change (1 : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) at hn
      have he : (1 : ℤ) = n := WithTop.coe_inj.mp hn
      exact_mod_cast he.symm
  have hfz : f z = 0 := by
    by_contra hn
    rw [analyticOrderAt_eq_zero.mpr (.inr hn)] at hh
    exact zero_ne_one hh
  intro hd
  have h2 : (2 : ℕ) ≤ analyticOrderAt f z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro i hi
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · simpa only [iteratedDeriv_zero] using hfz
    · simpa only [iteratedDeriv_one] using hd
  simp [hh] at h2

private theorem thetaPiece_first_jet (d : Data) (z : ℂ) :
    ∃ (f g : ThetaPiece d 3), f.val z * deriv g.val z - g.val z * deriv f.val z ≠ 0 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let N := d.n*3
  have hN : 3 ≤ N := by dsimp [N]; have := d.hn; omega
  by_cases hz : EllipticPoleBasis.thetaOne τ z = 0
  · have hs (r : ℕ) (hr : r ≤ N) (hr₁ : r ≠ 1) :
        ∃ B : ThetaPiece d 3, meromorphicOrderAt B.val z = ↑((N : ℤ)-r) := by
      have hinteger : ∃ i j : ℕ, 2*i+3*j = r := by
        by_cases h : r % 2 = 0
        · exact ⟨r/2, 0, by omega⟩
        · exact ⟨(r-3)/2, 1, by omega⟩
      obtain ⟨i,j,rfl⟩ := hinteger
      refine ⟨EllipticPoleBasis.monomialSection τ N i j hr, ?_⟩
      rw [EllipticPoleBasis.monomialSection_order _ _ _ _ _ hz]
      push_cast
      rfl
    obtain ⟨f,hf⟩ := hs N le_rfl (by omega)
    obtain ⟨g,hg⟩ := hs (N-1) (by omega) (by omega)
    have hEf := (thetaPiece_mem_iff.mp f.property).1.analyticAt z
    have hEg := (thetaPiece_mem_iff.mp g.property).1.analyticAt z
    have hf' : meromorphicOrderAt f.val z = 0 := by simpa only [sub_self, WithTop.coe_zero] using hf
    have hg' : meromorphicOrderAt g.val z = 1 := by
      rw [hg, Nat.cast_sub (show 1 ≤ N by omega)]
      simp
    have hF : f.val z ≠ 0 := by
      obtain ⟨r, hr, hl⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero hEf.meromorphicAt hf'
      rwa [tendsto_nhds_unique hEf.continuousAt.continuousWithinAt hl]
    have hG : g.val z = 0 := tendsto_nhds_unique hEg.continuousAt.continuousWithinAt
      (tendsto_zero_of_meromorphicOrderAt_pos (by rw [hg']; exact zero_lt_one))
    refine ⟨f,g,?_⟩
    rw [hG,zero_mul,sub_zero]
    exact mul_ne_zero hF (first_deriv_ne_zero_of_order_one hEg hg')
  · let t := EllipticPoleBasis.thetaOne τ
    let x := EllipticPoleBasis.X τ
    let y := EllipticPoleBasis.Y τ
    let f : ThetaPiece d 3 := EllipticPoleBasis.monomialSection τ N 0 0 (by omega)
    let gx : ThetaPiece d 3 := EllipticPoleBasis.monomialSection τ N 1 0 (by omega)
    let gy : ThetaPiece d 3 := EllipticPoleBasis.monomialSection τ N 0 1 (by omega)
    have ht : ∀ᶠ w in 𝓝 z, t w ≠ 0 := (EllipticPoleBasis.thetaOne_analytic τ z).continuousAt.eventually_ne hz
    have hf : f.val =ᶠ[𝓝 z] fun w ↦ t w ^ N := ht.mono fun w hw ↦ by
      simp only [f, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw, EllipticPoleBasis.monomial,
        Pi.mul_apply, pow_zero, Pi.one_apply, mul_one, t]
    have hgx : gx.val =ᶠ[𝓝 z] fun w ↦ t w ^ N * x w := ht.mono fun w hw ↦ by
      simp only [gx, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw, EllipticPoleBasis.monomial,
        Pi.mul_apply, pow_zero, pow_one, Pi.one_apply, mul_one, x, t]
    have hgy : gy.val =ᶠ[𝓝 z] fun w ↦ t w ^ N * y w := ht.mono fun w hw ↦ by
      simp only [gy, EllipticPoleBasis.monomialSection_apply _ _ _ _ _ hw, EllipticPoleBasis.monomial,
        Pi.mul_apply, pow_zero, pow_one, Pi.one_apply, one_mul, y, t]
    have hlocal {g : ThetaPiece d 3} {u : ℂ → ℂ} (hu : DifferentiableAt ℂ u z)
        (hg : g.val =ᶠ[𝓝 z] fun w ↦ t w ^ N * u w) (hdu : deriv u z ≠ 0) :
        f.val z * deriv g.val z - g.val z * deriv f.val z ≠ 0 := by
      rw [hf.self_of_nhds, hg.self_of_nhds, hg.deriv_eq, hf.deriv_eq]
      change t z ^ N * deriv ((t ^ N) * u) z - t z ^ N * u z * deriv (t ^ N) z ≠ 0
      rw [deriv_mul (((EllipticPoleBasis.thetaOne_analytic τ z).pow N).differentiableAt) hu]
      change t z ^ N * (deriv (fun w ↦ t w ^ N) z * u z + t z ^ N * deriv u z) -
        t z ^ N * u z * deriv (fun w ↦ t w ^ N) z ≠ 0
      have hN' : t z ^ N ≠ 0 := pow_ne_zero N hz
      have he : t z ^ N * (deriv (fun w ↦ t w ^ N) z * u z + t z ^ N * deriv u z) -
          t z ^ N * u z * deriv (fun w ↦ t w ^ N) z = (t z ^ N)^2 * deriv u z := by ring
      rw [he]
      exact mul_ne_zero (pow_ne_zero 2 hN') hdu
    by_cases hdx : deriv x z ≠ 0
    · exact ⟨f,gx,hlocal (EllipticPoleBasis.X_analytic_off τ hz).differentiableAt hgx hdx⟩
    · have hdx' : deriv x z = 2 * y z := deriv_X τ hz
      have hdy : deriv y z = 3*x z^2 + cubicA τ := deriv_Y τ hz
      have hy0 : y z = 0 := by
        rw [not_not, hdx', mul_eq_zero] at hdx
        exact hdx.resolve_left two_ne_zero
      have heq : y z ^ 2 = x z ^ 3 + cubicA τ * x z + cubicB τ := cubic_equation τ hz
      have hdy' : deriv y z ≠ 0 := by
        intro hh
        rw [hdy] at hh
        have hA : cubicA τ = -3*x z^2 := by linear_combination hh
        have hB : cubicB τ = 2*x z^3 := by
          rw [hy0,hA] at heq
          linear_combination -heq
        apply cubic_discriminant τ
        rw [hA,hB]
        ring
      exact ⟨f,gy,hlocal (EllipticPoleBasis.Y_analytic_off τ hz).differentiableAt hgy hdy'⟩

/-- In a theta presentation, the Euler and base directions are independent at every point. -/
theorem ThetaCone.tangent_minor (D : ThetaCone d r k) (z : ℂ) :
    ∃ i j : Fin r, (D.w i : ℂ) * D.x i z * deriv (D.x j) z -
      (D.w j : ℂ) * D.x j z * deriv (D.x i) z ≠ 0 := by
  classical
  by_contra! h
  let ev := eval₂Hom (algebraMap ℂ (ℂ → ℂ)) D.x
  obtain ⟨f,g,hfg⟩ := thetaPiece_first_jet d z
  have hf' (u : ThetaPiece d 3) : ∃ p : MvPolynomial (Fin r) ℂ,
      p.IsWeightedHomogeneous D.w 3 ∧ ev p = u.val := (D.presentation.2 3).ge u.property
  have hNZ : ∃ i : Fin r, (D.w i : ℂ) * D.x i z ≠ 0 := by
    by_contra! hn
    have hV (u : ThetaPiece d 3) : u.val z = 0 := by
      obtain ⟨p,hp,he⟩ := hf' u
      have hz := evaluatedEuler D.x hp z
      simp only [hn,zero_mul,Finset.sum_const_zero] at hz
      change 0 = (3 : ℂ) * ev p z at hz
      rw [he] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)
    exact hfg (by simp [hV f,hV g])
  obtain ⟨i,hi⟩ := hNZ
  let c := deriv (D.x i) z / ((D.w i : ℂ) * D.x i z)
  have hc (j : Fin r) : deriv (D.x j) z = c * ((D.w j : ℂ) * D.x j z) := by
    apply mul_left_cancel₀ hi
    calc
      _ = ((D.w j : ℂ) * D.x j z) * deriv (D.x i) z := sub_eq_zero.mp (h i j)
      _ = _ := by
        have he : c * ((D.w i : ℂ) * D.x i z) = deriv (D.x i) z := div_mul_cancel₀ _ hi
        rw [← he]
        ring
  have hDeriv (u : ThetaPiece d 3) : deriv u.val z = c * 3 * u.val z := by
    obtain ⟨p,hp,he⟩ := hf' u
    have hx (j : Fin r) := (thetaPiece_mem_iff.mp (D.generator_mem j)).1
    have hz := congrFun (deriv_eval_functions D.x hx p) z
    change deriv (ev p) z = _ at hz
    rw [he] at hz
    rw [hz]
    simp only [evaluatedGradient, Finset.sum_apply, Pi.mul_apply, hc]
    calc
      _ = c * ∑ i, (D.w i : ℂ) * D.x i z * ev (pderiv i p) z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [evaluatedEuler D.x hp z, he]; ring
  exact hfg (by rw [hDeriv f, hDeriv g]; ring)

end FormalNeighborhoods
