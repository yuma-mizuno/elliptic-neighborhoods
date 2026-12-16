module

public import FormalNeighborhoods.Theta.Bracket.Span
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# The last two pole orders in the span of brackets
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis Filter
open scoped PeriodPair Topology

private abbrev upper (d : Data) : UpperHalfPlane := ⟨d.τ, d.hτ⟩

/-- The coefficient of the linear term in the short Weierstrass equation associated with the
lattice. -/
abbrev cubicA (τ : UpperHalfPlane) : ℂ := -τ.periodPair.g₂ / 4
/-- The constant coefficient in the short Weierstrass equation associated with the lattice. -/
abbrev cubicB (τ : UpperHalfPlane) : ℂ := -τ.periodPair.g₃ / 4

theorem cubic_discriminant (τ : UpperHalfPlane) :
    4*cubicA τ ^ 3 + 27*cubicB τ ^ 2 ≠ 0 := by
  have h := τ.periodPair.weierstrassCurve_Δ_ne_zero
  rw [PeriodPair.weierstrassCurve_Δ] at h
  intro he
  apply h
  dsimp only [cubicA, cubicB] at he
  linear_combination -16 * he

theorem deriv_X (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (X τ) z = 2 * Y τ z := by
  have h := ((τ.periodPair.hasDerivAt_weierstrassP ((thetaOne_zero_iff τ z).not.mp hz)).comp z
    (show HasDerivAt (fun w : ℂ ↦ w - pole τ) 1 z from (hasDerivAt_id z).sub_const _)).deriv
  have h' : deriv (X τ) z = ℘'[τ.periodPair] (z-pole τ) := by
    change deriv (fun w ↦ ℘[τ.periodPair] (w - pole τ)) z = _
    simpa only [Function.comp_def, mul_one] using h
  rw [h', Y]
  ring

theorem deriv_Y (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (Y τ) z = 3 * X τ z ^ 2 + cubicA τ := by
  have h := (((τ.periodPair.hasDerivAt_derivWeierstrassP ((thetaOne_zero_iff τ z).not.mp hz)).comp z
    (show HasDerivAt (fun w : ℂ ↦ w - pole τ) 1 z from (hasDerivAt_id z).sub_const _)).div_const (2 : ℂ)).deriv
  rw [show (Y τ) = (fun w ↦ ℘'[τ.periodPair] (w - pole τ) / 2) from rfl]
  change deriv (fun w ↦ ℘'[τ.periodPair] (w - pole τ) / 2) z =
    3 * ℘[τ.periodPair] (z-pole τ)^2 + cubicA τ
  rw [show deriv (fun w ↦ ℘'[τ.periodPair] (w-pole τ)/2) z =
    (6 * ℘[τ.periodPair] (z-pole τ)^2 - τ.periodPair.g₂ / 2) / 2 from
      by simpa only [Function.comp_def, mul_one] using h]
  unfold cubicA
  ring

theorem cubic_equation (τ : UpperHalfPlane) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    Y τ z ^ 2 = X τ z ^ 3 + cubicA τ * X τ z + cubicB τ := by
  simp only [X, Y, cubicA, cubicB]
  linear_combination τ.periodPair.derivWeierstrassP_sq (z-pole τ)
    ((thetaOne_zero_iff τ z).not.mp hz) / 4

private def rawBracketSection {d : Data} {m : ℕ} (hm : 2 ≤ m)
    (f : ThetaPiece d 1) (g : ThetaPiece d (m-1)) : thetaBracketSpan d m := by
  have ha : 1 + (m-1) = m := by omega
  let B : ThetaPiece d m := ⟨thetaBracket 1 (m-1) f.val g.val, by
    simpa only [ha] using thetaBracket_mem f g⟩
  exact ⟨B, Submodule.subset_span ⟨1, m-1, f, g, by omega, by omega, ha, rfl⟩⟩

private theorem liftMono_le_left (d : Data) {i j : ℕ} (h : 2*i+3*j ≤ d.n) :
    2*i+3*j ≤ d.n * 1 := by simpa

private theorem liftMono_le_right (d : Data) {m i j : ℕ} (hm : 2 ≤ m) (h : 2*i+3*j ≤ d.n) :
    2*i+3*j ≤ d.n * (m-1) :=
  h.trans (by simpa using Nat.mul_le_mul_left d.n (show 1 ≤ m-1 by omega))

private def liftedMono (d : Data) (q i j : ℕ) (h : 2*i+3*j ≤ d.n*q) : ThetaPiece d q :=
  monomialSection (upper d) (d.n*q) i j h

private def wronskianSection (d : Data) (m : ℕ) (hm : 2 ≤ m) {i j k l : ℕ}
    (hf : 2*i+3*j ≤ d.n) (hg : 2*k+3*l ≤ d.n) : thetaBracketSpan d m :=
  (kappa / (m : ℂ)) •
    (rawBracketSection hm (liftedMono d 1 k l (liftMono_le_left d hg))
      (liftedMono d (m-1) i j (liftMono_le_right d hm hf)) -
    rawBracketSection hm (liftedMono d 1 i j (liftMono_le_left d hf))
      (liftedMono d (m-1) k l (liftMono_le_right d hm hg)))

private theorem deriv_thetaOne_pow (τ : UpperHalfPlane) (n : ℕ) (z : ℂ) (hz : thetaOne τ z ≠ 0) :
    deriv (fun w ↦ thetaOne τ w ^ n) z = (n : ℂ) * thetaOne τ z ^ n * (deriv (thetaOne τ) z / thetaOne τ z) := by
  change deriv (thetaOne τ ^ n) z = _
  rw [((thetaOne_analytic τ z).differentiableAt.hasDerivAt.pow n).deriv]
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp

private theorem liftedMono_deriv (d : Data) (q i j : ℕ) (h : 2*i+3*j ≤ d.n*q) {z : ℂ}
    (hz : thetaOne (upper d) z ≠ 0) :
    deriv (monomialSection (upper d) (d.n*q) i j h).val z =
      thetaOne (upper d) z ^ (d.n*q) *
        (deriv (monomial (upper d) i j) z +
          ((d.n*q : ℕ) : ℂ) * (deriv (thetaOne (upper d)) z / thetaOne (upper d) z) *
            monomial (upper d) i j z) := by
  let τ := upper d
  have hE : (monomialSection τ (d.n*q) i j h).val =ᶠ[𝓝 z]
      fun w ↦ thetaOne τ w ^ (d.n*q) * monomial τ i j w := by
    filter_upwards [(thetaOne_analytic τ z).continuousAt.eventually_ne hz] with w hw
    exact monomialSection_apply τ (d.n*q) i j h hw
  rw [hE.deriv_eq]
  have hd : HasDerivAt (fun w : ℂ ↦ thetaOne τ w ^ (d.n*q))
      (((d.n*q : ℕ) : ℂ) * thetaOne τ z ^ (d.n*q) * (deriv (thetaOne τ) z / thetaOne τ z)) z := by
    rw [← deriv_thetaOne_pow τ _ z hz]
    exact ((thetaOne_analytic τ z).differentiableAt.pow _).hasDerivAt
  rw [(hd.fun_mul (monomial_analytic_off τ i j hz).differentiableAt.hasDerivAt).deriv]
  ring

private theorem wronskianSection_apply (d : Data) (m : ℕ) (hm : 2 ≤ m) {i j k l : ℕ}
    (hf : 2*i+3*j ≤ d.n) (hg : 2*k+3*l ≤ d.n) {z : ℂ} (hz : thetaOne (upper d) z ≠ 0) :
    (wronskianSection d m hm hf hg).val.val z =
      thetaOne (upper d) z ^ (d.n*m) *
        (monomial (upper d) i j z * deriv (monomial (upper d) k l) z -
          monomial (upper d) k l z * deriv (monomial (upper d) i j) z) := by
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (d.n*m) = d.n + d.n*(m-1) := by
    rw [add_comm d.n, ← Nat.mul_succ]
    congr 1
    omega
  simp only [wronskianSection, rawBracketSection, Submodule.coe_sub,
    liftedMono, thetaBracket, SetLike.val_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [liftedMono_deriv _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz, Nat.mul_one,
    Nat.cast_one, one_mul, hq, pow_add, Nat.cast_sub (show 1 ≤ m by omega)]
  field_simp
  ring

theorem deriv_monomial (τ : UpperHalfPlane) (i j : ℕ) {z : ℂ} (hz : thetaOne τ z ≠ 0) :
    deriv (monomial τ i j) z =
      ((i : ℂ) * X τ z ^ (i-1) * (2 * Y τ z)) * Y τ z ^ j +
        X τ z ^ i * ((j : ℂ) * Y τ z ^ (j-1) * (3 * X τ z ^ 2 + cubicA τ)) := by
  have hx := (X_analytic_off τ hz).differentiableAt.hasDerivAt
  have hy := (Y_analytic_off τ hz).differentiableAt.hasDerivAt
  rw [deriv_X τ hz] at hx
  rw [deriv_Y τ hz] at hy
  exact ((hx.pow i).mul (hy.pow j)).deriv

private def low1 (d : Data) (m : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ d.n) : thetaBracketSpan d m :=
  wronskianSection d m hm (i := 0) (j := 0) (k := 1) (l := 1) (by omega) (by omega) -
    (5 : ℂ) • wronskianSection d m hm (i := 1) (j := 0) (k := 0) (l := 1) (by omega) (by omega)

private def low2 (d : Data) (m : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ d.n) : thetaBracketSpan d m :=
  (3 : ℂ) • wronskianSection d m hm (i := 0) (j := 1) (k := 2) (l := 0) (by omega) (by omega) -
    wronskianSection d m hm (i := 1) (j := 0) (k := 1) (l := 1) (by omega) (by omega) -
    (8*cubicA (upper d)/3) •
      wronskianSection d m hm (i := 0) (j := 0) (k := 0) (l := 1) (by omega) (by omega)

private theorem low1_apply (d : Data) (m : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ d.n) {z : ℂ}
    (hz : thetaOne (upper d) z ≠ 0) :
    (low1 d m hm hn).val.val z = thetaOne (upper d) z ^ (d.n*m) *
      (8*cubicA (upper d) * X (upper d) z + 12*cubicB (upper d)) := by
  simp only [low1, Submodule.coe_sub, SetLike.val_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wronskianSection_apply _ _ _ _ _ hz]
  simp only [deriv_monomial _ _ _ hz]
  norm_num [monomial]
  linear_combination 12 * thetaOne (upper d) z ^ (d.n*m) * cubic_equation (upper d) hz

private theorem low2_apply (d : Data) (m : ℕ) (hm : 2 ≤ m) (hn : 5 ≤ d.n) {z : ℂ}
    (hz : thetaOne (upper d) z ≠ 0) :
    (low2 d m hm hn).val.val z = thetaOne (upper d) z ^ (d.n*m) *
      (12*cubicB (upper d) * X (upper d) z - (8/3)*cubicA (upper d)^2) := by
  simp only [low2, Submodule.coe_sub, SetLike.val_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wronskianSection_apply _ _ _ _ _ hz]
  simp only [deriv_monomial _ _ _ hz]
  norm_num [monomial]
  linear_combination 12 * thetaOne (upper d) z ^ (d.n*m) * X (upper d) z * cubic_equation (upper d) hz

private theorem low_orders_of_rows (d : Data) (m : ℕ) (hm : 2 ≤ m)
    (B₁ B₂ : thetaBracketSpan d m) (α β γ δ : ℂ) (hd : α*δ - β*γ ≠ 0)
    (hB₁ : ∀ {z : ℂ}, thetaOne (upper d) z ≠ 0 →
      B₁.val.val z = thetaOne (upper d) z ^ (d.n*m) * (α*X (upper d) z + β))
    (hB₂ : ∀ {z : ℂ}, thetaOne (upper d) z ≠ 0 →
      B₂.val.val z = thetaOne (upper d) z ^ (d.n*m) * (γ*X (upper d) z + δ)) :
    (∃ B ∈ thetaBracketSpan d m, meromorphicOrderAt B.val (pole (upper d)) =
      ((d.n*m : ℕ) : WithTop ℤ)) ∧
    (∃ B ∈ thetaBracketSpan d m, meromorphicOrderAt B.val (pole (upper d)) =
      ↑(((d.n*m : ℕ) : ℤ)-2)) := by
  let τ := upper d
  let det := α*δ - β*γ
  have hdet : det ≠ 0 := hd
  let C : thetaBracketSpan d m := det⁻¹ • (α • B₂ - γ • B₁)
  let P : thetaBracketSpan d m := det⁻¹ • (δ • B₁ - β • B₂)
  have hc : 2*0+3*0 ≤ d.n*m := by omega
  have hx : 2*1+3*0 ≤ d.n*m :=
    (show 2*1+3*0 ≤ 1*2 by decide).trans (Nat.mul_le_mul d.hn hm)
  constructor
  · refine ⟨C.val, C.property, ?_⟩
    have he : C.val.val =ᶠ[𝓝[≠] pole τ] (monomialSection τ (d.n*m) 0 0 hc).val := by
      filter_upwards [thetaOne_eventually_ne_zero τ (pole τ)] with z hz
      simp only [C, Submodule.coe_sub, SetLike.val_smul,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hB₁ hz, hB₂ hz,
        monomialSection_apply _ _ _ _ _ hz, monomial, Pi.mul_apply, pow_zero, Pi.one_apply, mul_one]
      change det⁻¹ * (α * (thetaOne τ z ^ (d.n*m) * (γ*X τ z + δ)) -
        γ * (thetaOne τ z ^ (d.n*m) * (α*X τ z + β))) = thetaOne τ z ^ (d.n*m)
      field_simp
      unfold det
      ring
    rw [meromorphicOrderAt_congr he, monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
    norm_cast
  · refine ⟨P.val, P.property, ?_⟩
    have he : P.val.val =ᶠ[𝓝[≠] pole τ] (monomialSection τ (d.n*m) 1 0 hx).val := by
      filter_upwards [thetaOne_eventually_ne_zero τ (pole τ)] with z hz
      simp only [P, Submodule.coe_sub, SetLike.val_smul,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hB₁ hz, hB₂ hz,
        monomialSection_apply _ _ _ _ _ hz, monomial, Pi.mul_apply, pow_one, pow_zero, Pi.one_apply, mul_one]
      change det⁻¹ * (δ * (thetaOne τ z ^ (d.n*m) * (α*X τ z + β)) -
        β * (thetaOne τ z ^ (d.n*m) * (γ*X τ z + δ))) = thetaOne τ z ^ (d.n*m) * X τ z
      field_simp
      unfold det
      ring
    rw [meromorphicOrderAt_congr he, monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
    norm_num

/-- Every theta section of height at least two is spanned by brackets when the base degree is at least five. -/
theorem thetaBracketSpan_eq_top_of_five_le (d : Data) {m : ℕ} (hn : 5 ≤ d.n) (hm : 2 ≤ m) :
    thetaBracketSpan d m = ⊤ := by
  let τ := upper d
  have hd : (8*cubicA τ) * (-((8/3)*cubicA τ^2)) - (12*cubicB τ)*(12*cubicB τ) ≠ 0 := by
    rw [show (8*cubicA τ) * (-((8/3)*cubicA τ^2)) - (12*cubicB τ)*(12*cubicB τ) =
      -(16/3)*(4*cubicA τ^3 + 27*cubicB τ^2) by ring]
    exact mul_ne_zero (by norm_num) (cubic_discriminant τ)
  obtain ⟨h0, h2⟩ := low_orders_of_rows d m hm (low1 d m hm hn) (low2 d m hm hn)
    _ _ _ _ hd (low1_apply d m hm hn) (by intro z hz; simpa only [sub_eq_add_neg] using low2_apply d m hm hn hz)
  exact thetaBracketSpan_eq_top_of_low_orders d hm (Or.inr hn) h0 h2

theorem finrank_poissonQuotient_eq_zero_of_five_le (d : Data) {m : ℕ} (hn : 5 ≤ d.n) (hm : 2 ≤ m) :
    Module.finrank ℂ (PoissonQuotient d m) = 0 := by
  have : Subsingleton (PoissonQuotient d m) :=
    Submodule.Quotient.subsingleton_iff.mpr (thetaBracketSpan_eq_top_of_five_le d hn hm)
  exact Module.finrank_zero_of_subsingleton

private def weightedMonoBracket (d : Data) {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=m)
    {i j k l : ℕ} (hf : 2*i+3*j ≤ d.n*a) (hg : 2*k+3*l ≤ d.n*b) : thetaBracketSpan d m := by
  let f := liftedMono d a i j hf
  let g := liftedMono d b k l hg
  let W : ThetaPiece d m := ⟨thetaBracket a b f.val g.val, by
    simpa only [hab] using thetaBracket_mem f g⟩
  exact kappa • (⟨W, Submodule.subset_span ⟨a, b, f, g, ha, hb, hab, rfl⟩⟩ : thetaBracketSpan d m)

private theorem weightedMonoBracket_apply (d : Data) {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=m)
    {i j k l : ℕ} (hf : 2*i+3*j ≤ d.n*a) (hg : 2*k+3*l ≤ d.n*b) {z : ℂ}
    (hz : thetaOne (upper d) z ≠ 0) :
    (weightedMonoBracket d ha hb hab hf hg).val.val z =
      thetaOne (upper d) z ^ (d.n*m) *
        (b * monomial (upper d) k l z * deriv (monomial (upper d) i j) z -
          a * monomial (upper d) i j z * deriv (monomial (upper d) k l) z) := by
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hq : d.n*m = d.n*a + d.n*b := by rw [← Nat.mul_add, hab]
  simp only [weightedMonoBracket, liftedMono, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, thetaBracket]
  simp only [liftedMono_deriv _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz, hq, pow_add]
  field_simp
  push_cast
  ring

theorem thetaBracket_monomial_apply (d : Data) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {i j k l : ℕ} (hf : 2*i+3*j ≤ d.n*a) (hg : 2*k+3*l ≤ d.n*b) {z : ℂ}
    (hz : thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) :
    thetaBracket a b (monomialSection ⟨d.τ,d.hτ⟩ (d.n*a) i j hf).val
      (monomialSection ⟨d.τ,d.hτ⟩ (d.n*b) k l hg).val z =
      thetaOne ⟨d.τ,d.hτ⟩ z ^ (d.n*(a+b)) *
        (b * monomial ⟨d.τ,d.hτ⟩ k l z * deriv (monomial ⟨d.τ,d.hτ⟩ i j) z -
          a * monomial ⟨d.τ,d.hτ⟩ i j z * deriv (monomial ⟨d.τ,d.hτ⟩ k l) z) / kappa := by
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h := weightedMonoBracket_apply d ha hb rfl hf hg hz
  apply (eq_div_iff hk).mpr
  have he := h
  change kappa * thetaBracket a b (monomialSection ⟨d.τ,d.hτ⟩ (d.n*a) i j hf).val
      (monomialSection ⟨d.τ,d.hτ⟩ (d.n*b) k l hg).val z = _ at he
  simpa only [mul_comm kappa] using he

/-- Two low-order rows from a split with poles of orders two and five available. -/
theorem thetaBracketSpan_eq_top_of_low_capacity (d : Data) {m a : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (ham : a < m) (hleft : 2 ≤ d.n*a) (hright : 5 ≤ d.n*(m-a))
    (hseven : 2*(m : ℤ) = 7*a ∨ 7 ≤ d.n*(m-1)) : thetaBracketSpan d m = ⊤ := by
  let b := m-a
  let τ := upper d
  let A := cubicA τ
  let B := cubicB τ
  have hb : 0 < b := by omega
  have hab : a+b=m := by omega
  have h1 : 0 < m-1 := by omega
  have h1m : 1 + (m-1) = m := by omega
  have hfive : 5 ≤ d.n*(m-1) := hright.trans (Nat.mul_le_mul_left _ (by omega))
  have hcast : ((b : ℕ) : ℂ) = (m : ℂ) - (a : ℂ) := by
    have he := congrArg (fun n : ℕ ↦ (n : ℂ)) hab
    push_cast at he
    linear_combination he
  let R₀ := weightedMonoBracket d (by decide : 0 < 1) h1 h1m
    (i := 0) (j := 0) (k := 1) (l := 1) (by omega) (by omega)
  let R₁ := weightedMonoBracket d ha hb hab
    (i := 1) (j := 0) (k := 0) (l := 1) (by omega) (by change 3 ≤ d.n*(m-a); omega)
  let R₂ := weightedMonoBracket d ha hb hab
    (i := 1) (j := 0) (k := 1) (l := 1) (by omega) (by exact hright)
  let R₄ := weightedMonoBracket d (by decide : 0 < 1) h1 h1m
    (i := 0) (j := 0) (k := 0) (l := 1) (by omega) (by omega)
  have hR₀ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      R₀.val.val z = thetaOne τ z ^ (d.n*m) * (-(5*X τ z^3 + 3*A*X τ z + 2*B)) := by
    dsimp only [R₀]
    rw [weightedMonoBracket_apply _ _ _ _ _ _ hz]
    simp only [deriv_monomial (upper d) _ _ hz]
    norm_num [monomial]
    linear_combination -2 * thetaOne τ z ^ (d.n*m) * cubic_equation τ hz
  have hR₁ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      R₁.val.val z = thetaOne τ z ^ (d.n*m) *
        ((2*m-5*a)*X τ z^3 + (2*m-3*a)*A*X τ z + (2*m-2*a)*B) := by
    dsimp only [R₁]
    rw [weightedMonoBracket_apply _ _ _ _ _ _ hz]
    simp only [deriv_monomial (upper d) _ _ hz]
    norm_num [monomial, hcast]
    linear_combination 2 * ((m : ℂ)-a) * thetaOne τ z ^ (d.n*m) * cubic_equation τ hz
  have hR₂ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      R₂.val.val z = thetaOne τ z ^ (d.n*m) *
        ((2*m-7*a)*X τ z^4 + (2*m-5*a)*A*X τ z^2 + (2*m-4*a)*B*X τ z) := by
    dsimp only [R₂]
    rw [weightedMonoBracket_apply _ _ _ _ _ _ hz]
    simp only [deriv_monomial (upper d) _ _ hz]
    norm_num [monomial, hcast]
    linear_combination 2 * ((m : ℂ)-2*a) * thetaOne τ z ^ (d.n*m) * X τ z * cubic_equation τ hz
  have hR₄ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      R₄.val.val z = thetaOne τ z ^ (d.n*m) * (-(3*X τ z^2 + A)) := by
    dsimp only [R₄]
    rw [weightedMonoBracket_apply _ _ _ _ _ _ hz]
    simp only [deriv_monomial (upper d) _ _ hz]
    norm_num [monomial, A]
    ring
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : thetaBracketSpan d m, ∀ {z : ℂ}, thetaOne τ z ≠ 0 →
      R₃.val.val z = ((2*m-7*a)/7 : ℂ) * thetaOne τ z ^ (d.n*m) *
        (-(7*X τ z^4 + 5*A*X τ z^2 + 4*B*X τ z)) := by
    rcases hseven with h7 | h7
    · have h7' : (2 : ℂ)*m = 7*a := by exact_mod_cast h7
      refine ⟨0, fun {z} hz ↦ ?_⟩
      simp [h7']
    · refine ⟨((2*m-7*a)/7 : ℂ) • weightedMonoBracket d (by decide : 0 < 1) h1 h1m
        (i := 0) (j := 0) (k := 2) (l := 1) (by omega) (by omega), fun {z} hz ↦ ?_⟩
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, weightedMonoBracket_apply _ _ _ _ _ _ hz,
        deriv_monomial (upper d) _ _ hz]
      norm_num [monomial]
      linear_combination -4 * ((2*m-7*a)/7 : ℂ) * thetaOne τ z ^ (d.n*m) * X τ z * cubic_equation τ hz
  let V₁ := (5/(m : ℂ)) • (R₁ + ((2*m-5*a)/5 : ℂ) • R₀)
  let V₂ := (7/(2*(m : ℂ))) • (R₂ + R₃) + ((2/3)*A) • R₄
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV₁ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      V₁.val.val z = thetaOne τ z ^ (d.n*m) * ((4*A)*X τ z + 6*B) := by
    simp only [V₁, SetLike.val_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hR₁ hz, hR₀ hz]
    field_simp
    ring
  have hV₂ {z : ℂ} (hz : thetaOne τ z ≠ 0) :
      V₂.val.val z = thetaOne τ z ^ (d.n*m) * ((3*B)*X τ z + (-((2/3)*A^2))) := by
    simp only [V₂, SetLike.val_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      hR₂ hz, hR₃ hz, hR₄ hz]
    field_simp
    ring
  have hd : (4*A)*(-((2/3)*A^2)) - (6*B)*(3*B) ≠ 0 := by
    rw [show (4*A)*(-((2/3)*A^2)) - (6*B)*(3*B) = -(2/3)*(4*A^3 + 27*B^2) by ring]
    exact mul_ne_zero (by norm_num) (cubic_discriminant τ)
  obtain ⟨h0, h2⟩ := low_orders_of_rows d m (by omega) V₁ V₂ _ _ _ _ hd hV₁ hV₂
  exact thetaBracketSpan_eq_top_of_low_orders d (by omega) (Or.inl hm) h0 h2

theorem finrank_poissonQuotient_eq_zero_of_low_capacity (d : Data) {m a : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (ham : a < m) (hleft : 2 ≤ d.n*a) (hright : 5 ≤ d.n*(m-a))
    (hseven : 2*(m : ℤ) = 7*a ∨ 7 ≤ d.n*(m-1)) :
    Module.finrank ℂ (PoissonQuotient d m) = 0 := by
  have : Subsingleton (PoissonQuotient d m) := Submodule.Quotient.subsingleton_iff.mpr
    (thetaBracketSpan_eq_top_of_low_capacity d hm ha ham hleft hright hseven)
  exact Module.finrank_zero_of_subsingleton

theorem finrank_poissonQuotient_eq_zero_after_small_heights (d : Data) {m : ℕ}
    (h : (d.n = 1 ∧ 7 ≤ m) ∨ (d.n = 2 ∧ 5 ≤ m) ∨ (d.n = 3 ∧ 4 ≤ m) ∨ (4 ≤ d.n ∧ 3 ≤ m)) :
    Module.finrank ℂ (PoissonQuotient d m) = 0 := by
  rcases h with ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩
  · apply finrank_poissonQuotient_eq_zero_of_low_capacity d (by omega) (a := 2) (by omega)
      (by omega) (by omega) (by rw [hn]; omega)
    rw [hn, one_mul]
    omega
  · apply finrank_poissonQuotient_eq_zero_of_low_capacity d (by omega) (a := 1) (by omega)
      (by omega) (by omega) (by rw [hn]; omega)
    exact Or.inr (by rw [hn]; omega)
  · apply finrank_poissonQuotient_eq_zero_of_low_capacity d (by omega) (a := 1) (by omega)
      (by omega) (by omega) (by rw [hn]; omega)
    exact Or.inr (by rw [hn]; omega)
  · apply finrank_poissonQuotient_eq_zero_of_low_capacity d hm (a := 1) (by omega)
      (by omega) (by omega) ((show 5 ≤ 4*2 by decide).trans (Nat.mul_le_mul hn (by omega)))
    exact Or.inr ((show 7 ≤ 4*2 by decide).trans (Nat.mul_le_mul hn (by omega)))

end FormalNeighborhoods
