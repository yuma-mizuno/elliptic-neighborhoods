module

public import FormalNeighborhoods.Theta.Jacobian.Basic
public import FormalNeighborhoods.Polar.FiniteLift

/-!
# Injectivity of the positive-weight Jacobian

A pointwise description of tangent vectors to the cone forces a positive-weight Jacobian kernel vector to vanish.
-/

public section
noncomputable section

namespace FormalNeighborhoods
open MvPolynomial Filter
open scoped Topology

variable {d : Data} {r k : ℕ}

private theorem unique_pair_of_minor {ι : Type*} {E F : ι → ℂ} {i j : ι}
    (h : E i * F j - E j * F i ≠ 0) {a b a' b' : ℂ}
    (he : ∀ l, a * E l + b * F l = a' * E l + b' * F l) : a = a' ∧ b = b' := by
  constructor
  · have H : (a-a') * (E i * F j - E j * F i) = 0 := by
      linear_combination F j * he i - F i * he j
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right h)
  · have H : (b-b') * (E i * F j - E j * F i) = 0 := by
      linear_combination E i * he j - E j * he i
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right h)

private theorem shiftedPiece_coeff_differentiable {m l : ℕ} {u : ℂ → ℂ}
    (hu : u ∈ ThetaCone.shiftedPiece d m l) : Differentiable ℂ u := by
  by_cases hm : m ≤ l
  · rw [ThetaCone.shiftedPiece, ite_eq_left hm] at hu
    exact (thetaPiece_mem_iff.mp hu).1
  · have he : u = 0 := by simpa [ThetaCone.shiftedPiece, hm] using hu
    rw [he]
    exact differentiable_const _

private theorem shiftedPiece_coeff_transform {m l : ℕ} {u : ℂ → ℂ}
    (hu : u ∈ ThetaCone.shiftedPiece d m l) (q : ℤ × ℤ) (z : ℂ) :
    u (d.shift q z) = d.factor q z ^ l * (d.factor q z ^ m)⁻¹ * u z := by
  by_cases hm : m ≤ l
  · rw [ThetaCone.shiftedPiece, ite_eq_left hm] at hu
    have hp : d.factor q z ^ l = d.factor q z ^ (l-m) * d.factor q z ^ m := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
    rw [(thetaPiece_mem_iff.mp hu).2 q z, hp,
      mul_assoc (d.factor q z ^ (l-m)), mul_inv_cancel₀ (pow_ne_zero _ (d.factor_nonzero q z)), mul_one]
  · have he : u = 0 := by simpa [ThetaCone.shiftedPiece, hm] using hu
    simp [he]

/-- The two tangent directions on the punctured cone rule out kernel sections of negative
weight. The geometric inputs state the pointwise tangent-space calculation. -/
theorem ThetaCone.jacobian_injective_of_tangent (D : ThetaCone d r k) (m : ℕ) (hm : 0 < m)
    (hminor : ∀ z, ∃ i j : Fin r,
      (D.w i : ℂ) * D.x i z * deriv (D.x j) z -
        (D.w j : ℂ) * D.x j z * deriv (D.x i) z ≠ 0)
    (htangent : ∀ v : D.JacobianSource m, D.jacobian m v = 0 → ∀ z : ℂ,
      ∃ (a b : ℂ), ∀ i, v.val i z = a * ((D.w i : ℂ) * D.x i z) + b * deriv (D.x i) z) :
    Function.Injective (D.jacobian m) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hJ := LinearMap.mem_ker.mp hv
  let E (i : Fin r) (z : ℂ) := (D.w i : ℂ) * D.x i z
  let F (i : Fin r) := deriv (D.x i)
  have heX (i : Fin r) := thetaPiece_mem_iff.mp (D.generator_mem i)
  have heE (i : Fin r) : Differentiable ℂ (E i) := (heX i).1.const_mul _
  have heF (i : Fin r) : Differentiable ℂ (F i) := fun z ↦ ((heX i).1.analyticAt z).deriv.differentiableAt
  have hvMem (i : Fin r) : v.val i ∈ ThetaCone.shiftedPiece d m (D.w i) :=
    v.property i (Set.mem_univ _)
  have ex (z : ℂ) : ∃ (a b : ℂ), ∀ i, v.val i z = a * E i z + b * F i z :=
    htangent v hJ z
  choose A B hAB using ex
  have hAt (z : ℂ) :
      AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z := by
    obtain ⟨i,j,hij⟩ := hminor z
    let Δ (w : ℂ) := E i w * F j w - E j w * F i w
    have eΔ (w : ℂ) : AnalyticAt ℂ Δ w :=
      (((heE i).analyticAt w).mul ((heF j).analyticAt w)).sub
        (((heE j).analyticAt w).mul ((heF i).analyticAt w))
    have hΔ : ∀ᶠ w in 𝓝 z, Δ w ≠ 0 :=
      ((eΔ z).continuousAt.eventually_ne (show Δ z ≠ 0 from hij))
    have eh (l : Fin r) (w : ℂ) : AnalyticAt ℂ (v.val l) w :=
      (shiftedPiece_coeff_differentiable (hvMem l)).analyticAt w
    constructor
    · have h := ((((eh i z).mul ((heF j).analyticAt z)).sub
        ((eh j z).mul ((heF i).analyticAt z))).div (eΔ z) hij)
      refine h.congr (hΔ.mono fun w hw ↦ (div_eq_iff hw).2 ?_)
      change v.val i w * F j w - v.val j w * F i w = A w * Δ w
      dsimp only [Δ]
      rw [hAB w i, hAB w j]
      ring
    · have h := (((((heE i).analyticAt z).mul (eh j z)).sub
        (((heE j).analyticAt z).mul (eh i z))).div (eΔ z) hij)
      refine h.congr (hΔ.mono fun w hw ↦ (div_eq_iff hw).2 ?_)
      change E i w * v.val j w - E j w * v.val i w = B w * Δ w
      dsimp only [Δ]
      rw [hAB w i, hAB w j]
      ring
  have htrans (q : ℤ × ℤ) (z : ℂ) :
      A (d.shift q z) = (d.factor q z ^ m)⁻¹ * (A z + kappa * d.n * q.2 * B z) ∧
        B (d.shift q z) = (d.factor q z ^ m)⁻¹ * B z := by
    obtain ⟨i,j,hij⟩ := hminor z
    let g := d.factor q z
    have hg : g ≠ 0 := d.factor_nonzero q z
    have he (l : Fin r) : E l (d.shift q z) = g ^ D.w l * E l z := by
      dsimp only [E, g]
      rw [(heX l).2 q z]
      ring
    have hf (l : Fin r) : F l (d.shift q z) =
        g ^ D.w l * (F l z - kappa * d.n * q.2 * E l z) := by
      have hh := thetaPiece_deriv_shift (d := d) ⟨D.x l,D.generator_mem l⟩ q z
      change deriv (D.x l) (d.shift q z) = _ at hh
      dsimp only [F, E, g]
      rw [hh]
      ring
    have hdet : E i (d.shift q z) * F j (d.shift q z) -
        E j (d.shift q z) * F i (d.shift q z) ≠ 0 := by
      rw [he, he, hf, hf, show
        g ^ D.w i * E i z * (g ^ D.w j * (F j z - kappa * d.n * q.2 * E j z)) -
        g ^ D.w j * E j z * (g ^ D.w i * (F i z - kappa * d.n * q.2 * E i z)) =
        (g ^ D.w i * g ^ D.w j) * (E i z * F j z - E j z * F i z) by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hg)) hij
    apply unique_pair_of_minor (i := i) (j := j) (E := fun l ↦ E l (d.shift q z))
      (F := fun l ↦ F l (d.shift q z)) hdet
    intro l
    rw [← hAB (d.shift q z) l, he, hf, shiftedPiece_coeff_transform (hvMem l), hAB z l]
    change g ^ D.w l * (g ^ m)⁻¹ * (A z * E l z + B z * F l z) = _
    ring
  have hBzero : B = 0 := by
    apply negative_theta_zero hm (fun z ↦ (hAt z).2.differentiableAt)
    · intro z
      simpa [Data.shift, Data.factor, TauCeti.thetaFactor_def] using (htrans (1,0) z).2
    · intro z
      have he := (htrans (0,1) z).2
      simp only [Data.shift, Int.cast_zero, Int.cast_one, add_zero, one_mul] at he
      rw [he, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (d.factor_nonzero (0,1) z)), one_mul]
  have hAzero : A = 0 := by
    apply negative_theta_zero hm (fun z ↦ (hAt z).1.differentiableAt)
    · intro z
      simpa [Data.shift, Data.factor, TauCeti.thetaFactor_def] using (htrans (1,0) z).1
    · intro z
      have he := (htrans (0,1) z).1
      simp only [Data.shift, Int.cast_zero, Int.cast_one, add_zero, one_mul, hBzero, Pi.zero_apply,
        mul_zero] at he
      rw [he, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (d.factor_nonzero (0,1) z)), one_mul]
  apply Subtype.ext
  funext i z
  simp only [hAB z i, hAzero, hBzero, Pi.zero_apply, zero_mul, add_zero, Submodule.coe_zero]

end FormalNeighborhoods
