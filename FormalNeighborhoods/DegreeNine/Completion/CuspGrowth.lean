module

public import FormalNeighborhoods.DegreeNine.Modular.Completion
public import FormalNeighborhoods.DegreeNine.Cusp.Growth
import TauCeti.Analysis.Complex.Sqrt

/-! # Exponential cusp growth of the completed wall coefficients -/
@[expose] public section
noncomputable section

namespace DegreeNine

open Filter Set
open scoped ComplexConjugate BigOperators Topology

local notation "e" => Function.Periodic.qParam 1

private def gaussianExponent (a b k : ℕ) (l : ℤ) : ℝ :=
  (((a : ℝ)+b)*l-a*k)^2 / (2*a*b*((a : ℝ)+b))

private def kernelTerm (τ : ℂ) {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) (l : ℤ) : ℂ :=
  if l ≡ i.val [ZMOD a] ∧ (k.val : ℤ) - l ≡ j.val [ZMOD b] then
    e (τ * (gaussianExponent a b k.val l : ℂ))
  else 0

private theorem kernelTerm_hasSum (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) : HasSum (kernelTerm τ i j k) (kernel τ i j k) := by
  refine (unary_theta τ hτ i j k).congr_fun fun l ↦ ?_
  unfold kernelTerm gaussianExponent
  push_cast
  split_ifs
  · congr 1
    ring
  · rfl

private theorem norm_exp_gaussian (τ : ℂ) (q : ℝ) : ‖e (τ * (q : ℂ))‖ =
    Real.exp (-2*Real.pi*τ.im*q) := by
  rw [Function.Periodic.qParam, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

private def kernelBound {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) : ℝ :=
  ∑' l : ℤ, ‖kernelTerm Complex.I i j k l‖

private theorem kernelBound_nonneg {a b : ℕ} (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    0 ≤ kernelBound i j k := tsum_nonneg fun _ ↦ norm_nonneg _

private theorem norm_kernel_le_bound (τ : ℂ) (hτ : 1 ≤ τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) : ‖kernel τ i j k‖ ≤ kernelBound i j k := by
  have ha : (0 : ℝ) < a := by exact_mod_cast i.pos
  have hb : (0 : ℝ) < b := by exact_mod_cast j.pos
  have h (l : ℤ) : ‖kernelTerm τ i j k l‖ ≤ ‖kernelTerm Complex.I i j k l‖ := by
    unfold kernelTerm
    split_ifs
    · simp only [norm_exp_gaussian, Complex.I_im, mul_one]
      apply Real.exp_le_exp.mpr
      have hG : 0 ≤ gaussianExponent a b k.val l := by unfold gaussianExponent; positivity
      have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ
        (show 0 ≤ 2*Real.pi by positivity)) hG
      nlinarith
    · simp
  have hS := (summable_norm_iff.mpr (kernelTerm_hasSum Complex.I (by simp) i j k).summable)
  have ht := hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h
  rw [← (kernelTerm_hasSum τ (zero_lt_one.trans_le hτ) i j k).tsum_eq]
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum h hS)

private def pairBound (a b : ℕ) : ℝ :=
  ∑ k : Fin (a+b), ∑ i : Fin a, ∑ j : Fin b, kernelBound i j k

private theorem pairBound_nonneg (a b : ℕ) : 0 ≤ pairBound a b := by
  unfold pairBound
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ kernelBound_nonneg _ _ _

private theorem norm_pair_le_bound (τ : ℂ) (hτ : 1 ≤ τ.im) {a b : ℕ}
    (x : Vec a) (y : Vec b) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ j, ‖y j‖ ≤ B) (k : Fin (a+b)) :
    ‖pair τ x y k‖ ≤ pairBound a b * (B*B) := by
  unfold pair
  calc
    _ ≤ ∑ i : Fin a, ∑ j : Fin b, ‖conj (kernel τ i j k)*x i*y j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i : Fin a, ∑ j : Fin b, kernelBound i j k * (B*B) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
      exact mul_le_mul (norm_kernel_le_bound τ hτ i j k)
        (mul_le_mul (hx i) (hy j) (norm_nonneg _) hB) (by positivity) (kernelBound_nonneg i j k)
    _ ≤ _ := by
      simp only [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB hB)
      exact Finset.single_le_sum (f := fun k ↦ ∑ i : Fin a, ∑ j : Fin b, kernelBound i j k)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ kernelBound_nonneg _ _ _)
        (Finset.mem_univ _)

private def anomalyNumeratorBound (m : ℕ) : ℝ :=
  ∑ a : Fin m, Real.sqrt ((m : ℝ)*a.val*(m-a.val : ℕ)) * pairBound a.val (m-a.val)

private theorem anomalyNumeratorBound_nonneg (m : ℕ) : 0 ≤ anomalyNumeratorBound m := by
  unfold anomalyNumeratorBound
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (pairBound_nonneg _ _)

private def anomalyCuspFactor (m : ℕ) : ℝ :=
  4 * (‖(3*(Real.sqrt 2 : ℂ))‖ / ‖(32 : ℂ)*Real.pi*Complex.I‖) * anomalyNumeratorBound m

private theorem anomalyCuspFactor_nonneg (m : ℕ) : 0 ≤ anomalyCuspFactor m := by
  unfold anomalyCuspFactor
  have := anomalyNumeratorBound_nonneg m
  positivity

private theorem anomalyCusp_bound (τ u : ℂ) (hτ : 1 ≤ τ.im) (hu : u.im ≤ -1) (x : Levels)
    (m : ℕ) (k : Fin m) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ i < m, ∀ j, ‖x i j‖ ≤ B) :
    ‖anomaly τ u x m k‖ ≤ anomalyCuspFactor m * (B*B) / ((-u.im)*Real.sqrt (-u.im)) := by
  let Y := (τ-u)/(2*Complex.I)
  let t := -u.im
  have ht : 0 < t := by dsimp [t]; linarith
  have hY₀ : t/2 ≤ ‖Y‖ := by
    refine le_trans ?_ (Complex.re_le_norm Y)
    have hRe : Y.re = (τ.im-u.im)/2 := by simp [Y, Complex.div_re, Complex.normSq_mul]; ring
    dsimp [t]
    rw [hRe]
    linarith
  have hYpos : 0 < ‖Y‖ := lt_of_lt_of_le (half_pos ht) hY₀
  have hn : ‖Complex.sqrt Y‖ = Real.sqrt ‖Y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (Complex.sqrt Y)), ← norm_pow, Complex.sq_sqrt]
  have hs : Real.sqrt t / 2 ≤ Real.sqrt ‖Y‖ := by
    have h1 := Real.sq_sqrt ht.le
    have h2 := Real.sq_sqrt (norm_nonneg Y)
    nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg ‖Y‖]
  have hprod : t*Real.sqrt t / 4 ≤ ‖Y‖*Real.sqrt ‖Y‖ := by
    nlinarith [mul_le_mul hY₀ hs (by positivity : 0 ≤ Real.sqrt t/2) (norm_nonneg Y)]
  let N := ‖(3*(Real.sqrt 2 : ℂ))‖ / ‖(32 : ℂ)*Real.pi*Complex.I‖
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hfr :
      ‖(3*(Real.sqrt 2 : ℂ))/(32 * Real.pi * Complex.I * Y * Complex.sqrt Y)‖ ≤
        4 * N / (t*Real.sqrt t) := by
    rw [norm_div, norm_mul (_*Y), norm_mul (_*Complex.I) Y, hn, mul_assoc,
      ← div_div]
    change N / (‖Y‖*Real.sqrt ‖Y‖) ≤ 4*N/(t*Real.sqrt t)
    have hd := div_le_div_of_nonneg_left hN (by positivity : 0 < t*Real.sqrt t / 4) hprod
    rw [div_div_eq_mul_div, mul_comm N] at hd
    exact hd
  have hU : 1 ≤ (conj u).im := by rw [Complex.conj_im]; linarith
  let P := fun a : Fin m ↦ Real.sqrt ((m : ℝ)*a.val*(m-a.val : ℕ))
  let s := fun a : Fin m ↦ (P a : ℂ) * pair (conj u) (x a.val) (x (m-a.val))
    (k.cast (Nat.add_sub_of_le a.isLt.le).symm)
  have hsum : ‖∑ a, s a‖ ≤ anomalyNumeratorBound m * (B*B) := by
    refine (norm_sum_le _ _).trans ?_
    unfold anomalyNumeratorBound
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a.val = 0
    · simp [s, P, ha]
    · have hpair := norm_pair_le_bound (conj u) hU (x a.val) (x (m-a.val)) hB
        (hX a.val a.isLt) (hX (m-a.val) (by omega)) (k.cast (Nat.add_sub_of_le a.isLt.le).symm)
      simp only [s, P, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [mul_assoc (Real.sqrt ((m : ℝ)*a.val*(m-a.val : ℕ))) (pairBound a.val (m-a.val))]
      exact mul_le_mul_of_nonneg_left hpair (Real.sqrt_nonneg _)
  change ‖((3*(Real.sqrt 2 : ℂ))/(32 * Real.pi * Complex.I * Y * Complex.sqrt Y)) * (∑ a, s a)‖ ≤ _
  rw [norm_mul]
  have he := mul_le_mul hfr hsum (norm_nonneg _) (by positivity : 0 ≤ 4*N/(t*Real.sqrt t))
  refine he.trans_eq ?_
  change (4*N/(t*Real.sqrt t)) * (anomalyNumeratorBound m * (B*B)) =
    (4*N*anomalyNumeratorBound m) * (B*B) / (t*Real.sqrt t)
  ring


private theorem primitive_cusp_bound {F f : ℂ → ℂ} {g : ℂ}
    (hd : ∀ z : ℂ, z.im < 0 → HasDerivAt F (f z) z)
    (ht : Tendsto F (comap Complex.im atBot) (𝓝 g))
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z : ℂ, z.im ≤ -1 → ‖f z‖ ≤ C / ((-z.im)*Real.sqrt (-z.im)))
    (u : ℂ) (hu : u.im ≤ -1) : ‖F u-g‖ ≤ 12*C := by
  have hLip (a : ℝ) (ha : 1 ≤ a) (v w : ℂ) (hv : v.im ≤ -a) (hw : w.im ≤ -a) :
      dist (F v) (F w) ≤ C/(a*Real.sqrt a) * dist v w := by
    have hDer (z : ℂ) (hz : z.im ≤ -a) := hd z (by linarith)
    rw [dist_eq_norm, dist_eq_norm]
    refine (convex_halfSpace_im_le (-a)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hDer z hz).differentiableAt) ?_ hw hv
    intro z hz
    change z.im ≤ -a at hz
    rw [(hDer z hz).deriv]
    have hza : a ≤ -z.im := by linarith
    refine (hbound z (by linarith)).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
    exact mul_le_mul hza (Real.sqrt_le_sqrt hza) (Real.sqrt_nonneg _) (by linarith)
  have := FormalNeighborhoods.im_atBot_neBot
  rw [← dist_eq_norm, dist_comm]
  apply le_of_tendsto (ht.dist tendsto_const_nhds)
  filter_upwards [tendsto_comap.eventually (eventually_le_atBot (-1 : ℝ))] with v hv
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist v u) (by norm_num : (1 : ℝ) < 4)
  simpa only [Real.sqrt_one, div_one] using FormalNeighborhoods.primitive_diameter one_pos hC
    hLip n le_rfl v u hv hu (by simpa only [mul_one] using hn.le)

/-- Every height has a uniform exponential bound on the entire lower tail of the completion. -/
theorem completed_cusp_growth (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : Fin m) (τ u : ℂ), 1 ≤ τ.im → u.im ≤ -1 →
      ‖completed τ u m k‖ ≤ Real.exp (B*τ.im) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨B₀,hB₀,hG⟩ := g_cusp_growth_uniform m
    choose L hL hBounds using fun a : Fin m ↦ ih a.val a.isLt
    let B := 1 + ∑ a : Fin m, L a
    have hB : 0 < B := by
      have hh := Finset.sum_nonneg (s := Finset.univ) (fun a _ ↦ (hL a).le)
      dsimp [B]
      linarith
    have hB' (a : Fin m) : L a ≤ B := by
      have he := Finset.single_le_sum (f := L) (fun a _ ↦ (hL a).le) (Finset.mem_univ a)
      dsimp [B]
      linarith
    let D := anomalyCuspFactor m
    have hD : 0 ≤ D := anomalyCuspFactor_nonneg m
    let E := B₀+2*B
    let F := 12*D+1
    have hE : 0 < E := by dsimp [E]; positivity
    have hF : 0 < F := by dsimp [F]; positivity
    refine ⟨E+F, by positivity, fun k τ u hτ hu ↦ ?_⟩
    have hτ' : 0 < τ.im := zero_lt_one.trans_le hτ
    have hX (v : ℂ) (hv : v.im ≤ -1) (a : ℕ) (ha : a < m) (j : Fin a) :
        ‖completed τ v a j‖ ≤ Real.exp (B*τ.im) := by
      exact (hBounds ⟨a,ha⟩ j τ v hτ hv).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hB' ⟨a,ha⟩) hτ'.le))
    have hDerivative (v : ℂ) (hv : v.im ≤ -1) :
        ‖anomaly τ v (completed τ v) m k‖ ≤
          (D*Real.exp (2*B*τ.im))/((-v.im)*Real.sqrt (-v.im)) := by
      have hh := anomalyCusp_bound τ v hτ hv (completed τ v) m k (Real.exp_nonneg _) (hX v hv)
      rw [← Real.exp_add, show B*τ.im+B*τ.im = 2*B*τ.im by ring] at hh
      exact hh
    have hC := primitive_cusp_bound (fun v hv ↦ completed_spec.equation m τ v hτ' hv k)
      (completed_spec.pointwise_limit hτ' m k) (D*Real.exp (2*B*τ.im)) (by positivity) hDerivative u hu
    have he₁ : Real.exp (2*B*τ.im) ≤ Real.exp (E*τ.im) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) hτ'.le)
    have he₂ : Real.exp (B₀*τ.im) ≤ Real.exp (E*τ.im) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [E]; linarith) hτ'.le)
    have he₃ : F ≤ Real.exp (F*τ.im) := by
      have h := le_mul_of_one_le_right hF.le hτ
      linarith [Real.add_one_le_exp (F*τ.im)]
    calc
      ‖completed τ u m k‖ = ‖completed τ u m k-g τ m k+g τ m k‖ := by rw [sub_add_cancel]
      _ ≤ ‖completed τ u m k-g τ m k‖ + ‖g τ m k‖ := norm_add_le _ _
      _ ≤ 12*(D*Real.exp (2*B*τ.im)) + Real.exp (B₀*τ.im) := add_le_add hC (hG k τ hτ)
      _ ≤ F*Real.exp (E*τ.im) := by
        dsimp only [F]
        rw [add_mul, one_mul, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left he₁ (by positivity)) he₂
      _ ≤ Real.exp ((E+F)*τ.im) := by
        rw [add_mul E F τ.im, Real.exp_add, mul_comm F]
        exact mul_le_mul_of_nonneg_left he₃ (Real.exp_nonneg _)

/-- The height-`m` diagonal completion has an exponential cusp bound uniform in every reduced
component and the real part of the period. -/
theorem diagonal_cusp_growth (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : Fin m) (τ : ℂ), 1 ≤ τ.im →
      ‖diagonal τ m k‖ ≤ Real.exp (B*τ.im) := by
  obtain ⟨B,hB,h⟩ := completed_cusp_growth m
  exact ⟨B,hB,fun k τ hτ ↦ h k τ (conj τ) hτ (by rw [Complex.conj_im]; linarith)⟩

end DegreeNine
