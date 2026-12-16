module

public import FormalNeighborhoods.Formal.Composition

/-! Local differential calculus for Taylor substitution. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

theorem coeff_dz (F : Series) (j : ℕ) : coeff j (dz F) = deriv (coeff j F) := coeff_mk _ _

end FormalNeighborhoods

namespace FormalNeighborhoods.Series

open PowerSeries Filter WallConstantTerm
open scoped Topology

variable {x c : ℂ} {F G Z V : Series}

theorem evaluate_eq_iff : evaluateSeries x F = evaluateSeries x G ↔ sameAt x F G := by
  constructor
  · intro h k
    rw [← coeff_evaluateSeries, ← coeff_evaluateSeries, h]
  · intro h
    exact PowerSeries.ext fun k ↦ by rw [coeff_evaluateSeries, coeff_evaluateSeries, h k]

/-- Coefficientwise equality of the germs of two formal series at a point of the base. -/
def Near (x : ℂ) (F G : Series) := ∀ j, coeff j F =ᶠ[𝓝 x] coeff j G

theorem Near.evaluate (h : Near x F G) : evaluateSeries x F = evaluateSeries x G :=
  evaluate_eq_iff.mpr fun k ↦ (h k).eq_of_nhds

theorem Near.pull (h : Near (coeff 0 Z x) F G) (V : Series) :
    evaluateSeries x (Series.pull Z V F) = evaluateSeries x (Series.pull Z V G) :=
  evaluate_eq_iff.mpr fun _ ↦ coeff_pull_congr fun j _ ↦ h j

inductive Axis where
  | horizontal
  | vertical

namespace Axis

/-- The base derivative or transverse derivative, according to the chosen coordinate axis. -/
def diff : Axis → Series → Series
  | horizontal => dz
  | vertical => derivative

variable (a : Axis)

theorem congr (h : Near x F G) : Near x (a.diff F) (a.diff G) := by
  intro j
  cases a with
  | horizontal =>
    simp only [diff, coeff_dz]
    exact (h j).deriv
  | vertical =>
    simp only [diff, coeff_derivative]
    exact (h (j+1)).mul EventuallyEq.rfl

theorem analytic (hf : F ∈ coeffsAnalytic x) : a.diff F ∈ coeffsAnalytic x := by
  intro k
  cases a with
  | horizontal =>
    rw [diff, coeff_dz]
    exact (hf k).deriv
  | vertical =>
    rw [diff, coeff_derivative]
    apply (hf (k+1)).mul
    change AnalyticAt ℂ (fun _ : ℂ ↦ (k : ℂ) + 1) x
    exact analyticAt_const

theorem add (hf : F ∈ coeffsAnalytic x) (hg : G ∈ coeffsAnalytic x) :
    Near x (a.diff (F+G)) (a.diff F + a.diff G) := by
  cases a with
  | vertical =>
    rw [diff, map_add]
    exact fun _ ↦ EventuallyEq.rfl
  | horizontal =>
    intro k
    simp only [diff, coeff_dz, map_add]
    filter_upwards [(hf k).eventually_analyticAt, (hg k).eventually_analyticAt] with w h₁ h₂
    exact deriv_add h₁.differentiableAt h₂.differentiableAt

theorem mul (hf : F ∈ coeffsAnalytic x) (hg : G ∈ coeffsAnalytic x) :
    Near x (a.diff (F*G)) (a.diff F * G + F * a.diff G) := by
  cases a with
  | vertical =>
    rw [diff, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm G, add_comm]
    exact fun _ ↦ EventuallyEq.rfl
  | horizontal =>
    intro k
    simp only [diff, coeff_dz, coeff_mul, map_add]
    have h := (Finset.eventually_all (Finset.antidiagonal k)).2 fun p _ ↦
      ((hf p.1).eventually_analyticAt.and (hg p.2).eventually_analyticAt)
    filter_upwards [h] with w hw
    rw [deriv_sum (fun p hp ↦ (hw p hp).1.differentiableAt.mul (hw p hp).2.differentiableAt),
      Pi.add_apply, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Pi.mul_apply, Pi.mul_apply]
    exact deriv_mul (hw p hp).1.differentiableAt (hw p hp).2.differentiableAt

theorem scalar (r : ℂ) : a.diff (C (fun _ ↦ r)) = 0 := by
  cases a with
  | vertical => exact derivative_C
  | horizontal =>
    ext k y
    rw [diff, coeff_dz, coeff_C]
    split <;> simp

theorem horizontal_base : horizontal.diff base = 1 := by
  ext k y
  rw [diff, coeff_dz, base, coeff_C, coeff_one]
  split <;> simp

theorem horizontal_X : horizontal.diff X = 0 := by
  ext k y
  rw [diff, coeff_dz, coeff_X]
  split <;> simp

theorem vertical_base : vertical.diff base = 0 := derivative_C
theorem vertical_X : vertical.diff X = 1 := derivative_X

end Axis


/-- A derivation with coefficients evaluated through a fixed ring homomorphism
is determined by the two coordinate functions and its action on scalars. -/
theorem derivation_zero (e : coeffsAnalytic c →+* ℂ⟦X⟧)
    (D : coeffsAnalytic c → ℂ⟦X⟧)
    (hadd : ∀ F G, D (F+G) = D F + D G)
    (hmul : ∀ F G, D (F*G) = D F * e G + e F * D G)
    (hs : ∀ a : ℂ, D (constant (fun _ ↦ a) analyticAt_const) = 0)
    (hz : D coordinate = 0) (hv : D transverse = 0)
    (he : coeff 0 (e (coordinate - constant (fun _ ↦ c) analyticAt_const)) = 0)
    (ht : coeff 0 (e transverse) = 0) : ∀ F, D F = 0 := by
  have hd : D (coordinate - constant (fun _ ↦ c) analyticAt_const) = 0 := by
    have h := hadd (coordinate - constant (fun _ ↦ c) analyticAt_const)
      (constant (fun _ ↦ c) analyticAt_const)
    simpa only [sub_add_cancel, hs, hz, add_zero, eq_comm] using h
  have hconst (m : ℕ) : ∀ a ha, AgreeBelow m (D (constant a ha)) 0 := by
    induction m with
    | zero => intro a ha; exact agreeBelow_zero _ _
    | succ m ih =>
      intro a ha
      obtain ⟨b, hb, h⟩ := constant_split a ha
      rw [h, hadd, hs, hmul, hd, zero_mul, zero_add, zero_add]
      simpa only [mul_zero] using eqBelow_mul_succ he (ih b hb)
  have hall (m : ℕ) : ∀ F, AgreeBelow m (D F) 0 := by
    induction m with
    | zero => intro F; exact agreeBelow_zero _ _
    | succ m ih =>
      intro F
      rw [series_split F, hadd, hmul, hv, zero_mul, zero_add]
      simpa only [mul_zero, add_zero] using (hconst (m+1) _ _).add (eqBelow_mul_succ ht (ih (shift F)))
  exact fun F ↦ PowerSeries.ext fun m ↦ hall (m+1) F m (Nat.lt_succ_self _)

namespace Axis

/-- The coefficient series measuring the defect of the chain rule for an evaluated substitution. -/
def error (a : Axis) (Z V : Series) (x : ℂ) (F : Series) : ℂ⟦X⟧ :=
  evaluateSeries x (a.diff (pull Z V F)) -
    (evaluateSeries x (pull Z V (horizontal.diff F)) * evaluateSeries x (a.diff Z) +
     evaluateSeries x (pull Z V (vertical.diff F)) * evaluateSeries x (a.diff V))

variable (a : Axis) (hZ : Z ∈ coeffsAnalytic x) (hV : V ∈ coeffsAnalytic x)
  (hv : coeff 0 V =ᶠ[𝓝 x] 0)

include hZ hV in
theorem error_add (f g : coeffsAnalytic (coeff 0 Z x)) :
    a.error Z V x (f.val + g.val) = a.error Z V x f.val + a.error Z V x g.val := by
  have ha (b : Axis) :
      evaluateSeries x (pull Z V (b.diff (f.val + g.val))) =
        evaluateSeries x (pull Z V (b.diff f.val)) + evaluateSeries x (pull Z V (b.diff g.val)) := by
    rw [(b.add f.property g.property).pull, ← map_add]
    exact evaluate_eq_iff.mpr (pull_add_at (b.analytic f.property) (b.analytic g.property))
  have h : Near x (pull Z V (f.val + g.val)) (pull Z V f.val + pull Z V g.val) :=
    eventually_coeff_pull_add (hZ 0) f g
  have hf : pull Z V f.val ∈ coeffsAnalytic x := analytic_coeff_pull hZ hV f.property
  have hg : pull Z V g.val ∈ coeffsAnalytic x := analytic_coeff_pull hZ hV g.property
  unfold error
  rw [(a.congr h).evaluate, (a.add hf hg).evaluate, map_add, ha, ha]
  ring

include hZ hV hv in
theorem error_mul (f g : coeffsAnalytic (coeff 0 Z x)) :
    a.error Z V x (f.val * g.val) =
      a.error Z V x f.val * evaluateSeries x (pull Z V g.val) +
      evaluateSeries x (pull Z V f.val) * a.error Z V x g.val := by
  have ha (b : Axis) : evaluateSeries x (pull Z V (b.diff (f.val * g.val))) =
      evaluateSeries x (pull Z V (b.diff f.val)) * evaluateSeries x (pull Z V g.val) +
      evaluateSeries x (pull Z V f.val) * evaluateSeries x (pull Z V (b.diff g.val)) := by
    rw [(b.mul f.property g.property).pull]
    let F : coeffsAnalytic (coeff 0 Z x) := ⟨_, b.analytic f.property⟩
    let G : coeffsAnalytic (coeff 0 Z x) := ⟨_, b.analytic g.property⟩
    let e := pullHom Z V x hv.eq_of_nhds
    change e (F * g + f * G) = e F * e g + e f * e G
    rw [map_add, map_mul, map_mul]
  have h : Near x (pull Z V (f.val * g.val)) (pull Z V f.val * pull Z V g.val) :=
    eventually_coeff_pull_mul (hZ 0) hv f g
  have hf : pull Z V f.val ∈ coeffsAnalytic x := analytic_coeff_pull hZ hV f.property
  have hg : pull Z V g.val ∈ coeffsAnalytic x := analytic_coeff_pull hZ hV g.property
  unfold error
  rw [(a.congr h).evaluate, (a.mul hf hg).evaluate, map_add, map_mul, map_mul, ha, ha]
  ring

end Axis


theorem pull_zero (Z V : Series) : pull Z V 0 = 0 := by
  simpa only [show (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 from map_zero C] using
    pull_scalar Z V 0

theorem pull_one (Z V : Series) : pull Z V 1 = 1 := by
  simpa only [show (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 from map_one C] using
    pull_scalar Z V 1

open Axis in
theorem pull_chain (a : Axis) (hZ : Z ∈ coeffsAnalytic x) (hV : V ∈ coeffsAnalytic x)
    (hv : coeff 0 V =ᶠ[𝓝 x] 0) (hF : F ∈ coeffsAnalytic (coeff 0 Z x)) :
    evaluateSeries x (a.diff (pull Z V F)) =
      evaluateSeries x (pull Z V (dz F)) * evaluateSeries x (a.diff Z) +
      evaluateSeries x (pull Z V (derivative F)) * evaluateSeries x (a.diff V) := by
  let e := pullHom Z V x hv.eq_of_nhds
  apply sub_eq_zero.mp
  change a.error Z V x F = 0
  refine derivation_zero e (fun f ↦ a.error Z V x f.val)
    (a.error_add hZ hV) (a.error_mul hZ hV hv) ?_ ?_ ?_ ?_ ?_ ⟨F, hF⟩
  · intro r
    change a.error Z V x (C (fun _ ↦ r)) = 0
    rw [error, pull_scalar, scalar, scalar, scalar, pull_zero, map_zero]
    ring
  · change a.error Z V x base = 0
    rw [error, pull_base_eq, horizontal_base, vertical_base, pull_zero, pull_one, map_zero, map_one]
    ring
  · have h : Near x (pull Z V X) V := fun j ↦
      hv.mono fun _ hy ↦ pull_X_at hy j
    change a.error Z V x X = 0
    rw [error, (a.congr h).evaluate, horizontal_X, vertical_X, pull_zero, pull_one, map_zero, map_one]
    ring
  · rw [map_sub]
    change coeff 0 (evaluateSeries x (pull Z V base) -
      evaluateSeries x (pull Z V (C fun _ ↦ coeff 0 Z x))) = 0
    rw [pull_scalar, pull_base_eq, map_sub, coeff_evaluateSeries, coeff_evaluateSeries]
    simp
  · change coeff 0 (evaluateSeries x (pull Z V X)) = 0
    rw [coeff_evaluateSeries, pull_X_at hv.eq_of_nhds 0]
    exact hv.eq_of_nhds

/-- Jacobian with transverse coordinate first. The horizontal coordinate is Z,
and V is the complete transverse series, including its factor X. -/
def jacobian (Z V : Series) : Series := derivative V * dz Z - dz V * derivative Z

theorem pull_form_comp (hZ : Z ∈ coeffsAnalytic x) (hV : V ∈ coeffsAnalytic x)
    (hv : coeff 0 V =ᶠ[𝓝 x] 0) (hF : F ∈ coeffsAnalytic (coeff 0 Z x))
    (hG : G ∈ coeffsAnalytic (coeff 0 Z x)) :
    sameAt x (jacobian (pull Z V F) (pull Z V G))
      (jacobian Z V * pull Z V (jacobian F G)) := by
  have he : evaluateSeries x (pull Z V (jacobian F G)) =
      evaluateSeries x (pull Z V (derivative G)) * evaluateSeries x (pull Z V (dz F)) -
        evaluateSeries x (pull Z V (dz G)) * evaluateSeries x (pull Z V (derivative F)) := by
    let e := pullHom Z V x hv.eq_of_nhds
    let f : coeffsAnalytic (coeff 0 Z x) := ⟨dz F, Axis.horizontal.analytic hF⟩
    let g : coeffsAnalytic (coeff 0 Z x) := ⟨dz G, Axis.horizontal.analytic hG⟩
    let u : coeffsAnalytic (coeff 0 Z x) := ⟨derivative F, Axis.vertical.analytic hF⟩
    let v : coeffsAnalytic (coeff 0 Z x) := ⟨derivative G, Axis.vertical.analytic hG⟩
    change e (v*f - g*u) = e v * e f - e g * e u
    rw [map_sub, map_mul, map_mul]
  apply evaluate_eq_iff.mp
  rw [map_mul, he]
  unfold jacobian
  simp only [map_sub, map_mul, ← Axis.diff.eq_1, ← Axis.diff.eq_2]
  rw [pull_chain _ hZ hV hv hG, pull_chain _ hZ hV hv hF,
      pull_chain _ hZ hV hv hG, pull_chain _ hZ hV hv hF]
  simp only [Axis.diff]
  ring

theorem jacobian_X (Z R : Series) :
    jacobian Z (X * R) = (R + euler R) * dz Z - dz R * euler Z := by
  have h : dz (X * R) = X * dz R := by
    ext k z
    cases k with
    | zero => simp [coeff_dz, show coeff 0 (X * R) = 0 by simp]
    | succ k =>
      have hX (A : Series) : coeff (k+1) (X*A) = coeff k A := by
        simp
      rw [coeff_dz, hX, hX, coeff_dz]
  rw [jacobian, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, h,
    euler, euler]
  ring

end FormalNeighborhoods.Series
