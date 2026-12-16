module

public import FormalNeighborhoods.Harmonic.Geometry.KernelCalculus

/-! The Wirtinger chain rule for a smooth Taylor substitution. -/
@[expose] public section
noncomputable section

namespace FormalNeighborhoods
open PowerSeries Series
/-- The pullback condition for the logarithmic volume form on the specified base set. -/
def PreservesFormOn (d : Data) (A Z R u : Series) (U : Set ℂ) : Prop :=
  let l := R + euler R
  let z := nabla d R - C (fun w ↦ TauCeti.thetaConnectionForm d.n d.τ w) * R
  let b := -D d R
  let LZ := euler Z
  let Zz := nabla d Z
  let Zb := -D d Z
  sameOn U (u * (l * Zz - z * LZ)) R ∧
  sameOn U (u * (l * Zb - b * LZ)) (R * euler A) ∧
  sameOn U (u * (z * Zb - b * Zz)) (R * nabla d A)

end FormalNeighborhoods

namespace FormalNeighborhoods.Series

open PowerSeries Filter TauCeti
open scoped Topology ContDiff

variable {x : ℂ} {F G Z T : Series}

variable {z : ℂ} {V : Series}
theorem coeff_tail (V : Series) (k : ℕ) : coeff k (tail V) = coeff (k+1) V := coeff_mk _ _

theorem near_tail (hv : coeff 0 V =ᶠ[𝓝 z] 0) : Near z V (X * tail V) := by
  intro k
  cases k with
  | zero => simpa only [show coeff 0 (X * tail V) = 0 by simp] using hv
  | succ k => simp [coeff_tail]

/-- The holomorphic Wirtinger derivative applied to each base coefficient. -/
def wirtinger (F : Series) : Series :=
  PowerSeries.mk fun j x ↦ wirtingerDeriv (coeff j F) x 1

theorem coeff_wirtinger (F : Series) (j : ℕ) (x : ℂ) :
    coeff j (wirtinger F) x = wirtingerDeriv (coeff j F) x 1 := by rw [wirtinger, coeff_mk]

inductive SmoothAxis
  | horizontal
  | vertical

namespace SmoothAxis

/-- The derivative in either the horizontal base direction or the vertical formal direction. -/
def diff : SmoothAxis → Series → Series
  | horizontal => wirtinger
  | vertical => derivative

variable (a : SmoothAxis)

theorem congr (h : Near x F G) :
    evaluateSeries x (a.diff F) = evaluateSeries x (a.diff G) := by
  cases a with
  | horizontal =>
    apply evaluate_eq_iff.mpr
    intro k
    simp only [diff, coeff_wirtinger, wirtingerDeriv_apply, (h k).fderiv_eq]
  | vertical => exact ((Axis.vertical.congr h).evaluate)

theorem add (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    evaluateSeries x (a.diff (F+G)) =
      evaluateSeries x (a.diff F) + evaluateSeries x (a.diff G) := by
  cases a with
  | horizontal =>
    rw [← map_add]
    apply evaluate_eq_iff.mpr
    intro k
    simp only [diff, coeff_wirtinger, map_add, Pi.add_apply, wirtingerDeriv_add (hF k) (hG k)]
    rfl
  | vertical => simp only [diff, map_add]

private theorem wirtinger_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    wirtingerDeriv (∑ i ∈ s, f i) x 1 = ∑ i ∈ s, wirtingerDeriv (f i) x 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, wirtingerDeriv_add (hf b (Finset.mem_insert_self _ _))
      (DifferentiableAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    change wirtingerDeriv (f b) x 1 + wirtingerDeriv (∑ i ∈ s, f i) x 1 = _
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem mul (hF : ∀ j, DifferentiableAt ℝ (coeff j F) x)
    (hG : ∀ j, DifferentiableAt ℝ (coeff j G) x) :
    evaluateSeries x (a.diff (F*G)) = evaluateSeries x (a.diff F) * evaluateSeries x G +
      evaluateSeries x F * evaluateSeries x (a.diff G) := by
  cases a with
  | vertical =>
    simp only [diff, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  | horizontal =>
    rw [← map_mul, ← map_mul, ← map_add]
    apply evaluate_eq_iff.mpr
    intro m
    simp only [diff, coeff_wirtinger, coeff_mul, map_add]
    rw [wirtinger_sum _ _ (fun p _ ↦ (hF p.1).mul (hG p.2))]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, ← Finset.sum_add_distrib, coeff_wirtinger]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change wirtingerDeriv (fun y ↦ coeff p.1 F y * coeff p.2 G y) x 1 = _
    simpa only [smul_eq_mul, add_comm] using wirtingerDeriv_smul_apply (hF p.1) (hG p.2) (1 : ℂ)

theorem scalar (r : ℂ) : a.diff (C (fun _ ↦ r)) = 0 := by
  cases a with
  | vertical => exact derivative_C
  | horizontal =>
    ext k y
    rw [diff, coeff_wirtinger, coeff_C]
    split <;> simp

private def error (Z T : Series) (x : ℂ) (F : Series) : ℂ⟦X⟧ :=
  evaluateSeries x (a.diff (pull Z T F)) -
    (evaluateSeries x (pull Z T (dz F)) * evaluateSeries x (a.diff Z) +
     evaluateSeries x (pull Z T (derivative F)) * evaluateSeries x (a.diff T))

/-- The two formal Wirtinger and vertical derivatives obey the Taylor chain rule
at a smooth substitution whose boundary base map is holomorphic. -/
theorem pull_chain (hZ : ∀ j, ContDiffAt ℝ ∞ (coeff j Z) x)
    (hT : ∀ j, ContDiffAt ℝ ∞ (coeff j T) x)
    (hZ₀ : AnalyticAt ℂ (coeff 0 Z) x) (hT₀ : coeff 0 T =ᶠ[𝓝 x] 0)
    (hF : F ∈ coeffsAnalytic (coeff 0 Z x)) :
    evaluateSeries x (a.diff (pull Z T F)) =
      evaluateSeries x (pull Z T (dz F)) * evaluateSeries x (a.diff Z) +
      evaluateSeries x (pull Z T (derivative F)) * evaluateSeries x (a.diff T) := by
  let e := pullHom Z T x hT₀.eq_of_nhds
  have hd (f : coeffsAnalytic (coeff 0 Z x)) (j : ℕ) :
      DifferentiableAt ℝ (coeff j (pull Z T f.val)) x :=
    (contDiffAt_coeff_pull hZ hT f.property j).differentiableAt (by simp)
  apply sub_eq_zero.mp
  change a.error Z T x F = 0
  refine derivation_zero e (fun f ↦ a.error Z T x f.val) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨F, hF⟩
  · intro f g
    have hs (c : Axis) :
        evaluateSeries x (pull Z T (c.diff (f.val + g.val))) =
          evaluateSeries x (pull Z T (c.diff f.val)) + evaluateSeries x (pull Z T (c.diff g.val)) := by
      rw [(c.add f.property g.property).pull, ← map_add]
      exact evaluate_eq_iff.mpr (pull_add_at (c.analytic f.property) (c.analytic g.property))
    have hh : Near x (pull Z T (f.val + g.val)) (pull Z T f.val + pull Z T g.val) :=
      eventually_coeff_pull_add hZ₀ f g
    change a.error Z T x (f.val + g.val) = _
    unfold error
    rw [a.congr hh, a.add (hd f) (hd g)]
    change _ - (evaluateSeries x (pull Z T (Axis.horizontal.diff (f.val+g.val))) * _ +
      evaluateSeries x (pull Z T (Axis.vertical.diff (f.val+g.val))) * _) = _
    rw [hs, hs]
    simp only [Axis.diff]
    ring
  · intro f g
    have hs (c : Axis) :
        evaluateSeries x (pull Z T (c.diff (f.val * g.val))) =
          evaluateSeries x (pull Z T (c.diff f.val)) * evaluateSeries x (pull Z T g.val) +
          evaluateSeries x (pull Z T f.val) * evaluateSeries x (pull Z T (c.diff g.val)) := by
      rw [(c.mul f.property g.property).pull]
      let F : coeffsAnalytic (coeff 0 Z x) := ⟨_, c.analytic f.property⟩
      let G : coeffsAnalytic (coeff 0 Z x) := ⟨_, c.analytic g.property⟩
      change e (F * g + f * G) = e F * e g + e f * e G
      rw [map_add, map_mul, map_mul]
    have hh : Near x (pull Z T (f.val * g.val)) (pull Z T f.val * pull Z T g.val) :=
      eventually_coeff_pull_mul hZ₀ hT₀ f g
    change a.error Z T x (f.val * g.val) = _
    unfold error
    rw [a.congr hh, a.mul (hd f) (hd g)]
    change _ - (evaluateSeries x (pull Z T (Axis.horizontal.diff (f.val*g.val))) * _ +
      evaluateSeries x (pull Z T (Axis.vertical.diff (f.val*g.val))) * _) =
      _ * evaluateSeries x (pull Z T g.val) + evaluateSeries x (pull Z T f.val) * _
    rw [hs, hs]
    simp only [Axis.diff]
    ring
  · intro r
    change a.error Z T x (C (fun _ ↦ r)) = 0
    rw [error, pull_scalar, scalar, ← Axis.diff, ← Axis.diff, Axis.scalar, Axis.scalar,
      pull_zero, map_zero]
    ring
  · change a.error Z T x base = 0
    rw [error, pull_base_eq, ← Axis.diff, ← Axis.diff, Axis.horizontal_base, Axis.vertical_base,
      pull_zero, pull_one, map_zero, map_one]
    ring
  · have hh : Near x (pull Z T X) T := fun j ↦ hT₀.mono fun _ hy ↦ pull_X_at hy j
    change a.error Z T x X = 0
    rw [error, a.congr hh, ← Axis.diff, ← Axis.diff, Axis.horizontal_X, Axis.vertical_X,
      pull_zero, pull_one, map_zero, map_one]
    ring
  · rw [map_sub]
    change coeff 0 (evaluateSeries x (pull Z T base) -
      evaluateSeries x (pull Z T (C fun _ ↦ coeff 0 Z x))) = 0
    rw [pull_scalar, pull_base_eq, map_sub, coeff_evaluateSeries, coeff_evaluateSeries]
    simp
  · change coeff 0 (evaluateSeries x (pull Z T X)) = 0
    rw [coeff_evaluateSeries, pull_X_at hT₀.eq_of_nhds 0, hT₀.eq_of_nhds]
    rfl

end SmoothAxis

/-- The determinant in the holomorphic direction and the transverse direction. -/
def smoothJacobian (Z V : Series) : Series := derivative V * wirtinger Z - wirtinger V * derivative Z

theorem Near.smoothJacobian {Z' V V' : Series} (hZ : Near x Z Z') (hV : Near x V V') :
    evaluateSeries x (smoothJacobian Z V) = evaluateSeries x (smoothJacobian Z' V') := by
  have eZ₁ := SmoothAxis.congr .horizontal hZ
  have eZ₂ := SmoothAxis.congr .vertical hZ
  have eV₁ := SmoothAxis.congr .horizontal hV
  have eV₂ := SmoothAxis.congr .vertical hV
  simp only [SmoothAxis.diff] at eZ₁ eZ₂ eV₁ eV₂
  simp only [_root_.FormalNeighborhoods.Series.smoothJacobian, map_sub, map_mul, eZ₁, eZ₂, eV₁, eV₂]

theorem smoothJacobian_pull {V : Series}
    (hZ : ∀ j, ContDiffAt ℝ ∞ (coeff j Z) x) (hV : ∀ j, ContDiffAt ℝ ∞ (coeff j V) x)
    (hZ₀ : AnalyticAt ℂ (coeff 0 Z) x) (hV₀ : coeff 0 V =ᶠ[𝓝 x] 0)
    (hF : F ∈ coeffsAnalytic (coeff 0 Z x)) (hG : G ∈ coeffsAnalytic (coeff 0 Z x)) :
    evaluateSeries x (smoothJacobian (pull Z V F) (pull Z V G)) =
      evaluateSeries x (smoothJacobian Z V) * evaluateSeries x (pull Z V (jacobian F G)) := by
  have ha (a : SmoothAxis) (L : coeffsAnalytic (coeff 0 Z x)) :=
    a.pull_chain hZ hV hZ₀ hV₀ L.property
  have he (P Q : coeffsAnalytic (coeff 0 Z x)) :
      evaluateSeries x (pull Z V (P.val * Q.val)) =
        evaluateSeries x (pull Z V P.val) * evaluateSeries x (pull Z V Q.val) :=
    map_mul (pullHom Z V x hV₀.eq_of_nhds) P Q
  let f : coeffsAnalytic (coeff 0 Z x) := ⟨F, hF⟩
  let g : coeffsAnalytic (coeff 0 Z x) := ⟨G, hG⟩
  let a := fun (ax : Axis) (L : coeffsAnalytic (coeff 0 Z x)) ↦
    (⟨ax.diff L.val, ax.analytic L.property⟩ : coeffsAnalytic (coeff 0 Z x))
  have hj : evaluateSeries x (pull Z V (jacobian F G)) =
      evaluateSeries x (pull Z V (derivative G)) * evaluateSeries x (pull Z V (dz F)) -
        evaluateSeries x (pull Z V (dz G)) * evaluateSeries x (pull Z V (derivative F)) := by
    change (pullHom Z V x hV₀.eq_of_nhds) ((a .vertical g) * (a .horizontal f) -
      (a .horizontal g) * (a .vertical f)) = _
    rw [map_sub, map_mul, map_mul]
    rfl
  rw [hj]
  have hF₁ := ha .horizontal f
  have hF₂ := ha .vertical f
  have hG₁ := ha .horizontal g
  have hG₂ := ha .vertical g
  simp only [SmoothAxis.diff, f, g] at hF₁ hF₂ hG₁ hG₂
  simp only [smoothJacobian, map_sub, map_mul, hF₁, hF₂, hG₁, hG₂]
  ring

theorem evaluate_X_ne_zero (z : ℂ) : evaluateSeries z (X : Series) ≠ 0 := by
  intro h
  have hh := congrArg (coeff 1) h
  simp only [coeff_evaluateSeries] at hh
  simp at hh

theorem wirtinger_X_mul (R : Series) : wirtinger (X * R) = X * wirtinger R := by
  ext j x
  cases j with
  | zero => simp [coeff_wirtinger]
  | succ k => simp [coeff_wirtinger]

theorem D_X_mul (R : Series) (d : Data) : D d (X * R) = X * D d R := by
  ext j x
  cases j with
  | zero => simp [D, normalD]
  | succ k => simp [D]

/-- The theta Chern connection form viewed as a constant transverse series. -/
def conn (d : Data) : Series := C (fun w ↦ thetaConnectionForm d.n d.τ w)

theorem nabla_eq_wirtinger (R : Series) (d : Data) :
    nabla d R = wirtinger R - conn d * euler R := by
  ext m z
  simp only [nabla, coeff_mk, map_sub, Pi.sub_apply, coeff_wirtinger, conn, coeff_C_mul,
    Pi.mul_apply, coeff_euler, Pi.natCast_apply]
  ring

theorem derivative_X_mul_eq (R : Series) : derivative (X * R) = R + euler R := by
  simp only [Derivation.leibniz, smul_eq_mul, derivative_X, mul_one, euler]
  exact add_comm _ _

theorem nabla_X_mul (R : Series) (d : Data) :
    nabla d (X * R) = X * (nabla d R - conn d * R) := by
  rw [nabla_eq_wirtinger, nabla_eq_wirtinger, wirtinger_X_mul, euler, derivative_X_mul_eq]
  unfold euler
  ring

theorem form_first_jacobian (R Z : Series) (d : Data) :
    (R + euler R) * nabla d Z - (nabla d R - conn d * R) * euler Z =
      smoothJacobian Z (X * R) := by
  rw [smoothJacobian, nabla_eq_wirtinger, nabla_eq_wirtinger, wirtinger_X_mul, derivative_X_mul_eq]
  unfold euler
  ring

theorem kernelOp_X_mul (B R : Series) (d : Data) :
    kernelOp d B (X * R) = X * (D d R + euler B * (nabla d R - conn d * R)) := by
  rw [kernelOp, D_X_mul, nabla_X_mul]
  ring

/-- At a kernel pair, preserving the logarithmic form reduces to the leading
horizontal component, expressed as a Wirtinger Jacobian hamiltonDivided by the unit. -/
theorem preservesForm_of_smoothJacobian {d : Data} {B Z V u : Series}
    {U : Set ℂ} (hV₀ : ∀ z ∈ U, coeff 0 V =ᶠ[𝓝 z] 0)
    (hZ : sameOn U (kernelOp d B Z) 0) (hV : sameOn U (kernelOp d B V) 0)
    (hB : nabla d B = 0) (hjac : sameOn U (u * smoothJacobian Z V) (tail V)) :
    PreservesFormOn d B Z (tail V) u U := by
  let R := tail V
  change PreservesFormOn d B Z R u U
  unfold PreservesFormOn
  change sameOn U (u * ((R+euler R) * nabla d Z - (nabla d R - conn d * R) * euler Z)) R ∧
    sameOn U (u * ((R+euler R) * -D d Z - (-D d R) * euler Z)) (R * euler B) ∧
    sameOn U (u * ((nabla d R - conn d * R) * -D d Z - (-D d R) * nabla d Z)) (R * nabla d B)
  rw [form_first_jacobian]
  have first : sameOn U (u * smoothJacobian Z (X * R)) R := by
    intro z hz
    apply evaluate_eq_iff.mp
    rw [map_mul, ← Near.smoothJacobian (fun _ ↦ EventuallyEq.rfl) (near_tail (hV₀ z hz)), ← map_mul]
    exact evaluate_eq_iff.mpr (hjac z hz)
  have zD (z : ℂ) (hz : z ∈ U) :
      evaluateSeries z (-D d Z) = evaluateSeries z (euler B) * evaluateSeries z (nabla d Z) := by
    have hh := evaluate_eq_iff.mpr (hZ z hz)
    simp only [kernelOp, map_add, map_mul, map_zero] at hh
    rw [map_neg, eq_comm, eq_neg_iff_add_eq_zero, add_comm]
    exact hh
  have rD (z : ℂ) (hz : z ∈ U) :
      evaluateSeries z (-D d R) = evaluateSeries z (euler B) *
        evaluateSeries z (nabla d R - conn d * R) := by
    have hh := (Near.kernelOp (near_tail (hV₀ z hz)) d B).symm.trans (evaluate_eq_iff.mpr (hV z hz))
    rw [kernelOp_X_mul, map_mul, map_zero, mul_eq_zero] at hh
    have he := hh.resolve_left (evaluate_X_ne_zero z)
    simp only [map_add, map_mul] at he
    rw [map_neg, eq_comm, eq_neg_iff_add_eq_zero, add_comm]
    exact he
  refine ⟨first, ?_, ?_⟩
  · intro z hz
    apply evaluate_eq_iff.mp
    have he := evaluate_eq_iff.mpr (first z hz)
    rw [← form_first_jacobian] at he
    simp only [map_mul, map_sub, zD z hz, rD z hz]
    simp only [map_mul, map_sub] at he
    linear_combination evaluateSeries z (euler B) * he
  · intro z hz
    apply evaluate_eq_iff.mp
    rw [hB, mul_zero, map_zero]
    simp only [map_mul, map_sub, zD z hz, rD z hz]
    ring

end FormalNeighborhoods.Series
