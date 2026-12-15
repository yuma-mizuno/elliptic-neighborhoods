module

public import EllipticNeighborhoods.Formal.Euler
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Coefficientwise differentiation of formal changes of the normal parameter. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter
open scoped Topology

/-- The derivative of a one-parameter family of formal power series, taken coefficientwise. -/
def HasSeriesDerivAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (F : 𝕜 → ℂ⟦X⟧) (F' : ℂ⟦X⟧) (z : 𝕜) : Prop :=
  ∀ n : ℕ, HasDerivAt (fun w ↦ coeff n (F w)) (coeff n F') z

/-- Take the parameter derivative of every coefficient of a formal family. -/
def seriesDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (F : 𝕜 → ℂ⟦X⟧) (z : 𝕜) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ deriv (fun w ↦ coeff n (F w)) z

theorem coeff_seriesDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (F : 𝕜 → ℂ⟦X⟧) (z : 𝕜) (n : ℕ) :
    coeff n (seriesDeriv F z) = deriv (fun w ↦ coeff n (F w)) z :=
  coeff_mk n _

namespace HasSeriesDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
  {F G : 𝕜 → ℂ⟦X⟧} {F' G' : ℂ⟦X⟧} {z : 𝕜}

theorem const (a : ℂ⟦X⟧) (z : 𝕜) : HasSeriesDerivAt (fun _ ↦ a) 0 z := by
  intro n
  rw [map_zero]
  exact hasDerivAt_const z _

theorem of_differentiable (h : ∀ n : ℕ, DifferentiableAt 𝕜 (fun w ↦ coeff n (F w)) z) :
    HasSeriesDerivAt F (seriesDeriv F z) z := by
  intro n
  rw [coeff_seriesDeriv]
  exact (h n).hasDerivAt

theorem seriesDeriv_eq (h : HasSeriesDerivAt F F' z) : seriesDeriv F z = F' := by
  ext n
  rw [coeff_seriesDeriv, (h n).deriv]

theorem C {f : 𝕜 → ℂ} {f' : ℂ} (h : HasDerivAt f f' z) :
    HasSeriesDerivAt (fun w ↦ PowerSeries.C (f w)) (PowerSeries.C f') z := by
  intro n
  simp only [coeff_C]
  split_ifs
  · exact h
  · exact hasDerivAt_const z _

theorem add (hF : HasSeriesDerivAt F F' z) (hG : HasSeriesDerivAt G G' z) :
    HasSeriesDerivAt (fun w ↦ F w + G w) (F' + G') z := by
  intro n
  simpa only [map_add, Pi.add_apply] using (hF n).fun_add (hG n)

theorem mul (hF : HasSeriesDerivAt F F' z) (hG : HasSeriesDerivAt G G' z) :
    HasSeriesDerivAt (fun w ↦ F w * G w) (F' * G z + F z * G') z := by
  intro n
  simp only [map_add, coeff_mul, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun p _ ↦ (hF p.1).mul (hG p.2)

theorem pow (hF : HasSeriesDerivAt F F' z) (j : ℕ) :
    HasSeriesDerivAt (fun w ↦ F w ^ j) ((j : ℂ⟦X⟧) * F z ^ (j - 1) * F') z := by
  induction j with
  | zero => simpa only [pow_zero, Nat.cast_zero, zero_mul] using const (1 : ℂ⟦X⟧) z
  | succ j ih =>
    have hmul := ih.mul hF
    change HasSeriesDerivAt (fun w ↦ F w ^ j * F w) _ z at hmul
    simp only [pow_succ, Nat.cast_succ, Nat.succ_sub_one]
    convert hmul using 1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [show F z ^ j = F z ^ (j - 1) * F z by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]]
      ring

theorem congr_of_eventuallyEq (hF : HasSeriesDerivAt F F' z) (h : G =ᶠ[𝓝 z] F) :
    HasSeriesDerivAt G F' z := fun n ↦ (hF n).congr_of_eventuallyEq (h.mono fun _ hw ↦ congrArg _ hw)

private theorem coeff_mul_natCast (j n : ℕ) (f : ℂ⟦X⟧) :
    coeff n ((j : ℂ⟦X⟧) * f) = (j : ℂ) * coeff n f := by
  rw [← map_natCast (PowerSeries.C : ℂ →+* ℂ⟦X⟧), coeff_C_mul]

/-- The coefficientwise chain rule for a varying substitution of zero constant order. -/
theorem subst (hF : HasSeriesDerivAt F F' z) (hG : HasSeriesDerivAt G G' z)
    (hG0 : ∀ᶠ w in 𝓝 z, constantCoeff (G w) = 0) :
    HasSeriesDerivAt (fun w ↦ (F w).subst (G w))
      (F'.subst (G z) + G' * (d⁄dX (F z)).subst (G z)) z := by
  intro n
  have hGz : constantCoeff (G z) = 0 := hG0.self_of_nhds
  have hterm (j : ℕ) := (hF j).mul (hG.pow j n)
  have hs := HasDerivAt.fun_sum (u := Finset.range (n + 2)) fun j _ ↦ hterm j
  refine (hs.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hG0] with w hw
    simpa only [smul_eq_mul, Pi.mul_apply] using
      coeff_subst_eq_sum_range_of_lt (F w) hw (by omega : n < n + 2)
  · rw [map_add, coeff_subst_eq_sum_range_of_lt _ hGz (by omega : n < n + 2),
      coeff_mul_subst_eq_sum_range _ _ hGz]
    simp only [smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, map_zero, mul_zero, add_zero, Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_derivative, mul_assoc (↑(j + 1) : ℂ⟦X⟧), mul_comm (G z ^ j) G',
      coeff_mul_natCast, Nat.cast_succ]
    ring

end HasSeriesDerivAt

section Formal

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The exponential of a positive-order formal series. -/
def seriesExp (B : R⟦X⟧) : R⟦X⟧ := (PowerSeries.exp R).subst B

theorem constantCoeff_seriesExp {B : R⟦X⟧} (hB : constantCoeff B = 0) :
    constantCoeff (seriesExp B) = 1 := by
  simp [seriesExp, constantCoeff_subst_of_constantCoeff_zero' hB]

theorem derivative_seriesExp {B : R⟦X⟧} (hB : constantCoeff B = 0) :
    d⁄dX (seriesExp B) = d⁄dX B * seriesExp B := by
  rw [seriesExp, derivative_subst (.of_constantCoeff_zero' hB), derivative_exp, mul_comm]

/-- The transverse coordinate `X exp(B)` for a positive-order series `B`. -/
def exponentialCoordinate (B : R⟦X⟧) (hB : constantCoeff B = 0) : TauCeti.FormalCoordinate R :=
  ⟨X * seriesExp B, by simp, by rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_seriesExp hB]; exact isUnit_one⟩

theorem euler_exponentialCoordinate {B : R⟦X⟧} (hB : constantCoeff B = 0) :
    euler (exponentialCoordinate B hB).toPowerSeries =
      (1 + euler B) * (exponentialCoordinate B hB).toPowerSeries := by
  simp only [exponentialCoordinate, euler, X_mul_derivative_mul, derivative_X, mul_one, derivative_seriesExp hB]
  ring

theorem euler_subst_exponentialCoordinate (F : R⟦X⟧) {B : R⟦X⟧} (hB : constantCoeff B = 0) :
    euler ((exponentialCoordinate B hB).substAlgEquiv F) =
      (1 + euler B) * (exponentialCoordinate B hB).substAlgEquiv (euler F) := by
  let W := (exponentialCoordinate B hB).toPowerSeries
  have hW : HasSubst W := (exponentialCoordinate B hB).hasSubst
  simp only [TauCeti.FormalCoordinate.substAlgEquiv_apply]
  change euler (F.subst W) = (1 + euler B) * (euler F).subst W
  calc
    _ = euler W * (d⁄dX F).subst W := by
      rw [euler, derivative_subst hW, euler]
      ring
    _ = _ := by
      rw [euler_exponentialCoordinate hB, show euler F = X * d⁄dX F from rfl, subst_mul hW, subst_X hW]
      ring

omit [Algebra ℚ R] in
theorem isUnit_exponentialJacobian {B : R⟦X⟧} : IsUnit (1 + euler B) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, map_add, coeff_euler]
  simp

end Formal

theorem HasSeriesDerivAt.unique {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {F : 𝕜 → ℂ⟦X⟧} {F' F'' : ℂ⟦X⟧} {z : 𝕜}
    (hF : HasSeriesDerivAt F F' z) (hG : HasSeriesDerivAt F F'' z) : F' = F'' := by
  ext n
  exact (hF n).unique (hG n)

theorem HasSeriesDerivAt.seriesExp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {B : 𝕜 → ℂ⟦X⟧} {B' : ℂ⟦X⟧} {z : 𝕜} (hB : HasSeriesDerivAt B B' z)
    (hB0 : ∀ᶠ w in 𝓝 z, constantCoeff (B w) = 0) :
    HasSeriesDerivAt (fun w ↦ seriesExp (B w)) (B' * seriesExp (B z)) z := by
  have he := (HasSeriesDerivAt.const (PowerSeries.exp ℂ) z).subst hB hB0
  have hzero : (0 : ℂ⟦X⟧).subst (B z) = 0 := by
    rw [← coe_substAlgHom (.of_constantCoeff_zero' hB0.self_of_nhds), map_zero]
  rwa [derivative_exp, hzero, zero_add] at he

private def evaluateCoefficient {E : Type*} (S : Subalgebra ℂ (E → ℂ)) (w : E) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ : E ↦ ℂ) w).comp S.val.toRingHom

private def assembleFamily {E : Type*} {S : Subalgebra ℂ (E → ℂ)} (F : E → ℂ⟦X⟧)
    (hF : ∀ n : ℕ, (fun w ↦ coeff n (F w)) ∈ S) :
    S⟦X⟧ :=
  PowerSeries.mk fun n ↦ ⟨fun w ↦ coeff n (F w), hF n⟩

private theorem assembleFamily_evaluate {E : Type*} {S : Subalgebra ℂ (E → ℂ)} {w : E} (F : E → ℂ⟦X⟧)
    (hF : ∀ n : ℕ, (fun w ↦ coeff n (F w)) ∈ S) :
    PowerSeries.map (evaluateCoefficient S w) (assembleFamily F hF) = F w := by
  ext n
  rw [coeff_map, assembleFamily, coeff_mk]
  rfl

/-- Inverse substitution preserves membership in a parameter coefficient subalgebra. -/
theorem inverseSubstitution_coeff_mem {E : Type*} (S : Subalgebra ℂ (E → ℂ))
    (φ : E → TauCeti.FormalCoordinate ℂ)
    (hφ : ∀ n : ℕ, (fun w ↦ coeff n (φ w).toPowerSeries) ∈ S)
    (hstrict : ∀ w, coeff 1 (φ w).toPowerSeries = 1) (F : E → ℂ⟦X⟧)
    (hF : ∀ n : ℕ, (fun w ↦ coeff n (F w)) ∈ S) :
    ∀ n : ℕ, (fun w ↦ coeff n ((φ w).substAlgEquiv.symm (F w))) ∈ S := by
  let W := assembleFamily (fun w ↦ (φ w).toPowerSeries) hφ
  have h0 : constantCoeff W = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [W, assembleFamily, coeff_mk]
    apply Subtype.ext
    funext w
    exact (coeff_zero_eq_constantCoeff_apply _).trans (φ w).constantCoeff_toPowerSeries
  have h1 : coeff 1 W = 1 := by
    simp only [W, assembleFamily, coeff_mk]
    apply Subtype.ext
    funext w
    exact hstrict w
  let ψ : TauCeti.FormalCoordinate S := ⟨W, h0, h1 ▸ isUnit_one⟩
  have hmap (w : E) : ψ.map (evaluateCoefficient S w) = φ w := by
    apply TauCeti.FormalCoordinate.ext
    rw [TauCeti.FormalCoordinate.toPowerSeries_map]
    exact assembleFamily_evaluate (w := w) _ hφ
  let P := ψ.substAlgEquiv.symm (assembleFamily F hF)
  have hval (w : E) :
      PowerSeries.map (evaluateCoefficient S w) P = (φ w).substAlgEquiv.symm (F w) := by
    dsimp only [P]
    rw [TauCeti.FormalCoordinate.substAlgEquiv_symm, TauCeti.FormalCoordinate.map_substAlgEquiv,
      map_inv, hmap, assembleFamily_evaluate, ← TauCeti.FormalCoordinate.substAlgEquiv_symm]
  intro n
  have he : (fun w ↦ coeff n ((φ w).substAlgEquiv.symm (F w))) = (coeff n P).val := by
    funext w
    rw [← hval w, coeff_map]
    rfl
  rw [he]
  exact (coeff n P).property


/-- The strict exponential coordinate preserves membership in a parameter coefficient subalgebra. -/
theorem exponentialCoordinate_coeff_mem {E : Type*} (S : Subalgebra ℂ (E → ℂ))
    (B : E → ℂ⟦X⟧) (hB : ∀ n : ℕ, (fun w ↦ coeff n (B w)) ∈ S)
    (h0 : ∀ w, constantCoeff (B w) = 0) :
    ∀ n : ℕ, (fun w ↦ coeff n (exponentialCoordinate (B w) (h0 w)).toPowerSeries) ∈ S := by
  let L := assembleFamily B hB
  have hL : constantCoeff L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [L, assembleFamily, coeff_mk]
    apply Subtype.ext
    funext w
    exact (coeff_zero_eq_constantCoeff_apply _).trans (h0 w)
  let W := (exponentialCoordinate L hL).toPowerSeries
  have hval (w : E) : PowerSeries.map (evaluateCoefficient S w) W =
      (exponentialCoordinate (B w) (h0 w)).toPowerSeries := by
    rw [show W = X * seriesExp L from rfl, map_mul, map_X]
    have hmap : PowerSeries.map (evaluateCoefficient S w) (seriesExp L) = seriesExp (B w) := by
      unfold seriesExp
      have hs := PowerSeries.map_subst (h := evaluateCoefficient S w)
        (a := (L : MvPowerSeries Unit S)) (.of_constantCoeff_zero' hL) (PowerSeries.exp S)
      have ht : PowerSeries.map (evaluateCoefficient S w) ((PowerSeries.exp S).subst L) =
          ((PowerSeries.exp S).map (evaluateCoefficient S w)).subst
            (PowerSeries.map (evaluateCoefficient S w) L) := hs
      rw [ht, assembleFamily_evaluate, map_exp]
    rw [hmap]
    rfl
  intro n
  have he : (fun w ↦ coeff n (exponentialCoordinate (B w) (h0 w)).toPowerSeries) = (coeff n W).val := by
    funext w
    rw [← hval w, coeff_map]
    rfl
  rw [he]
  exact (coeff n W).property

section Parameter

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]

private def differentiableCoefficients (z : 𝕜) : Subalgebra ℂ (𝕜 → ℂ) where
  carrier := {f | DifferentiableAt 𝕜 f z}
  zero_mem' := differentiableAt_const _
  one_mem' := differentiableAt_const _
  add_mem' := DifferentiableAt.add
  mul_mem' := DifferentiableAt.mul
  algebraMap_mem' := fun _ ↦ differentiableAt_const _

/-- Inverse substitution preserves coefficientwise differentiability for a differentiable
family of strict coordinates. -/
theorem differentiableAt_inverseSubstitution {z : 𝕜} (φ : 𝕜 → TauCeti.FormalCoordinate ℂ)
    (hφ : ∀ n : ℕ, DifferentiableAt 𝕜 (fun w ↦ coeff n (φ w).toPowerSeries) z)
    (hstrict : ∀ w, coeff 1 (φ w).toPowerSeries = 1) (F : 𝕜 → ℂ⟦X⟧)
    (hF : ∀ n : ℕ, DifferentiableAt 𝕜 (fun w ↦ coeff n (F w)) z) :
    ∀ n : ℕ, DifferentiableAt 𝕜 (fun w ↦ coeff n ((φ w).substAlgEquiv.symm (F w))) z :=
  inverseSubstitution_coeff_mem (differentiableCoefficients z) φ hφ hstrict F hF

theorem HasSeriesDerivAt.exponentialCoordinate {B : 𝕜 → ℂ⟦X⟧} {B' : ℂ⟦X⟧} {z : 𝕜}
    (hB : HasSeriesDerivAt B B' z) (h0 : ∀ w, constantCoeff (B w) = 0) :
    HasSeriesDerivAt (fun w ↦ (exponentialCoordinate (B w) (h0 w)).toPowerSeries)
      (B' * (exponentialCoordinate (B z) (h0 z)).toPowerSeries) z := by
  have h := (HasSeriesDerivAt.const (X : ℂ⟦X⟧) z).mul (hB.seriesExp (Eventually.of_forall h0))
  change HasSeriesDerivAt (fun w ↦ X * EllipticNeighborhoods.seriesExp (B w))
    (B' * (X * EllipticNeighborhoods.seriesExp (B z))) z
  simpa only [zero_mul, zero_add, mul_left_comm (X : ℂ⟦X⟧) B'] using h

/-- For the coordinate `X exp(B)`, the parameter derivative in the new frame obeys the
logarithmic chain rule at every height. -/
theorem subst_parameter {F B : 𝕜 → ℂ⟦X⟧} {F' B' : ℂ⟦X⟧} {z : 𝕜}
    (hF : HasSeriesDerivAt F F' z) (hB : HasSeriesDerivAt B B' z)
    (h0 : ∀ w, constantCoeff (B w) = 0) :
    let I := fun w ↦ (exponentialCoordinate (B w) (h0 w)).substAlgEquiv
    let G := fun w ↦ (I w).symm (F w)
    ∃ G', HasSeriesDerivAt G G' z ∧ F' = I z G' + B' * I z (euler (G z)) := by
  let φ := fun w ↦ exponentialCoordinate (B w) (h0 w)
  let G := fun w ↦ (φ w).substAlgEquiv.symm (F w)
  have hW := hB.exponentialCoordinate h0
  have h1 (w : 𝕜) : coeff 1 (φ w).toPowerSeries = 1 := by
    exact (coeff_succ_X_mul 0 _).trans
      ((coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_seriesExp (h0 w)))
  have hd := differentiableAt_inverseSubstitution φ (fun n ↦ (hW n).differentiableAt) h1
    F (fun n ↦ (hF n).differentiableAt)
  let G' := PowerSeries.mk fun n ↦ deriv (fun w ↦ coeff n (G w)) z
  have hG : HasSeriesDerivAt G G' z := fun n ↦ by
    simp only [G', coeff_mk]
    exact (hd n).hasDerivAt
  refine ⟨G', hG, ?_⟩
  have h := hG.subst hW (Eventually.of_forall fun w ↦ (φ w).constantCoeff_toPowerSeries)
  have he (w : 𝕜) : (G w).subst (φ w).toPowerSeries = F w := by
    rw [← TauCeti.FormalCoordinate.substAlgEquiv_apply]
    exact (φ w).substAlgEquiv.apply_symm_apply _
  have h' := h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (he w).symm)
  change F' = (φ z).substAlgEquiv G' + B' * (φ z).substAlgEquiv (euler (G z))
  rw [(hF.unique h')]
  simp only [TauCeti.FormalCoordinate.substAlgEquiv_apply, euler, subst_mul (φ z).hasSubst,
    subst_X (φ z).hasSubst, mul_assoc]
  rfl

theorem subst_parameter_seriesDeriv {F B : 𝕜 → ℂ⟦X⟧} {F' B' : ℂ⟦X⟧} {z : 𝕜}
    (hF : HasSeriesDerivAt F F' z) (hB : HasSeriesDerivAt B B' z)
    (h0 : ∀ w, constantCoeff (B w) = 0) :
    let I := fun w ↦ (exponentialCoordinate (B w) (h0 w)).substAlgEquiv
    let G := fun w ↦ (I w).symm (F w)
    HasSeriesDerivAt G (seriesDeriv G z) z ∧
      F' = I z (seriesDeriv G z) + B' * I z (euler (G z)) := by
  obtain ⟨G', hG, he⟩ := subst_parameter hF hB h0
  dsimp only
  rw [hG.seriesDeriv_eq]
  exact ⟨hG, he⟩

end Parameter

end EllipticNeighborhoods
