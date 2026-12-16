module

public import FormalNeighborhoods.Theta.Cubic.Interpolation
public import FormalNeighborhoods.Formal.PullPerturbation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import FormalNeighborhoods.Polar.Periodic
public import TauCeti.Analysis.Calculus.PeriodicDeriv

/-! # The formal deck transition of the cubic frame -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CubicPresentation

open PowerSeries WallConstantTerm
open scoped Matrix

/-- Translate an entire periodic function by a complex displacement. -/
def shiftCylinder (a : CylinderFunctions) (t : ℂ) : CylinderFunctions :=
  ⟨fun z ↦ a.val (z+t), a.property.1.comp (differentiable_id.add_const t), fun z ↦ by
    simpa only [add_right_comm z 1 t] using a.property.2 (z+t)⟩

/-- The complex derivative of an entire periodic function, regarded as another cylinder function. -/
def derivCylinder (a : CylinderFunctions) : CylinderFunctions :=
  ⟨deriv a.val, fun z ↦ (a.property.1.analyticAt z).deriv.differentiableAt, Function.Periodic.deriv (a.property.2 : Function.Periodic a.val 1)⟩

/-- Boundary gauge of the order-three line bundle. -/
def thetaMultiplier (τ : UpperHalfPlane) : CylinderFunctions := by
  refine ⟨TauCeti.thetaFactor 3 τ 0 0 0 1, ?_, ?_⟩
  · have he : TauCeti.thetaFactor 3 τ 0 0 0 1 =
        fun z ↦ Complex.exp (-(Real.pi*Complex.I*3*(τ : ℂ))-2*Real.pi*Complex.I*3*z) :=
      funext fun z ↦ by norm_num [TauCeti.thetaFactor_def]
    rw [he]
    fun_prop
  · intro z
    rw [TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-3, ?_⟩
    push_cast
    ring

theorem boundary_shift (τ : UpperHalfPlane) (i : Fin 3) (z : ℂ) :
    coordinates τ i (z+τ) = (thetaMultiplier τ).val z * coordinates τ i z := by
  have he := TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections (sectionAt τ i).property 0 1 z
  norm_num at he
  simpa [coordinates, thetaMultiplier, TauCeti.thetaFactor_def] using he

/-- The linearization in the base, transverse and scaling variables. -/
private def deckFrame (τ : UpperHalfPlane) (ν : TransverseField τ) :
    Matrix (Fin 3) (Fin 3) CylinderFunctions :=
  fun i ↦ ![shiftCylinder (derivCylinder (cylinderBoundary τ i)) τ,
    shiftCylinder (ν.coeffs i) τ, - shiftCylinder (cylinderBoundary τ i) τ]

private theorem deckFrame_det (τ : UpperHalfPlane) (ν : TransverseField τ) :
    (deckFrame τ ν).det = -1 := by
  apply Subtype.ext
  funext z
  let ez : CylinderFunctions →+* ℂ := (Pi.evalRingHom _ z).comp cylinderFunctions.val.toRingHom
  change ez (deckFrame τ ν).det = -1
  rw [RingHom.map_det]
  have h := congrFun (congrArg Subtype.val ν.normalized) (z+τ)
  have he := coordinates_cross_deriv τ (z+τ)
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  simp only [cross_apply] at h0 h1 h2
  change coordinates τ 1 (z+τ) * deriv (coordinates τ 2) (z+τ) -
    coordinates τ 2 (z+τ) * deriv (coordinates τ 1) (z+τ) = _ at h0
  change coordinates τ 2 (z+τ) * deriv (coordinates τ 0) (z+τ) -
    coordinates τ 0 (z+τ) * deriv (coordinates τ 2) (z+τ) = _ at h1
  change coordinates τ 0 (z+τ) * deriv (coordinates τ 1) (z+τ) -
    coordinates τ 1 (z+τ) * deriv (coordinates τ 0) (z+τ) = _ at h2
  simp only [Fin.sum_univ_three, Subalgebra.coe_add, Subalgebra.coe_mul,
    Subalgebra.coe_one, Pi.add_apply, Pi.mul_apply, Pi.one_apply] at h
  change (ν.coeffs 0).val (z+τ) * (gradient τ 0).val (z+τ) +
    (ν.coeffs 1).val (z+τ) * (gradient τ 1).val (z+τ) +
    (ν.coeffs 2).val (z+τ) * (gradient τ 2).val (z+τ) = 1 at h
  rw [← h0, ← h1, ← h2] at h
  rw [Matrix.det_fin_three]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hm₀ (i : Fin 3) : ez (deckFrame τ ν i 0) = deriv (coordinates τ i) (z+τ) := rfl
  have hm₁ (i : Fin 3) : ez (deckFrame τ ν i 1) = (ν.coeffs i).val (z+τ) := rfl
  have hm₂ (i : Fin 3) : ez (deckFrame τ ν i 2) = -coordinates τ i (z+τ) := rfl
  simp only [hm₀, hm₁, hm₂]
  linear_combination -h

/-- Pointwise solution of the linear system at one order of the deck substitution. -/
private def deckCorrection (τ : UpperHalfPlane) (ν : TransverseField τ) (residual : Fin 3 → CylinderFunctions) :
    Fin 3 → CylinderFunctions := (- (deckFrame τ ν).adjugate) *ᵥ residual

private theorem deckCorrection_apply (τ : UpperHalfPlane) (ν : TransverseField τ)
    (residual : Fin 3 → CylinderFunctions) :
    deckFrame τ ν *ᵥ deckCorrection τ ν residual = residual := by
  rw [deckCorrection, Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.mul_adjugate, deckFrame_det]
  have he : -((-1 : CylinderFunctions) • (1 : Matrix (Fin 3) (Fin 3) CylinderFunctions)) = 1 := by
    ext i j
    simp [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  rw [he, Matrix.one_mulVec]


private def RegularSeries (A : Series) : Prop := Entire A ∧ PeriodicSeries A

private theorem regular_C (f : CylinderFunctions) : RegularSeries (C f.val) := by
  constructor
  · intro j z
    rw [coeff_C]
    split_ifs
    · exact f.property.1.analyticAt z
    · exact analyticAt_const
  · intro j z
    rw [coeff_C]
    split_ifs
    · exact f.property.2 z
    · rfl

private theorem regular_add {A B : Series} (ha : RegularSeries A) (hb : RegularSeries B) :
    RegularSeries (A+B) := by
  constructor
  · intro j z
    rw [map_add]
    exact (ha.1 j z).add (hb.1 j z)
  · intro j z
    simp only [map_add, Pi.add_apply, ha.2 j z, hb.2 j z]

private theorem regular_sub {A B : Series} (ha : RegularSeries A) (hb : RegularSeries B) :
    RegularSeries (A-B) :=
  ⟨ha.1.sub hb.1, PeriodicSeries.sub ha.2 hb.2⟩

private theorem regular_mul {A B : Series} (ha : RegularSeries A) (hb : RegularSeries B) :
    RegularSeries (A*B) :=
  ⟨ha.1.mul hb.1, PeriodicSeries.mul ha.2 hb.2⟩

private theorem regular_X : RegularSeries (PowerSeries.X : Series) := by
  refine ⟨Entire.X, ?_⟩
  intro j z
  rw [coeff_X]
  split_ifs <;> rfl

private theorem regular_X_pow (m : ℕ) : RegularSeries ((PowerSeries.X : Series)^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact by simpa using regular_C (1 : CylinderFunctions)
  | succ m ih => rw [pow_succ]; exact regular_mul ih regular_X

private theorem regular_formalCoordinates (τ : UpperHalfPlane) (ν : TransverseField τ) (i : Fin 3) :
    RegularSeries (formalCoordinates τ ν i) :=
  ⟨formalCoordinates_entire τ ν i, formalCoordinates_periodic τ ν i⟩

private def deckBase (τ : UpperHalfPlane) : Series := C (fun z ↦ z+(τ : ℂ))

private theorem entire_deckBase (τ : UpperHalfPlane) : Entire (deckBase τ) := by
  intro j z
  rw [deckBase, coeff_C]
  split_ifs
  · exact analyticAt_id.add analyticAt_const
  · exact analyticAt_const

private structure DeckApproximation (τ : UpperHalfPlane) (ν : TransverseField τ) (m : ℕ) where
  shift : Series
  transverse : Series
  scale : Series
  regularShift : RegularSeries shift
  regularTransverse : RegularSeries transverse
  regularScale : RegularSeries scale
  initShift : coeff 0 shift = 0
  initTransverse : coeff 0 transverse = 0
  initScale : coeff 0 scale = 1
  relation : ∀ i, AgreeBelow (m+1)
    (Series.pull (deckBase τ + shift) transverse (formalCoordinates τ ν i))
    (C (thetaMultiplier τ).val * scale * formalCoordinates τ ν i)

private theorem DeckApproximation.base_coeff {τ : UpperHalfPlane} {ν : TransverseField τ} {m : ℕ}
    (A : DeckApproximation τ ν m) : coeff 0 (deckBase τ + A.shift) = fun z ↦ z+(τ : ℂ) := by
  rw [map_add, A.initShift, add_zero, deckBase, coeff_zero_C]

private def initialDeckApproximation (τ : UpperHalfPlane) (ν : TransverseField τ) : DeckApproximation τ ν 0 where
  shift := 0
  transverse := 0
  scale := 1
  regularShift := by simpa using regular_C (0 : CylinderFunctions)
  regularTransverse := by simpa using regular_C (0 : CylinderFunctions)
  regularScale := by simpa using regular_C (1 : CylinderFunctions)
  initShift := map_zero _
  initTransverse := map_zero _
  initScale := coeff_zero_one
  relation := fun i j hj ↦ by
    have hj' : j = 0 := by omega
    subst j
    funext z
    rw [add_zero, Series.coeff_zero_pull, deckBase, coeff_zero_C]
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_C,
      mul_one, Pi.mul_apply]
    simp only [← coeff_zero_eq_constantCoeff_apply, formalCoordinates_boundary]
    exact boundary_shift τ i z

private def perturb (m : ℕ) (u : CylinderFunctions) : Series := PowerSeries.X^m * C u.val

private theorem regular_perturb (m : ℕ) (u : CylinderFunctions) : RegularSeries (perturb m u) :=
  regular_mul (regular_X_pow m) (regular_C u)

private theorem perturb_agree (m : ℕ) (u : CylinderFunctions) : AgreeBelow m (perturb m u) 0 := by
  intro j hj
  rw [perturb, coeff_X_pow_mul', ite_eq_right (not_le_of_gt hj), map_zero]

private theorem perturb_coeff (m : ℕ) (u : CylinderFunctions) : coeff m (perturb m u) = u.val := by
  rw [perturb, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_C]

private theorem perturb_coeff₀ {m : ℕ} (hm : 0 < m) (u : CylinderFunctions) : coeff 0 (perturb m u) = 0 :=
  (perturb_agree m u 0 hm).trans (map_zero _)

private theorem perturb_scale {τ : UpperHalfPlane} {ν : TransverseField τ} {m : ℕ}
    (L : Series) (u : CylinderFunctions) (i : Fin 3) (z : ℂ) :
    coeff m (C (thetaMultiplier τ).val * (L + perturb m u) * formalCoordinates τ ν i) z =
      coeff m (C (thetaMultiplier τ).val * L * formalCoordinates τ ν i) z +
        u.val z * coordinates τ i (z+τ) := by
  rw [mul_add, add_mul, map_add, Pi.add_apply]
  congr 1
  rw [show C (thetaMultiplier τ).val * perturb m u * formalCoordinates τ ν i =
      PowerSeries.X^m * (C (thetaMultiplier τ).val * C u.val * formalCoordinates τ ν i) by
        rw [perturb]; ring,
    coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_mul, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, formalCoordinates_boundary, boundary_shift]
  simp only [Pi.mul_apply]
  ring

private theorem correction_coefficients (τ : UpperHalfPlane) (ν : TransverseField τ)
    (R : Fin 3 → CylinderFunctions) (i : Fin 3) (z : ℂ) :
    deriv (coordinates τ i) (z+τ) * (deckCorrection τ ν R 0).val z +
      (ν.coeffs i).val (z+τ) * (deckCorrection τ ν R 1).val z -
      coordinates τ i (z+τ) * (deckCorrection τ ν R 2).val z = (R i).val z := by
  have he := congrFun (congrArg Subtype.val (congrFun (deckCorrection_apply τ ν R) i)) z
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Subalgebra.coe_add, Subalgebra.coe_mul,
    Pi.add_apply, Pi.mul_apply] at he
  change deriv (coordinates τ i) (z+τ) * (deckCorrection τ ν R 0).val z +
    (ν.coeffs i).val (z+τ) * (deckCorrection τ ν R 1).val z +
    (-coordinates τ i (z+τ)) * (deckCorrection τ ν R 2).val z = (R i).val z at he
  linear_combination he

private def DeckApproximation.next {τ : UpperHalfPlane} {ν : TransverseField τ} {n : ℕ}
    (A : DeckApproximation τ ν n) :
    {B : DeckApproximation τ ν (n+1) // AgreeBelow (n+1) B.shift A.shift ∧
      AgreeBelow (n+1) B.transverse A.transverse ∧ AgreeBelow (n+1) B.scale A.scale} := by
  let m := n+1
  let y := formalCoordinates τ ν
  let Z := deckBase τ + A.shift
  let V := A.transverse
  let L := A.scale
  let factor := C (thetaMultiplier τ).val
  have hZ₀ : coeff 0 Z = fun z ↦ z+(τ : ℂ) := A.base_coeff
  have eZ : Entire Z := by
    intro j z
    rw [map_add]
    exact ((entire_deckBase τ) j z).add (A.regularShift.1 j z)
  have pZ : PeriodicSeries (Z-C (coeff 0 Z)) := by
    rw [hZ₀, show Z - C (fun z ↦ z+(τ : ℂ)) = A.shift by
      change deckBase τ + A.shift - deckBase τ = _; abel]
    exact A.regularShift.2
  let E (i : Fin 3) := factor * L * y i - Series.pull Z V (y i)
  have hE (i : Fin 3) : RegularSeries (E i) :=
    regular_sub (regular_mul (regular_mul (regular_C (thetaMultiplier τ)) A.regularScale)
      (regular_formalCoordinates τ ν i))
      ⟨eZ.pull A.regularTransverse.1 (formalCoordinates_entire τ ν i),
        Series.pull_periodic_of_shift hZ₀ pZ A.regularTransverse.2 (formalCoordinates_periodic τ ν i)⟩
  let r (i : Fin 3) : CylinderFunctions := ⟨coeff m (E i), fun z ↦ ((hE i).1 m z).differentiableAt, (hE i).2 m⟩
  let u := deckCorrection τ ν r
  let dZ := perturb m (u 0)
  let dV := perturb m (u 1)
  let dL := perturb m (u 2)
  have hZ' : AgreeBelow m (Z+dZ) Z := by
    simpa only [add_zero] using (AgreeBelow.refl m Z).add (perturb_agree m (u 0))
  have hV' : AgreeBelow m (V+dV) V := by
    simpa only [add_zero] using (AgreeBelow.refl m V).add (perturb_agree m (u 1))
  have hL' : AgreeBelow m (L+dL) L := by
    simpa only [add_zero] using (AgreeBelow.refl m L).add (perturb_agree m (u 2))
  refine ⟨⟨A.shift+dZ, V+dV, L+dL, regular_add A.regularShift (regular_perturb m (u 0)),
    regular_add A.regularTransverse (regular_perturb m (u 1)), regular_add A.regularScale (regular_perturb m (u 2)),
    ?_, ?_, ?_, ?_⟩, ?_, hV', hL'⟩
  · rw [map_add, A.initShift, perturb_coeff₀ (by omega), add_zero]
  · rw [map_add, A.initTransverse, perturb_coeff₀ (by omega), add_zero]
  · rw [map_add, A.initScale, perturb_coeff₀ (by omega), add_zero]
  · intro i j hj
    change coeff j (Series.pull (deckBase τ + (A.shift+dZ)) (V+dV) (y i)) =
      coeff j (factor * (L+dL) * y i)
    rw [← add_assoc]
    obtain hlt | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
    · rw [Series.pull_agree_coordinates hZ' hV' (y i) j hlt,
        ((AgreeBelow.refl m factor).mul hL' |>.mul (AgreeBelow.refl m (y i))) j hlt]
      exact A.relation i j hlt
    · funext z
      have hh := Series.coeff_pull_linear_update (F := y i) (by omega : 0 < m) hZ' hV'
        A.initTransverse z
      rw [hZ₀] at hh
      simp only [map_add, Pi.add_apply, dZ, dV, perturb_coeff, add_sub_cancel_left, y,
        formalCoordinates_boundary, formalCoordinates_first] at hh
      have hc := correction_coefficients τ ν r i z
      change _ = coeff m (E i) z at hc
      simp only [E, map_sub, Pi.sub_apply] at hc
      rw [perturb_scale]
      linear_combination hh + hc
  · simpa only [add_zero] using (AgreeBelow.refl m A.shift).add (perturb_agree m (u 0))


/-- The order-by-order transition in the base variable, normal variable, and projective scale. -/
structure DeckTransition (τ : UpperHalfPlane) (ν : TransverseField τ) where
  Z : Series
  V : Series
  L : Series
  entireZ : Entire Z
  entireV : Entire V
  entireL : Entire L
  periodicZ : PeriodicSeries (Z - C (fun z ↦ z+(τ : ℂ)))
  periodicV : PeriodicSeries V
  periodicL : PeriodicSeries L
  initZ : coeff 0 Z = fun z ↦ z+(τ : ℂ)
  initV : coeff 0 V = 0
  initL : coeff 0 L = 1
  relation : ∀ i, Series.pull Z V (formalCoordinates τ ν i) =
    C (thetaMultiplier τ).val * L * formalCoordinates τ ν i

/-- Assemble the compatible finite jet solutions of the transition equations. -/
theorem exists_deckTransition (τ : UpperHalfPlane) (ν : TransverseField τ) : Nonempty (DeckTransition τ ν) := by
  let A (n : ℕ) : DeckApproximation τ ν n :=
    Nat.rec (initialDeckApproximation τ ν) (fun _ a ↦ a.next.val) n
  let S := assemble fun n ↦ (A n).shift
  let V := assemble fun n ↦ (A n).transverse
  let L := assemble fun n ↦ (A n).scale
  have hS (n : ℕ) : AgreeBelow (n+1) S (A n).shift := by
    have hs (k : ℕ) : AgreeBelow (k+1) (A (k+1)).shift (A k).shift := (A k).next.property.1
    exact (assemble_spec _ (fun k ↦ (hs k).mono (by omega)) (n+1)).trans (hs n)
  have hV (n : ℕ) : AgreeBelow (n+1) V (A n).transverse := by
    have hs (k : ℕ) : AgreeBelow (k+1) (A (k+1)).transverse (A k).transverse := (A k).next.property.2.1
    exact (assemble_spec _ (fun k ↦ (hs k).mono (by omega)) (n+1)).trans (hs n)
  have hL (n : ℕ) : AgreeBelow (n+1) L (A n).scale := by
    have hs (k : ℕ) : AgreeBelow (k+1) (A (k+1)).scale (A k).scale := (A k).next.property.2.2
    exact (assemble_spec _ (fun k ↦ (hs k).mono (by omega)) (n+1)).trans (hs n)
  refine ⟨⟨deckBase τ + S, V, L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j z
    rw [map_add, hS j j (by omega)]
    exact ((entire_deckBase τ) j z).add ((A j).regularShift.1 j z)
  · intro j z
    rw [hV j j (by omega)]
    exact (A j).regularTransverse.1 j z
  · intro j z
    rw [hL j j (by omega)]
    exact (A j).regularScale.1 j z
  · rw [show deckBase τ + S - C (fun z ↦ z+(τ : ℂ)) = S by change deckBase τ + S - deckBase τ = _; abel]
    intro j
    rw [hS j j (by omega)]
    exact (A j).regularShift.2 j
  · intro j
    rw [hV j j (by omega)]
    exact (A j).regularTransverse.2 j
  · intro j
    rw [hL j j (by omega)]
    exact (A j).regularScale.2 j
  · rw [map_add, hS 0 0 (by omega), (A 0).initShift, add_zero, deckBase, coeff_zero_C]
  · exact (hV 0 0 (by omega)).trans (A 0).initTransverse
  · exact (hL 0 0 (by omega)).trans (A 0).initScale
  · intro i
    apply PowerSeries.ext
    intro j
    rw [Series.pull_agree_coordinates ((AgreeBelow.refl _ _).add (hS j)) (hV j) _ j (by omega),
      (((AgreeBelow.refl _ _).mul (hL j)).mul (AgreeBelow.refl _ _)) j (by omega)]
    exact (A j).relation i j (by omega)

/-- A formal deck transition for the cubic coordinates and the chosen transverse field. -/
def deckTransition (τ : UpperHalfPlane) (ν : TransverseField τ) : DeckTransition τ ν :=
  Classical.choice (exists_deckTransition τ ν)

end FormalNeighborhoods.CubicPresentation
