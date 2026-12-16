module

public import FormalNeighborhoods.DegreeNine.Plane.Boundary
public import FormalNeighborhoods.DegreeNine.Bridge
import FormalNeighborhoods.Polar.Tower
import TauCeti.RingTheory.PowerSeries.Basic

/-! # The pole spaces from a lifted set of plane coordinates -/

public section
noncomputable section
namespace DegreeNine

open MvPolynomial PowerSeries
open FormalNeighborhoods

theorem plane_lift_boundary_eval (τ : UpperHalfPlane) (y : Fin 3 → Series)
    (hy : ∀ i z, coeff 0 (y i) z = coordinates τ τ.im_pos z i) (p : PlanePolynomial) :
    coeff 0 (aeval y p) = planeBoundaryEval τ p := by
  rw [coeff_zero_eq_constantCoeff_apply, ← PowerSeries.constantCoeffAlgHom_apply (A := ℂ),
    ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X, PowerSeries.constantCoeffAlgHom_apply]
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact funext (hy i)

private theorem homogeneous_div_planeEquation (τ : UpperHalfPlane) (n : ℕ) (hn : 3 ≤ n)
    (p : PlanePolynomial) (hp : p.IsHomogeneous n) (h : planeBoundaryEval τ p = 0) :
    ∃ q, q.IsHomogeneous (n-3) ∧ p = q * planeEquation τ := by
  have he : p ∈ RingHom.ker (planeBoundaryEval τ).toRingHom := RingHom.mem_ker.mpr h
  rw [planeBoundaryEval_kernel, Ideal.mem_span_singleton'] at he
  obtain ⟨q, hq⟩ := he
  let Q := homogeneousComponent (n-3) q
  refine ⟨Q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h :=
    weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right
      (f := q) (planeEquation_cubic τ : (planeEquation τ).IsWeightedHomogeneous (fun _ ↦ 1) 3) hn
  change homogeneousComponent n (q * planeEquation τ) = Q * planeEquation τ at h
  rwa [hq, homogeneousComponent_eq_self hp] at h

private theorem poleNumerator_leading (τ : UpperHalfPlane) (w : Walls) (m : ℕ) (U : Series)
    (hU : Numerator τ w m U) :
    coeff 0 U ∈ TauCeti.thetaSections (3*(3*m)) τ 0 0 := by
  have hm := (((numerator_iff τ τ.im_pos w m U).mp hU).trunc_polar).leading
  have he : 3*(3*m) = 9*m := by ring
  rw [coeff_coe_trunc_of_lt (show 0 < m+1 by omega)] at hm
  rw [he]
  exact hm

set_option maxHeartbeats 800000 in
theorem poles_bijective_of_lifted_coordinates (τ : UpperHalfPlane) (w : Walls)
    (y : Fin 3 → Series)
    (hb : ∀ i z, coeff 0 (y i) z = coordinates τ τ.im_pos z i)
    (hn : aeval y (planeEquation τ) = PowerSeries.X)
    (hI : ∀ (m : ℕ) (p : PlanePolynomial), p.IsHomogeneous (3*m) → Numerator τ w m (aeval y p))
    (m : ℕ) : Set.BijOn (aeval y) (homogeneousSubmodule (Fin 3) ℂ (3*m) : Set PlanePolynomial)
      {U | Numerator τ w m U} := by
  have hl := plane_lift_boundary_eval τ y hb
  have hmap (m : ℕ) : Set.MapsTo (aeval y)
      (homogeneousSubmodule (Fin 3) ℂ (3*m) : Set PlanePolynomial) {U | Numerator τ w m U} :=
    fun p hp ↦ hI m p hp
  have hkernel (m : ℕ) (p : PlanePolynomial) (hp : p.IsHomogeneous (3*m)) (he : aeval y p = 0) :
      p = 0 := by
    induction m generalizing p with
    | zero =>
      have he0 := congrArg (coeff 0) he
      rw [hl, map_zero, ← homogeneousComponent_eq_self hp, homogeneousComponent_zero, aeval_C] at he0
      have hh := congrFun he0 0
      change p.coeff 0 = 0 at hh
      rw [← homogeneousComponent_eq_self hp, homogeneousComponent_zero, hh, map_zero]
    | succ m ih =>
      have hp0 : planeBoundaryEval τ p = 0 := by rw [← hl, he, map_zero]
      obtain ⟨q, hq, rfl⟩ := homogeneous_div_planeEquation τ (3*(m+1)) (by omega) p hp hp0
      rw [show 3*(m+1)-3 = 3*m by omega] at hq
      have hqx : PowerSeries.X * aeval y q = PowerSeries.X * 0 := by
        simpa only [map_mul, hn, mul_zero, mul_comm PowerSeries.X, zero_mul] using he
      rw [ih q hq (PowerSeries.X_mul_cancel hqx), zero_mul]
  have hlead (m : ℕ) (U : Series) (hU : Numerator τ w m U) :
      ∃ p : PlanePolynomial, p.IsHomogeneous (3*m) ∧ coeff 0 (aeval y p) = coeff 0 U := by
    have hu := poleNumerator_leading τ w m U hU
    change coeff 0 U ∈ (TauCeti.thetaSections (3*(3*m)) τ 0 0 : Set _) at hu
    rw [← planeBoundaryEval_image] at hu
    obtain ⟨p, hp, he⟩ := hu
    exact ⟨p, hp, (hl p).trans he⟩
  have hsurj (m : ℕ) : Set.SurjOn (aeval y)
      (homogeneousSubmodule (Fin 3) ℂ (3*m) : Set PlanePolynomial) {U | Numerator τ w m U} := by
    induction m with
    | zero =>
      intro U hU
      change Numerator τ w 0 U at hU
      obtain ⟨p, hp, hc⟩ := hlead 0 U hU
      have hV := (numerator_iff τ τ.im_pos w 0 _).mp (hI 0 p hp)
      have hU' := (numerator_iff τ τ.im_pos w 0 _).mp hU
      have he : FormalNeighborhoods.EqBelow 1 (aeval y p) U := by
        apply jet_eq_jet_iff.mpr
        intro j hj
        have hj' : j = 0 := by omega
        rwa [hj']
      exact ⟨p, hp, fullLift_subsingleton (d := data τ τ.im_pos) w slopeCut 0 U ⟨hV, he⟩ ⟨hU', rfl⟩⟩
    | succ m ih =>
      intro U hU
      change Numerator τ w (m+1) U at hU
      obtain ⟨p, hp', hc⟩ := hlead (m+1) U hU
      have hV := (numerator_iff τ τ.im_pos w (m+1) _).mp (hI (m+1) p hp')
      have hU' := (numerator_iff τ τ.im_pos w (m+1) _).mp hU
      let Z := U - aeval y p
      have hz : coeff 0 Z = 0 := by simp only [Z, map_sub, hc, sub_self]
      have hZ := (hU'.sub hV).tail hz
      have hT := (numerator_iff τ τ.im_pos w m _).mpr hZ
      obtain ⟨q, hq, hqe⟩ := ih hT
      have hq' : q.IsHomogeneous (3*m) := hq
      have hmul := hq'.mul (planeEquation_cubic τ)
      rw [show 3*m+3 = 3*(m+1) by omega] at hmul
      refine ⟨p + q * planeEquation τ, hp'.add hmul, ?_⟩
      rw [map_add, map_mul, hn, hqe, mul_comm _ PowerSeries.X, x_mul_tail_of_zero hz]
      simp [Z]
  refine ⟨hmap m, ?_, hsurj m⟩
  intro p hp q hq he
  have hp' : p.IsHomogeneous (3*m) := hp
  have hq' : q.IsHomogeneous (3*m) := hq
  exact sub_eq_zero.mp (hkernel m (p-q) (hp'.sub hq') (by rw [map_sub, he, sub_self]))

/-- The projective cubic and its pole spaces follow from coordinates satisfying the lifted equation and invariance. -/
theorem planeModel_of_lifted_coordinates (τ : UpperHalfPlane) (w : Walls)
    (y : Fin 3 → Series) (hr : ∀ i, Regular (y i))
    (hb : ∀ i z, coeff 0 (y i) z = coordinates τ τ.im_pos z i)
    (hn : aeval y (planeEquation τ) = PowerSeries.X)
    (hI : ∀ (m : ℕ) (p : PlanePolynomial), p.IsHomogeneous (3*m) → Numerator τ w m (aeval y p)) :
    Nonempty (PlaneModel τ τ.im_pos w) :=
  ⟨⟨planeEquation τ, planeEquation_cubic τ, planeEquation_smooth τ, planeCoordinates_baseFree τ,
    planeCoordinates_range τ, planeCoordinates_fibers τ, y, hr, hb, hn,
    poles_bijective_of_lifted_coordinates τ w y hb hn hI⟩⟩


/-- The bijection on pole spaces lifts every prescribed leading section. -/
theorem lifts_of_planeModel (τ : UpperHalfPlane) (w : Walls) (C : PlaneModel τ τ.im_pos w) : Lifts τ w := by
  intro m hm f
  have hf : f.val ∈ (TauCeti.thetaSections (3*(3*m)) τ 0 0 : Set _) := by
    rw [show 3*(3*m) = 9*m by ring]
    exact f.property
  rw [← planeBoundaryEval_image] at hf
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨aeval C.y p, (C.poles m).mapsTo hp,
    (plane_lift_boundary_eval τ C.y C.boundary p).trans he⟩

/-- It suffices to realize the normalized seed and the invariant lifted plane coordinates. -/
theorem plane_cubic_of_lifted_coordinates (τ : UpperHalfPlane) (w : Walls)
    (hs : w 1 = seed) (y : Fin 3 → Series) (hr : ∀ i, Regular (y i))
    (hb : ∀ i z, coeff 0 (y i) z = coordinates τ τ.im_pos z i)
    (hn : aeval y (planeEquation τ) = PowerSeries.X)
    (hI : ∀ (m : ℕ) (p : PlanePolynomial), p.IsHomogeneous (3*m) → Numerator τ w m (aeval y p)) :
    ∃ w : Walls, w 1 = seed ∧ Nonempty (PlaneModel τ τ.im_pos w) ∧ Lifts τ w := by
  obtain ⟨C⟩ := planeModel_of_lifted_coordinates τ w y hr hb hn hI
  exact ⟨w, hs, ⟨C⟩, lifts_of_planeModel τ w C⟩

end DegreeNine