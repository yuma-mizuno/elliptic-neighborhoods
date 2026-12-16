module

public import FormalNeighborhoods.DegreeNine.Plane.First.Symmetry
public import FormalNeighborhoods.DegreeNine.Scaling

/-! # The plane model with normalized first wall -/
public section
noncomputable section

namespace DegreeNine

open PowerSeries MvPolynomial FormalNeighborhoods
open FormalNeighborhoods.Walls (scaleRows)

/-- Rescale the normal variable and the defining homogeneous equation of a plane model. -/
theorem PlaneModel.exists_scale {τ : ℂ} {hτ : 0 < τ.im} {w : Walls}
    (P : PlaneModel τ hτ w) (c : ℂ) (hc : c ≠ 0) : Nonempty (PlaneModel τ hτ (scaleRows c w)) := by
  let F' := MvPolynomial.C c⁻¹ * P.F
  let y' := fun i ↦ dilate c (P.y i)
  have hy (p : PlanePolynomial) : aeval y' p = dilate c (aeval P.y p) :=
    (MvPolynomial.comp_aeval_apply P.y (dilate c) p).symm
  have hyRegular (i : Fin 3) : Regular (y' i) :=
    (regular_iff _).mpr (dilate_regular c ((regular_iff _).mp (P.regular i)))
  have hF : F'.IsHomogeneous 3 := by
    simpa [F'] using (MvPolynomial.isHomogeneous_C (σ := Fin 3) c⁻¹).mul P.cubic
  refine ⟨⟨F', hF, ?_, P.baseFree, ?_, P.fibers, y', hyRegular, ?_, ?_, ?_⟩⟩
  · intro p hp hzero
    have h₀ : aeval p P.F = 0 := by
      simpa only [F', map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
        mul_eq_zero, inv_ne_zero hc, false_or] using hzero
    obtain ⟨i, hi⟩ := P.smooth p hp h₀
    exact ⟨i, by simpa only [F', MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self_apply] using mul_ne_zero (inv_ne_zero hc) hi⟩
  · rw [P.image]
    ext x
    rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (d := fun _ ↦ 3) (fun _ ↦ P.cubic),
      TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (d := fun _ ↦ 3) (fun _ ↦ hF)]
    simp only [F', map_mul, MvPolynomial.eval_C, mul_eq_zero, inv_ne_zero hc, false_or]
  · intro i z
    simpa only [y', coeff_zero_dilate] using P.boundary i z
  · change aeval y' (MvPolynomial.C c⁻¹ * P.F) = PowerSeries.X
    rw [map_mul, MvPolynomial.aeval_C, hy, P.normal, dilate_X, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc, map_one, one_mul]
  · intro m
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change Numerator τ (scaleRows c w) m (aeval y' p)
      rw [hy]
      exact numerator_scale hτ c ((P.poles m).mapsTo hp)
    · intro p hp q hq h
      change aeval y' p = aeval y' q at h
      rw [hy, hy] at h
      exact (P.poles m).injOn hp hq (dilate_injective c hc h)
    · intro U hU
      have h : Numerator τ w m (dilate c⁻¹ U) := by
        simpa only [FormalNeighborhoods.Walls.scaleRows_scaleRows, inv_mul_cancel₀ hc,
          FormalNeighborhoods.Walls.scaleRows_one] using numerator_scale hτ c⁻¹ hU
      obtain ⟨p, hp, he⟩ := (P.poles m).surjOn h
      exact ⟨p, hp, by
        rw [hy, he, dilate_dilate, inv_mul_cancel₀ hc, dilate_one]⟩

/-- The projective cubic admits a standard wall model with the prescribed seed and all pole lifts. -/
theorem plane_cubic (τ : ℂ) (hτ : 0 < τ.im) : PlaneCubic τ hτ := by
  let t : UpperHalfPlane := ⟨τ,hτ⟩
  obtain ⟨w, P, hP, hL⟩ := exists_planeModel_lifts_with_equation t
  let c := w 1 0
  have hc : c ≠ 0 := first_entry_ne_zero_of_lifted_plane t P hP
  refine ⟨scaleRows c⁻¹ w, ?_, P.exists_scale c⁻¹ (inv_ne_zero hc), lifts_scale hτ hL⟩
  funext j
  have h := congrFun (first_row_eq_seed_mul t P hP) j
  change w 1 j = c * seed j at h
  change c⁻¹ ^ 1 * w 1 j = seed j
  rw [pow_one, h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end DegreeNine
