module

public import FormalNeighborhoods.DegreeNine.Plane.First.Symmetry
public import FormalNeighborhoods.DegreeNine.Scaling

/-! # The plane model with normalized first wall -/
public section
noncomputable section

namespace DegreeNine

open PowerSeries MvPolynomial

private theorem scaleSeries_comp (a b : ℂ) (U : Series) :
    scaleSeries a (scaleSeries b U) = scaleSeries (a*b) U := by
  ext j : 1
  funext z
  simp only [coeff_scaleSeries_apply, mul_pow, mul_assoc]

private theorem scaleSeries_unit (U : Series) : scaleSeries 1 U = U := by
  ext j : 1
  funext z
  simp only [coeff_scaleSeries_apply, one_pow, one_mul]

private theorem scaleWalls_comp (a b : ℂ) (w : Walls) :
    scaleWalls a (scaleWalls b w) = scaleWalls (a*b) w := by
  funext m j
  simp only [scaleWalls, mul_pow, mul_assoc]

private theorem scaleWalls_unit (w : Walls) : scaleWalls 1 w = w := by
  funext m j
  simp only [scaleWalls, one_pow, one_mul]

private theorem regular_scaleSeries (c : ℂ) {U : Series} (hU : Regular U) :
    Regular (scaleSeries c U) := by
  intro j
  rw [funext (coeff_scaleSeries_apply c U j)]
  exact ⟨(hU j).1.const_mul _, fun z ↦ congrArg (fun u ↦ c ^ j * u) ((hU j).2 z)⟩

private theorem numerator_scaleSeries {τ : ℂ} (c : ℂ) {w : Walls} {a : ℕ} {U : Series}
    (hU : Numerator τ w a U) : Numerator τ (scaleWalls c w) a (scaleSeries c U) := by
  refine ⟨regular_scaleSeries c hU.1, fun M ↦ ?_⟩
  apply jet_eq_jet_iff.mpr
  intro j hj
  rw [step_scale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, jet_eq_jet_iff.mp (hU.2 M) j hj]

private theorem aeval_scaleSeries (c : ℂ) (y : Fin 3 → Series) (p : PlanePolynomial) :
    aeval (fun i ↦ scaleSeries c (y i)) p = scaleSeries c (aeval y p) := by
  have h (U : Series) : affineNormalPull 0 (fun _ ↦ c) U = scaleSeries c U := by
    ext j : 1
    funext z
    rw [affineNormalPull_coeff, coeff_scaleSeries_apply, add_zero]
  simp_rw [← h]
  exact (DFunLike.congr_fun (MvPolynomial.comp_aeval y (affineNormalPull 0 (fun _ ↦ c))) p).symm

/-- Rescale the normal variable and the defining homogeneous equation of a plane model. -/
theorem PlaneModel.exists_scale {τ : ℂ} {hτ : 0 < τ.im} {w : Walls}
    (P : PlaneModel τ hτ w) (c : ℂ) (hc : c ≠ 0) : Nonempty (PlaneModel τ hτ (scaleWalls c w)) := by
  let F' := MvPolynomial.C c⁻¹ * P.F
  let y' := fun i ↦ scaleSeries c (P.y i)
  have hF : F'.IsHomogeneous 3 := by
    simpa [F'] using (MvPolynomial.isHomogeneous_C (σ := Fin 3) c⁻¹).mul P.cubic
  refine ⟨⟨F', hF, ?_, P.baseFree, ?_, P.fibers, y', fun i ↦ regular_scaleSeries c (P.regular i), ?_, ?_, ?_⟩⟩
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
    simpa only [y', coeff_scaleSeries_apply, pow_zero, one_mul] using P.boundary i z
  · change aeval y' (MvPolynomial.C c⁻¹ * P.F) = PowerSeries.X
    rw [map_mul, MvPolynomial.aeval_C, aeval_scaleSeries, P.normal, PowerSeries.rescale_X,
      PowerSeries.algebraMap_apply]
    change PowerSeries.C (fun _ ↦ c⁻¹) * (PowerSeries.C (fun _ ↦ c) * PowerSeries.X) = PowerSeries.X
    rw [← mul_assoc, ← map_mul]
    have he : (fun _ : ℂ ↦ c⁻¹) * (fun _ : ℂ ↦ c) = 1 := funext fun _ ↦ inv_mul_cancel₀ hc
    rw [he, map_one, one_mul]
  · intro m
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change Numerator τ (scaleWalls c w) m (aeval y' p)
      rw [aeval_scaleSeries]
      exact numerator_scaleSeries c ((P.poles m).mapsTo hp)
    · intro p hp q hq h
      change aeval y' p = aeval y' q at h
      simp only [y', aeval_scaleSeries] at h
      have hh := congrArg (scaleSeries c⁻¹) h
      simp only [scaleSeries_comp, inv_mul_cancel₀ hc, scaleSeries_unit] at hh
      exact (P.poles m).injOn hp hq hh
    · intro U hU
      have h := numerator_scaleSeries c⁻¹ hU
      rw [scaleWalls_comp, inv_mul_cancel₀ hc, scaleWalls_unit] at h
      obtain ⟨p, hp, he⟩ := (P.poles m).surjOn h
      exact ⟨p, hp, by
        rw [aeval_scaleSeries, he, scaleSeries_comp, mul_inv_cancel₀ hc, scaleSeries_unit]⟩

/-- The projective cubic admits a standard wall model with the prescribed seed and all pole lifts. -/
theorem plane_cubic (τ : ℂ) (hτ : 0 < τ.im) : PlaneCubic τ hτ := by
  let t : UpperHalfPlane := ⟨τ,hτ⟩
  obtain ⟨w, P, hP, hL⟩ := exists_planeModel_lifts_with_equation t
  let c := w 1 0
  have hc : c ≠ 0 := first_entry_ne_zero_of_lifted_plane t P hP
  refine ⟨scaleWalls c⁻¹ w, ?_, P.exists_scale c⁻¹ (inv_ne_zero hc), lifts_scale hL⟩
  funext j
  have h := congrFun (first_row_eq_seed_mul t P hP) j
  change w 1 j = c * seed j at h
  change c⁻¹ ^ 1 * w 1 j = seed j
  rw [pow_one, h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end DegreeNine
