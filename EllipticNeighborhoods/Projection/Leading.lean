module

public import EllipticNeighborhoods.Projection.HarmonicLinear
public import EllipticNeighborhoods.Analysis.Torus

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set Series
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}

private theorem clears_top_transition {m : ℕ} {f : g.S.M → ℂ}
    {i j : g.Chart} {z : ℂ} {l : ℤ × ℤ} (hz : z ∈ i.U) (hw : d.shift l z ∈ j.U)
    {u v : Plane → ℂ} (hu : Clears i m f u) (hv : Clears j m f v) :
    v (d.shift l z, 0) = jac (change i j) (z, 0) ^ m * u (z, 0) := by
  have ho : Overlap i j z (d.shift l z) := ⟨hz, hw, d.proj_shift l z⟩
  have hx : evaluate z (alongTransition (change i j) X) =
      evaluate z (i.transT j) := by
    exact evaluate_eq_iff.mpr (pull_X_at ho.T0.eq_of_nhds)
  have hz0 : constantCoeff (evaluate z (i.transT j)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evaluate]
    exact ho.T0.eq_of_nhds
  obtain ⟨R, hR⟩ := X_dvd_iff.mpr hz0
  have hj : coeff 0 R = jac (change i j) (z, 0) := by
    have hh := congrArg (coeff 1) hR
    rw [coeff_evaluate, ho.T1, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul] at hh
    exact hh.symm
  have he := evaluate_clears_transition_mul hz hw hu hv
  rw [hx, hR, mul_pow, mul_assoc] at he
  have hc := congrArg (coeff m) he
  simp only [coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self, coeff_evaluate] at hc
  change coeff 0 (pull (i.transZ j) (i.transT j) (jet v)) z = _ at hc
  rw [coeff_zero_pull, ho.Z0, coeff_jet_zero, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
    hj, coeff_evaluate, coeff_jet_zero] at hc
  exact hc

/-- The leading harmonic coefficient is a holomorphic theta section of the pole degree. -/
theorem HarmonicExpansion.leading_mem_thetaSections (hp : IsHarmonic g Ω p)
    {m : ℕ} {a : Am g.S m} {F : Series} (hF : HarmonicExpansion g p a F) :
    coeff 0 F ∈ TauCeti.thetaSections (d.n * m) d.τ 0 0 := by
  obtain ⟨f, hf, he⟩ := a.property
  choose u hu using he
  have hcoeff (i : g.Chart) {z : ℂ} (hz : z ∈ i.U) :
      coeff 0 F z = u i (z, 0) / conormal g i z ^ m := by
    rw [conormal_eq g i hz]
    exact hF.leading_coeff hp i ⟨f, hf, hu i⟩ hz
  have hd : Differentiable ℂ (coeff 0 F) := by
    intro z
    obtain ⟨i, hz⟩ := patch_cover g.S z
    have hnum := (hu i).1 (z, 0) ⟨hz, rfl⟩ |>.curry_left
    have hden := (conormal_analytic g i z hz).pow m
    exact (((hnum.div hden (pow_ne_zero _ (conormal_ne g i hz))).congr
      ((i.U.isOpen.eventually_mem hz).mono fun _ hw ↦ (hcoeff i hw).symm))).differentiableAt
  refine TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul.mpr
    ⟨hd, fun l r z ↦ ?_⟩
  obtain ⟨i, hz⟩ := patch_cover g.S z
  obtain ⟨j, hw⟩ := patch_cover g.S (d.shift (l, r) z)
  change coeff 0 F (d.shift (l, r) z) = _
  rw [Nat.cast_mul, ← factor_pow d m (l, r) z, hcoeff j hw, hcoeff i hz,
    clears_top_transition hz hw (hu i) (hu j)]
  have hj := congrArg (fun x : ℂ ↦ x ^ m) (change_jac_factor g i j (l, r) z hz hw)
  simp only [mul_pow] at hj
  field_simp [pow_ne_zero m (conormal_ne g i hz), pow_ne_zero m (conormal_ne g j hw)]
  linear_combination u i (z, 0) * hj

private theorem hol_leading_regular (f : g.S.M → ℂ)
    (u : g.Chart → Plane → ℂ) (hu : ∀ i, Clears i 0 f (u i))
    (k : ℕ) (hbelow : ∀ j < k, ∀ i z, z ∈ i.U → coeff j (jet (u i)) z = 0) :
    ∃ c : ℂ → ℂ, Differentiable ℂ c ∧ CoefficientLaw d k c ∧
      ∀ i z, z ∈ i.U → c z = coeff k (jet (u i)) z * conormal g i z ^ k := by
  have htrans (i j : g.Chart) (l : ℤ × ℤ) {z : ℂ} (hz : z ∈ i.U)
      (hw : d.shift l z ∈ j.U) :
      d.factor l z ^ k * (coeff k (jet (u j)) (d.shift l z) * conormal g j (d.shift l z) ^ k) =
        coeff k (jet (u i)) z * conormal g i z ^ k := by
    have ho : Overlap i j z (d.shift l z) := ⟨hz, hw, d.proj_shift l z⟩
    have he := evaluate_clears_transition_mul hz hw (hu i) (hu j)
    simp only [pow_zero, one_mul] at he
    have he' := evaluate_eq_iff.mp he k
    change coeff k (pull (i.transZ j) (i.transT j) (jet (u j))) z = _ at he'
    have hvan (n : ℕ) (hn : n < k) :
        coeff n (jet (u j)) =ᶠ[𝓝 (coeff 0 (i.transZ j) z)] 0 := by
      rw [ho.Z0]
      exact (j.U.isOpen.eventually_mem hw).mono fun w hw' ↦ hbelow n hn j w hw'
    rw [coeff_pull_of_vanish ho.T0.eq_of_nhds k hvan, ho.Z0, ho.T1] at he'
    have hj := congrArg (fun x : ℂ ↦ x ^ k) (change_jac_factor g i j l z hz hw)
    simp only [mul_pow] at hj
    linear_combination -coeff k (jet (u j)) (d.shift l z) * hj + conormal g i z ^ k * he'
  let i₀ : ℂ → g.Chart := fun z ↦ (patch_cover g.S z).choose
  have hi₀ (z : ℂ) : z ∈ (i₀ z).U := (patch_cover g.S z).choose_spec
  let c : ℂ → ℂ := fun z ↦ coeff k (jet (u (i₀ z))) z * conormal g (i₀ z) z ^ k
  have hc (i : g.Chart) (z : ℂ) (hz : z ∈ i.U) :
      c z = coeff k (jet (u i)) z * conormal g i z ^ k := by
    have he := htrans (i₀ z) i (0, 0) (hi₀ z) (by simpa [Data.shift] using hz)
    simpa [Data.shift, Data.factor, TauCeti.thetaFactor_def, c] using he.symm
  refine ⟨c, fun z ↦ ?_, fun l z ↦ ?_, hc⟩
  · have ha := jet_analytic ((hu (i₀ z)).1 (z, 0) ⟨hi₀ z, rfl⟩) k
    exact ((ha.mul ((conormal_analytic g (i₀ z) z (hi₀ z)).pow k)).congr
        (((i₀ z).U.isOpen.eventually_mem (hi₀ z)).mono fun w hw ↦ (hc (i₀ z) w hw).symm)).differentiableAt
  · exact htrans (i₀ z) (i₀ (d.shift l z)) l (hi₀ z) (hi₀ _)

/-- A regular germ with zero boundary value is zero. Its first possible positive transverse
coefficient would be a holomorphic section of a negative power of the normal bundle. -/
theorem regularPole_eq_zero_of_boundary (a : Am g.S 0)
    (h : ∀ (i : g.Chart) u, Numerator i a u → ∀ z ∈ i.U, u (z, 0) = 0) : a = 0 := by
  obtain ⟨f, hf, he⟩ := a.property
  choose u hu using he
  have hall (k : ℕ) : ∀ i z, z ∈ i.U → coeff k (jet (u i)) z = 0 := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro i z hz
        by_cases hk : k = 0
        · rw [hk, coeff_jet_zero]
          exact h i _ ⟨f, hf, hu i⟩ z hz
        · obtain ⟨c, hc, hdeck, heq⟩ := hol_leading_regular f u hu k ih
          have hd : normalD d.τ c = 0 := by
            funext w
            exact (normalD_eq_zero_iff d.hτ ((hc w).restrictScalars ℝ)).mpr (hc w)
          have hzero := normalD_global_zero (Nat.pos_of_ne_zero hk) (hc.restrictScalars ℝ) hdeck hd
          have hz' := heq i z hz
          rw [hzero, Pi.zero_apply, eq_comm, mul_eq_zero] at hz'
          exact hz'.resolve_right (pow_ne_zero _ (conormal_ne g i hz))
  apply eq_zero_of_all_numerator_coeff a
  intro i v hv k z hz
  exact (jet_congr (numerator_unique hv ⟨f, hf, hu i⟩ hz) k).trans (hall k i z hz)

end EllipticNeighborhoods
