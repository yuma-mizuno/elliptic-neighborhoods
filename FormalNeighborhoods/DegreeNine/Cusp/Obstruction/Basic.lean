module

public import FormalNeighborhoods.DegreeNine.Cusp.Coordinates
public import FormalNeighborhoods.DegreeNine.Holomorphic.Basic
public import FormalNeighborhoods.DegreeNine.Fourier.Expansion
public import FormalNeighborhoods.ModularForms.CuspGerm

/-!
# The normalized obstruction system at the cusp

Selected theta brackets give a square system for the next wall row. After
dividing each row by its leading Gaussian and scalar, rational Laurent
inversion yields the cusp expansion of the normalized rows and their untwists.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function Filter UpperHalfPlane TauCeti.UpperHalfPlane
open scoped Topology Matrix

/-- The height-one theta section in the selected bracket for row `p`. -/
def cuspRowFirstSection {τ : ℂ} (hτ : 0 < τ.im) {m : ℕ} (p : Fin (9*m)) : Sections τ 1 :=
  sigma (data τ hτ) 1 (residueIndexOf (9*1) (cuspRowFirstMode m p.val))

/-- The complementary height-`m-1` theta section in the selected bracket for row `p`. -/
def cuspRowSecondSection {τ : ℂ} (hτ : 0 < τ.im) {m : ℕ} [NeZero (9*(m-1))]
    (p : Fin (9*m)) : Sections τ (m-1) :=
  sigma (data τ hτ) (m-1) (residueIndexOf (9*(m-1)) ((p.val : ℤ)-cuspRowFirstMode m p.val))

/-- The lifting obstruction divided by the nonzero leading scale of the selected bracket row,
with the sign of the normalized linear system. -/
def normalizedCuspObstruction {m : ℕ} (τ : ℂ) (w : Walls) (p : Fin (9*m)) (U V : Series) : ℂ :=
    -obstruction τ (below w m) 1 m U V / cuspRowScale τ m p.val

/-- A liftable normalized wall sequence satisfies the cusp matrix equation with this scaled
obstruction as right-hand side. -/
theorem cusp_obstruction_system {τ : ℂ} (hτ : 0 < τ.im) {w : Walls}
    (hw : Solves τ hτ w) {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) {L : ℕ} (hL : 0 < L)
    {U V : Fin (9*m) → Series}
    (hU : ∀ p, IsPolarRepresentative τ (below w m) 1 (cuspRowFirstSection hτ p) (U p))
    (hV : ∀ p, IsPolarRepresentative τ (below w m) (m-1) (cuspRowSecondSection hτ p) (V p)) :
    cuspMatrix L (Periodic.qParam (cuspWidth m L) τ) *ᵥ w m =
      fun p ↦ normalizedCuspObstruction τ w p (U p) (V p) := by
  funext p
  obtain ⟨_, _, B, hB, hEq⟩ := hw.2 m hm 1 (m-1) (by decide) (by omega) (by omega)
    (cuspRowFirstSection hτ p) (cuspRowSecondSection hτ p)
  have hVal := hEq (U p) (V p) (hU p) (hV p)
  rw [value_apply_fourier, hB] at hVal
  change ∑ j : Fin (9*m), cuspMatrix L (Periodic.qParam (cuspWidth m L) τ) p j * w m j = _
  simp_rw [cuspMatrix_eq_bracket_coordinate hτ hm p _ hL]
  unfold normalizedCuspObstruction
  rw [← hVal, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold cuspRowFirstSection cuspRowSecondSection
  ring

theorem cuspWidth_pos {m : ℕ} (hm : 2 ≤ m) {L : ℕ} (hL : 0 < L) : 0 < cuspWidth m L := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold cuspWidth
  apply mul_pos _ (by positivity)
  exact mul_pos (by positivity) (by linarith)

theorem cuspFunction_punctured_disc {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z ≠ 0) (hZ : ‖z‖ < 1) (f : ℍ → ℂ) :
    UpperHalfPlane.cuspFunction h f z =
      f ⟨Periodic.invQParam h z, Periodic.im_invQParam_pos_of_norm_lt_one hh hZ hz⟩ := by
  rw [UpperHalfPlane.cuspFunction, Periodic.cuspFunction_eq_of_ne_zero _ _ hz, comp_apply,
    UpperHalfPlane.ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hh hZ hz)]

/-- The selected obstruction rows determine the rational Laurent expansions
of the full-index walls whenever their right-hand side has that expansion. -/
theorem wall_laurent_of_cuspObstruction {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) {L : ℕ} (hL : 0 < L)
    (hw : ∀ τ : ℍ, Solves (τ : ℂ) τ.2 (walls τ))
    (U V : ℍ → Fin (9*m) → Series)
    (hU : ∀ (τ : ℍ) p, IsPolarRepresentative (τ : ℂ) (below (walls τ) m) 1 (cuspRowFirstSection τ.2 p) (U τ p))
    (hV : ∀ (τ : ℍ) p, IsPolarRepresentative (τ : ℂ) (below (walls τ) m) (m-1) (cuspRowSecondSection τ.2 p) (V τ p))
    (R : Fin (9*m) → LaurentSeries ℚ)
    (hR : ∀ p, MeromorphicAt (UpperHalfPlane.cuspFunction (cuspWidth m L)
      (fun τ : ℍ ↦ normalizedCuspObstruction τ (walls τ) p (U τ p) (V τ p))) 0)
    (hRat : ∀ p, laurentQExpansion (cuspWidth m L)
      (fun τ : ℍ ↦ normalizedCuspObstruction τ (walls τ) p (U τ p) (V τ p)) = rationalLaurent (R p)) :
    ∀ p, MeromorphicAt (UpperHalfPlane.cuspFunction (cuspWidth m L) (fun τ : ℍ ↦ walls τ m p)) 0 ∧
      laurentQExpansion (cuspWidth m L) (fun τ : ℍ ↦ walls τ m p) =
        rationalLaurent (((cuspMatrixLaurent L)⁻¹ *ᵥ R) p) := by
  let W := cuspWidth m L
  let r (z : ℂ) (p : Fin (9*m)) := UpperHalfPlane.cuspFunction W
    (fun τ : ℍ ↦ normalizedCuspObstruction τ (walls τ) p (U τ p) (V τ p)) z
  have hW : 0 < W := cuspWidth_pos hm hL
  have hEq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), cuspMatrix L z *ᵥ
      (fun p ↦ UpperHalfPlane.cuspFunction W (fun τ : ℍ ↦ walls τ m p) z) = r z := by
    have hNear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 1 := Metric.ball_mem_nhds _ zero_lt_one
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 :=
      (hNear.filter_mono nhdsWithin_le_nhds).mono
        (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hz0
    simp only [r, cuspFunction_punctured_disc hW hz0 hz]
    let τ : ℍ := ⟨Periodic.invQParam W z, Periodic.im_invQParam_pos_of_norm_lt_one hW hz hz0⟩
    have ht := cusp_obstruction_system τ.2 (hw τ) hm hL (hU τ) (hV τ)
    rw [show Periodic.qParam (cuspWidth m L) (τ : ℂ) = z from Periodic.qParam_right_inv hW.ne' hz0] at ht
    exact ht
  have hD : (cuspMatrix (m := m) L 0).det ≠ 0 := by
    rw [cuspMatrix_zero hm hL, Matrix.det_one]
    exact one_ne_zero
  exact rational_laurent_cusp_solution hW (fun p j ↦ (cuspMatrix_analyticAt hm hL p j).1) hD hR hEq
    (cuspMatrixLaurent L) R (cuspMatrixLaurent_det_ne_zero hm L) (cuspMatrix_laurentSeries hm hL)
    (fun p ↦ (laurentQExpansion_eq_cusp_germ hW (hR p)).symm.trans (hRat p))

/-- Integer shift which removes the reduced phase at the chosen width. -/
def cuspPhaseShift (m k L : ℕ) : ℕ := 9*(m-1)*L*k*(m-k)

private theorem cuspPhaseShift_qParam {m : ℕ} (hm : 2 ≤ m) (k : Fin m) {L : ℕ} (hL : 0 < L)
    (τ : ℂ) : Periodic.qParam 1 (-(phase m k.val : ℂ)*τ) =
      Periodic.qParam (cuspWidth m L) τ ^ cuspPhaseShift m k.val L := by
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_natCast_mul]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm₁ : 1 ≤ m := by omega
  have hb : ((m : ℂ)-1) ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub hm₁]
    exact_mod_cast (by omega : m-1 ≠ 0)
  unfold phase cuspWidth cuspPhaseShift
  push_cast [Nat.cast_sub hm₁, Nat.cast_sub k.isLt.le]
  field_simp
  ring

/-- Multiplying the reduced row by the inverse phase shifts its ramified Laurent series by a
monomial. -/
theorem untwist_root_cusp_of_wall_laurent {m : ℕ} (hm : 2 ≤ m) (k : Fin m)
    {L : ℕ} (hL : 0 < L) (P : LaurentSeries ℚ)
    (hw : MeromorphicAt (UpperHalfPlane.cuspFunction (cuspWidth m L) (fun τ : ℍ ↦ g τ m k)) 0)
    (hP : laurentQExpansion (cuspWidth m L) (fun τ : ℍ ↦ g τ m k) = rationalLaurent P) :
    MeromorphicAt (UpperHalfPlane.cuspFunction (cuspWidth m L) (untwist k)) 0 ∧
      laurentQExpansion (cuspWidth m L) (untwist k) =
        rationalLaurent (HahnSeries.single (cuspPhaseShift m k.val L : ℤ) 1 * P) := by
  let W := cuspWidth m L
  let n := cuspPhaseShift m k.val L
  let G := UpperHalfPlane.cuspFunction W (fun τ : ℍ ↦ g τ m k)
  have hW := cuspWidth_pos hm hL
  have hNear : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball 0 1 := Metric.ball_mem_nhds _ zero_lt_one
  have hBall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < 1 :=
    (hNear.filter_mono nhdsWithin_le_nhds).mono
      (fun z hz ↦ by rwa [Metric.mem_ball, dist_zero_right] at hz)
  have hEq : UpperHalfPlane.cuspFunction W (untwist k) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z ↦ z^n) * G := by
    filter_upwards [hBall, self_mem_nhdsWithin] with z hz hz0
    have hz' : z ≠ 0 := hz0
    change 0 < W at hW
    simp only [G, Pi.mul_apply, cuspFunction_punctured_disc hW hz' hz, untwist]
    rw [cuspPhaseShift_qParam hm k hL,
      show Periodic.qParam (cuspWidth m L) (Periodic.invQParam W z) = z from
        Periodic.qParam_right_inv hW.ne' hz']
  have hzn : AnalyticAt ℂ (fun z : ℂ ↦ z^n) 0 := analyticAt_id.pow _
  have hMul := hzn.meromorphicAt.mul hw
  have hf := hMul.congr hEq.symm
  refine ⟨hf, ?_⟩
  have hg := (laurentQExpansion_eq_cusp_germ hW hw).symm.trans hP
  rw [laurentQExpansion_eq_cusp_germ hW hf,
    (TauCeti.meromorphicGerms.mk_eq_mk_iff (hf := hf) (hg := hMul)).mpr hEq,
    TauCeti.meromorphicGerms.mk_mul hzn.meromorphicAt hw, map_mul, hg, map_mul,
    TauCeti.meromorphicGerms.laurentSeries_mk_of_analyticAt hzn, TauCeti.taylorSeries_pow_id,
    HahnSeries.ofPowerSeries_X_pow]
  congr 1
  apply HahnSeries.ext
  funext j
  rw [rationalLaurent_coeff]
  simp only [n, HahnSeries.coeff_single]
  split_ifs <;> norm_num

/-- Once the selected obstruction right-hand side has a rational Laurent
expansion, this identifies both the global convergent Fourier expansion and
its coefficients with the formal normalized system. -/
theorem fourier_and_coeff_of_cuspObstruction {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) (k : Fin m) {L : ℕ} (hL : 0 < L)
    (hol : AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet)
    (per : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1)
    (hw : ∀ τ : ℍ, Solves (τ : ℂ) τ.2 (walls τ))
    (U V : ℍ → Fin (9*m) → Series)
    (hU : ∀ (τ : ℍ) p, IsPolarRepresentative (τ : ℂ) (below (walls τ) m) 1 (cuspRowFirstSection τ.2 p) (U τ p))
    (hV : ∀ (τ : ℍ) p, IsPolarRepresentative (τ : ℂ) (below (walls τ) m) (m-1) (cuspRowSecondSection τ.2 p) (V τ p))
    (R : Fin (9*m) → LaurentSeries ℚ)
    (hR : ∀ p, MeromorphicAt (UpperHalfPlane.cuspFunction (cuspWidth m L)
      (fun τ : ℍ ↦ normalizedCuspObstruction τ (walls τ) p (U τ p) (V τ p))) 0)
    (hRat : ∀ p, laurentQExpansion (cuspWidth m L)
      (fun τ : ℍ ↦ normalizedCuspObstruction τ (walls τ) p (U τ p) (V τ p)) = rationalLaurent (R p)) :
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (untwist k)) 0 ∧
      (∀ τ : ℍ, HasSum (fun n : ℤ ↦ (fourier k).coeff n * Periodic.qParam 1 (τ : ℂ)^n) (untwist k τ)) ∧
      ∀ n : ℤ, (fourier k).coeff n =
        ((((cuspMatrixLaurent L)⁻¹ *ᵥ R) ⟨3*k.val, by have := k.isLt; omega⟩).coeff
          ((18*(m : ℤ)*((m : ℤ)-1)*L)*n-(cuspPhaseShift m k.val L : ℤ)) : ℂ) := by
  let p : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩
  have hg : (fun τ : ℍ ↦ g τ m k) = fun τ : ℍ ↦ walls τ m p := by
    funext τ
    unfold g
    rw [show (3 : ℤ) * (k.val : ℤ) = ((3*k.val : ℕ) : ℤ) by push_cast; rfl]
    exact atIndex_nat_lt (walls τ m) p.isLt
  obtain ⟨hmW, hLaur⟩ := wall_laurent_of_cuspObstruction hm hL hw U V hU hV R hR hRat p
  rw [← hg] at hmW hLaur
  obtain ⟨hM, hRat'⟩ := untwist_root_cusp_of_wall_laurent hm k hL _ hmW hLaur
  have hb : 0 < m-1 := by omega
  let D : ℕ+ := ⟨18*m*(m-1)*L, by positivity⟩
  have hD : ((D : ℕ) : ℝ) = cuspWidth m L := by
    change ((18*m*(m-1)*L : ℕ) : ℝ) = cuspWidth m L
    simp only [cuspWidth, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [← hD] at hM hRat'
  obtain ⟨_, hMer, _, hCon⟩ := fourier_expansion_of_root_cusp k hol per D hM (fun j ↦ by
    rw [hRat', rationalLaurent_coeff]
    exact ⟨_, rfl⟩)
  refine ⟨hMer, hCon, fun n ↦ ?_⟩
  have hExpand := laurentQExpansion_pnat_mul per hMer D
  simp only [mul_one] at hExpand
  have hC := congrArg (fun P : LaurentSeries ℂ ↦ P.coeff ((D : ℕ)*n)) (hExpand.symm.trans hRat')
  rw [LaurentSeries.coeff_expand_mul, rationalLaurent_coeff, HahnSeries.coeff_single_mul, one_mul] at hC
  have hDInt : ((D : ℕ) : ℤ) = 18*(m : ℤ)*((m : ℤ)-1)*L := by
    change ((18*m*(m-1)*L : ℕ) : ℤ) = _
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hDInt] at hC
  exact hC

end DegreeNine
