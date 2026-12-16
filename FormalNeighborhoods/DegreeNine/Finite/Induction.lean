module

public import FormalNeighborhoods.DegreeNine.Finite.Matrix.Basic
public import FormalNeighborhoods.DegreeNine.Cusp.ReducedResidual
public import FormalNeighborhoods.DegreeNine.Cusp.TestBounds

/-!
# Certification of a finite wall table by residuals

Agreement of the seed, lower-row lifting obstructions, and independent
matrix residuals determines the true Laurent wall rows through height five.
Nonnegative lower orders keep the required coefficient windows finite.
-/

@[expose] public section
noncomputable section
namespace DegreeNine.Finite

open Function Filter UpperHalfPlane
open scoped Topology Matrix

/-- A rational Laurent germ of a wall coordinate in cusp width 1080. -/
abbrev WallCusp (m : ℕ) (p : Fin (9*m)) :=
  RationalCusp (fun q ↦ walls (Periodic.invQParam 1080 q) m p)

/-- The height-one wall row, equal to one on multiples of three and zero elsewhere. -/
def seedPoly (p : Fin (9*1)) : Poly := if 3 ∣ p.val then Poly.single 0 1 else Poly.zero

private theorem seed_cusp (p : Fin (9*1)) :
    ∃ H : WallCusp 1 p, H.series = (seedPoly p).series := by
  by_cases hp : 3 ∣ p.val
  · have hh : (fun _ : ℂ ↦ ((1 : ℚ) : ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun q ↦ walls (Periodic.invQParam 1080 q) 1 p := by
      filter_upwards [eventually_invQParam_positive (show 0 < (1080 : ℕ) by decide)] with q ht
      have ht' : 0 < (Periodic.invQParam (1080 : ℝ) q).im := ht
      rw [walls, dite_eq_left ht', build, seed, ite_eq_left hp, Rat.cast_one]
    let H := (RationalCusp.const 1).congr hh
    refine ⟨H,?_⟩
    rw [← (RationalCusp.const 1).series_congr H hh,RationalCusp.series_const,seedPoly,ite_eq_left hp]
    simp [Poly.single,Poly.series,Poly.eval,Poly.den]
  · have hh : (fun _ : ℂ ↦ ((0 : ℚ) : ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun q ↦ walls (Periodic.invQParam 1080 q) 1 p := by
      filter_upwards [eventually_invQParam_positive (show 0 < (1080 : ℕ) by decide)] with q ht
      have ht' : 0 < (Periodic.invQParam (1080 : ℝ) q).im := ht
      rw [walls, dite_eq_left ht', build, seed, ite_eq_right hp, Rat.cast_zero]
    let H := (RationalCusp.const 0).congr hh
    refine ⟨H,?_⟩
    rw [← (RationalCusp.const 0).series_congr H hh,RationalCusp.series_const,seedPoly,ite_eq_right hp,
      Poly.series_zero]
    simp

private theorem cutoff_nonneg {m : ℕ} (hm : m ≤ 5) : 0 ≤ cutoff m := by
  unfold cutoff
  omega

private theorem orderTop_nonneg_of_agree {B : ℤ} {U V : CuspSeries} (hB : 0 ≤ B)
    (hV : (0 : WithTop ℤ) ≤ V.orderTop) (h : CuspAgree B U V) : (0 : WithTop ℤ) ≤ U.orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro n hn
  have hn' : n < 0 := by exact_mod_cast hn
  rw [h n (by omega)]
  exact HahnSeries.le_orderTop_iff_forall.mp hV n hn

/-- Data describing the actual normalized obstruction from the lower-height walls. -/
structure RowData (m : ℕ) [NeZero (9*(m-1))]
    (lower : ∀ j < m, ∀ p : Fin (9*j), WallCusp j p)
    (R : Fin (9*m) → CuspSeries) (wQ : ℕ → ℤ → CuspSeries) : Prop where
  lowerFin : ∀ j (hj : j < m) (i : Fin (9*j)), wQ j i.val = (lower j hj i).series
  lowerInt : ∀ j (hj : j < m) (hn : 9*j ≠ 0) (p : ℤ),
    let _ : NeZero (9*j) := ⟨hn⟩
    wQ j p = (lower j hj ((ZMod.finEquiv (9*j)).symm p)).series
  upperZero : ∀ j ≥ m, ∀ p : ℤ, wQ j p = 0
  gaussian : ∀ a ≤ m, ∀ i : Fin (9*a), ∀ n ≤ a,
    let U := cuspPolarSeries 1080 wQ a i n
    let V := cuspPolarDeck 1080 wQ a i n
    cuspDeckSeries 1080 a U = V ∧ GaussianCuspBound 1080 0 a m U ∧ GaussianCuspBound 1080 0 a m V ∧
      ∀ N, GaussianCuspBound 1080 0 a m (cuspWallProduct 1080 wQ a N V)
  row : ∀ (p : Fin (9*m)) (n : ℤ) (s : Finset ℤ),
      (∀ j : ℕ × ℕ, j ∈ Finset.HasAntidiagonal.antidiagonal m → ∀ l : ℤ,
        cuspModeOrder 1080 0 1 j.1 l + cuspModeOrder 1080 0 (m-1) j.2 (-l) ≤
          n+cuspRowScaleExponent (matrixRamification m) m p.val → l ∈ s) →
      (R p).coeff n = -((cuspRowDifference m p.val : ℚ)⁻¹) *
        ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ l ∈ s,
          (cuspObstructionTerm 1080 wQ p j l).coeff (n+cuspRowScaleExponent (matrixRamification m) m p.val)

theorem RowData.row_finite {m : ℕ} [NeZero (9*(m-1))] (hm : 2 ≤ m) (hM : m ≤ 5)
    {lower : ∀ j < m, ∀ p : Fin (9*j), WallCusp j p}
    {R : Fin (9*m) → CuspSeries} {wQ : ℕ → ℤ → CuspSeries}
    (h : RowData m lower R wQ) (p : Fin (9*m)) (n : ℤ) (hn : n ≤ cutoff m) :
    (R p).coeff n = -((cuspRowDifference m p.val : ℚ)⁻¹) *
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal m, ∑ l ∈ Finset.Icc (-100 : ℤ) 100,
        (cuspObstructionTerm 1080 wQ p j l).coeff (n+cuspRowScaleExponent (matrixRamification m) m p.val) := by
  apply h.row
  intro j hj l hl
  have hScale := cuspRowScaleExponent_test_le hm (matrixRamification_width hm hM) p.val
  have hCut : (cutoff m : ℚ) = 1080*testCutoff m := by
    unfold cutoff testCutoff
    push_cast
    ring
  have hN : ((n+cuspRowScaleExponent (matrixRamification m) m p.val : ℤ) : ℚ) ≤
      1080*(testCutoff m+1/9) := by
    have h₁ : (n : ℚ) ≤ cutoff m := by exact_mod_cast hn
    have h₂ : (cuspRowScaleExponent (matrixRamification m) m p.val : ℚ) ≤ 120 := by exact_mod_cast hScale
    push_cast
    linarith
  exact cuspObstruction_test_support hm hM (by decide : 0 < 1) (by omega : 1 < m)
    (Finset.HasAntidiagonal.mem_antidiagonal.mp hj) hN hl

/-- The finite obstruction evaluator is needed only on the independent rows.
Its analytic input consists of the already verified lower-height coefficients. -/
def CorrectRHS (W : ℕ → ℤ → Poly) (RHS : (m : ℕ) → Fin (9*m) → Poly) : Prop :=
  ∀ m (hm : 2 ≤ m) (hM : m ≤ 5),
    letI : NeZero (9*(m-1)) := ⟨by omega⟩
    ∀ (lower : ∀ j < m, ∀ p : Fin (9*j), WallCusp j p),
      (∀ j (hj : j < m) (p : Fin (9*j)), CuspAgree (cutoff j) (lower j hj p).series (W j p.val).series) →
      (∀ j (hj : j < m) (p : Fin (9*j)), (0 : WithTop ℤ) ≤ (lower j hj p).series.orderTop) →
      ∀ (R : Fin (9*m) → CuspSeries) (wQ : ℕ → ℤ → CuspSeries), RowData m lower R wQ →
      ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
        CuspAgree (cutoff m) (RHS m p).series (R p)

/-- Finite residual identities in the independent rows certify the complete
candidate wall table through height five. -/
theorem table_agrees_of_residuals (W : ℕ → ℤ → Poly) (RHS : (m : ℕ) → Fin (9*m) → Poly)
    (hSeed : ∀ p : Fin (9*1), CuspAgree (cutoff 1) (seedPoly p).series (W 1 p.val).series)
    (hNonneg : ∀ m ≤ 5, ∀ p : Fin (9*m), (0 : WithTop ℤ) ≤ (W m p.val).series.orderTop)
    (hReduced : ∀ m ≤ 5, CuspReduced (fun p : Fin (9*m) ↦ (W m p.val).series))
    (hRhs : CorrectRHS W RHS)
    (hResidual : ∀ m, 2 ≤ m → m ≤ 5 → ∀ p : Fin (9*m), (∃ k ≤ m/2, p.val = 3*k) →
      CuspAgree (cutoff m) (matrixRow (fun j ↦ W m j) m p.val).series (RHS m p).series) :
    ∀ m ≤ 5, ∀ p : Fin (9*m), ∃ H : WallCusp m p, CuspAgree (cutoff m) H.series (W m p.val).series := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hM p
    by_cases hm : 2 ≤ m
    · have : NeZero (9*m) := ⟨by omega⟩
      have : NeZero (9*(m-1)) := ⟨by omega⟩
      choose lower hLower using fun j (hj : j < m) (q : Fin (9*j)) ↦ ih j hj (by omega) q
      have hN j (hj : j < m) (q : Fin (9*j)) : (0 : WithTop ℤ) ≤ (lower j hj q).series.orderTop :=
        orderTop_nonneg_of_agree (cutoff_nonneg (by omega)) (hNonneg j (by omega) q) (hLower j hj q)
      obtain ⟨K,R,X,hK,hX,hWall,wQ,hQ₁,hQ₂,hQ₃,hGauss,hQ₄⟩ :=
        rationalCusp_walls_succ_spec (W := 1080) (L := matrixRamification m) (by decide) (by decide) hm
          (matrixRamification_width hm hM) (fun j hj hj₀ ↦ testWidth_dvd hj₀ (hj.trans hM))
          (fun τ ↦ (reconstruction τ τ.2).1) lower
      have hK0 := hK hN
      subst K
      have hData : RowData m lower R wQ := ⟨hQ₁,hQ₂,hQ₃,hGauss,hQ₄⟩
      let Y (q : Fin (9*m)) := (W m q.val).series
      have hProof : ∀ q, CuspAgree (cutoff m) (((cuspMatrixLaurent (matrixRamification m))⁻¹ *ᵥ R) q) (Y q) := by
        apply cuspMatrixLaurent_wall_residual_agree hm (by decide : 0 < 1080) (matrixRamification m)
          (hX ▸ hWall) (hReduced m hM)
        intro q hq n hn
        have hMat := matrixRow_agrees hm hM (fun j ↦ W m j) (hNonneg m hM) q
        exact (hMat n hn).symm.trans ((hResidual m hm hM q hq n hn).trans
          (hRhs m hm hM lower hLower hN R wQ hData q hq n hn))
      obtain ⟨H,hH⟩ := hWall p
      exact ⟨H, by rw [hH,hX]; exact hProof p⟩
    · have he : m = 1 := by have := p.isLt; omega
      subst m
      obtain ⟨H,hH⟩ := seed_cusp p
      exact ⟨H,hH.symm ▸ hSeed p⟩

end DegreeNine.Finite
