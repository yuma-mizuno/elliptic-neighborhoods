module

public import FormalNeighborhoods.DegreeNine.Cusp.Wall.Induction

/-!
# From ramified wall coefficients to Fourier coefficients

Untwisting a reduced wall component adds the prescribed phase and converts
its ramified cusp series to a width-one Laurent expansion. The lower order
and the first seven coefficients can then be read in the original coordinate.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (rationalLaurent rationalLaurent_coeff laurentQExpansion_eq_cusp_germ)

open Function Filter UpperHalfPlane TauCeti.UpperHalfPlane
open scoped Manifold Topology

/-- A width-one Fourier coefficient of the untwist equals the ramified wall coefficient at the
index shifted by the translation phase. -/
theorem fourier_coeff_eq_wall_series {W m L : ℕ} (hm : 2 ≤ m)
    (hW : 0 < W) (hWL : W = 18*m*(m-1)*L) (k : Fin m)
    (hol : MDiff (untwist k)) (per : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1)
    (h : RationalCusp (fun q ↦ g (Periodic.invQParam W q) m k)) (n : ℤ) :
    (fourier k).coeff n = (h.series.coeff ((W : ℤ)*n-(cuspPhaseShift m k.val L : ℤ)) : ℂ) := by
  let F : ℍ → ℂ := fun τ ↦ g τ m k
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hL : 0 < L := by
    by_contra! h
    have hL0 : L = 0 := by omega
    rw [hL0,mul_zero] at hWL
    exact hW.ne' hWL
  have hEq : (fun q ↦ g (Periodic.invQParam W q) m k) =ᶠ[𝓝[≠] (0 : ℂ)]
      UpperHalfPlane.cuspFunction (W : ℝ) F := by
    filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
    have hq₁ : ‖q‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hq.1
    rw [cuspFunction_punctured_disc hW' hq.2 hq₁]
  let hG := h.congr hEq
  have hM : MeromorphicAt (UpperHalfPlane.cuspFunction (W : ℝ) F) 0 := hG.1
  have hP := (laurentQExpansion_eq_cusp_germ hW' hM).trans (hG.series_spec hM)
  rw [← h.series_congr hG hEq] at hP
  rw [cuspWidth_cast hm hWL] at hM
  have hP' : laurentQExpansion (cuspWidth m L) F = rationalLaurent h.series := by
    conv_lhs => rw [← cuspWidth_cast hm hWL]
    exact hP
  obtain ⟨hRoot, hR⟩ := untwist_root_cusp_of_wall_laurent hm k hL h.series hM hP'
  rw [← cuspWidth_cast hm hWL] at hRoot hR
  let D : ℕ+ := ⟨W,hW⟩
  obtain ⟨_, hExpand⟩ := untwist_expansion_root_cusp k hol per D hRoot
  have hCoeff := congrArg (fun P : LaurentSeries ℂ ↦ P.coeff ((W : ℤ)*n)) (hExpand.symm.trans hR)
  change (LaurentSeries.expand ℂ D (fourier k)).coeff ((D : ℕ)*n) = _ at hCoeff
  rw [LaurentSeries.coeff_expand_mul,rationalLaurent_coeff,HahnSeries.coeff_single_mul,one_mul] at hCoeff
  exact hCoeff

/-- A verified lower bound and a nonzero leading term identify the order used
in the coefficient test. -/
theorem coefficients_of_order_bound {m : ℕ} (k : Fin m) (r : ℚ) (c : Fin 7 → ℚ) (j : ℤ)
    (hPhase : phase m k.val + (j : ℚ) = r) (hc : c 0 ≠ 0)
    (hZero : ∀ i < j, (fourier k).coeff i = 0)
    (hCoeff : ∀ i : Fin 7, (fourier k).coeff (j+i.val) = (c i : ℂ)) :
    (fourier k).order = j ∧ phase m k.val + ((fourier k).order : ℚ) = r ∧
      ∀ i : Fin 7, (fourier k).coeff (j + (i.val : ℤ)) = (c i : ℂ) := by
  have hLead : (fourier k).coeff j ≠ 0 := by
    have h := hCoeff 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h
    rw [h]
    exact_mod_cast hc
  have hOrd : (fourier k).order = j := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hLead) (le_of_not_gt fun h ↦ ?_)
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero hLead))
      (hZero _ h)
  exact ⟨hOrd, by rw [hOrd]; exact hPhase, hCoeff⟩

/-- The first seven Fourier coefficients and the leading exponent follow from the corresponding
ramified wall coefficients and their lower order. -/
theorem coefficients_of_wall_series {W m L : ℕ} (hm : 2 ≤ m)
    (hW : 0 < W) (hWL : W = 18*m*(m-1)*L) (k : Fin m)
    (hol : MDiff (untwist k)) (per : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1)
    (h : RationalCusp (fun q ↦ g (Periodic.invQParam W q) m k))
    (j : ℤ) (r : ℚ) (c : Fin 7 → ℚ)
    (hPhase : phase m k.val + (j : ℚ) = r) (hc : c 0 ≠ 0)
    (hZero : ∀ i < (W : ℤ)*j-(cuspPhaseShift m k.val L : ℤ), h.series.coeff i = 0)
    (hCoeff : ∀ i : Fin 7,
      h.series.coeff ((W : ℤ)*(j+i.val)-(cuspPhaseShift m k.val L : ℤ)) = c i) :
    (fourier k).order = j ∧ phase m k.val + ((fourier k).order : ℚ) = r ∧
      ∀ i : Fin 7, (fourier k).coeff (j + (i.val : ℤ)) = (c i : ℂ) := by
  apply coefficients_of_order_bound k r c j hPhase hc
  · intro i hi
    have hw : (0 : ℤ) < W := by exact_mod_cast hW
    have hi' := sub_lt_sub_right (mul_lt_mul_of_pos_left hi hw) (cuspPhaseShift m k.val L : ℤ)
    rw [fourier_coeff_eq_wall_series hm hW hWL k hol per h i, hZero _ hi',Rat.cast_zero]
  · intro i
    rw [fourier_coeff_eq_wall_series hm hW hWL k hol per h _, hCoeff i]

end DegreeNine
