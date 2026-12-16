module

public import FormalNeighborhoods.DegreeNine.Cusp.Wall.Induction
public import FormalNeighborhoods.DegreeNine.Wall.ModularTranslation
import FormalNeighborhoods.Analysis.QParam
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# Fourier expansions of the reduced wall components

Removing the modular translation phase gives width-one periodic functions.
Their cusp meromorphy supplies a Laurent expansion with a finite lower
bound and convergence throughout the upper half-plane.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods Function Filter UpperHalfPlane TauCeti.meromorphicGerms
open scoped Topology

/-- Every reduced wall component has a rational Laurent germ in the common cusp parameter. -/
theorem rationalCusp_g_common (m : ℕ) (k : Fin m) :
    RationalCusp (UpperHalfPlane.cuspFunction (commonCuspWidth m) (fun τ : ℍ ↦ g τ m k)) := by
  let W := commonCuspWidth m
  have hW : 0 < W := commonCuspWidth_pos m
  let p : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩
  have hR := rationalCusp_walls_common m (fun τ ↦ (reconstruction τ τ.2).1) m le_rfl p
  apply hR.congr
  filter_upwards [eventually_cuspDisk (zero_lt_one : (0 : ℝ) < 1)] with q hq
  have hq₁ : ‖q‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hq.1
  rw [cuspFunction_punctured_disc (by exact_mod_cast hW) hq.2 hq₁]
  change walls (Periodic.invQParam W q) m p = g (Periodic.invQParam W q) m k
  unfold g
  rw [show (3 : ℤ) * (k.val : ℤ) = ((3*k.val : ℕ) : ℤ) by push_cast; rfl, atIndex_nat_lt _ p.isLt]

/-- Removing the translation phase leaves a meromorphic cusp germ with rational Laurent
coefficients for `m ≥ 2`. -/
theorem cusp_rational_untwist {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    ∃ P : LaurentSeries ℚ,
      MeromorphicAt (UpperHalfPlane.cuspFunction (commonCuspWidth m) (untwist k)) 0 ∧
      TauCeti.UpperHalfPlane.laurentQExpansion (commonCuspWidth m) (untwist k) = rationalLaurent P := by
  obtain ⟨L,hWL⟩ := commonCuspWidth_pair_dvd hm (le_rfl : m ≤ m)
  have hW := commonCuspWidth_pos m
  have hL : 0 < L := by
    by_contra! h
    have hz : L = 0 := by omega
    rw [hz,mul_zero] at hWL
    exact hW.ne' hWL
  obtain ⟨hM,P,hP⟩ := rationalCusp_g_common m k
  have hE := (laurentQExpansion_eq_cusp_germ (by exact_mod_cast hW) hM).trans hP
  rw [cuspWidth_cast hm hWL] at hE hM ⊢
  exact ⟨_,untwist_root_cusp_of_wall_laurent hm k hL P hM hE⟩

theorem fourier_expansion_of_periodic (m : ℕ) (k : Fin m)
    (hPer : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1) :
    Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 ∧
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (untwist k)) 0 ∧
    (∀ n : ℤ, ∃ c : ℚ, (fourier k).coeff n = (c : ℂ)) ∧
    ∀ τ : ℍ, HasSum (fun n : ℤ ↦ (fourier k).coeff n * Periodic.qParam 1 (τ : ℂ)^n) (untwist k τ) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨P,hP,hE⟩ := cusp_rational_untwist hm k
    let W : ℕ+ := ⟨commonCuspWidth m,commonCuspWidth_pos m⟩
    exact fourier_expansion_of_root_cusp k (holomorphic m k) hPer W hP
      (fun n ↦ ⟨P.coeff n, by
        change (TauCeti.UpperHalfPlane.laurentQExpansion (commonCuspWidth m) (untwist k)).coeff n = _
        rw [hE,rationalLaurent_coeff]⟩)
  · have hm₁ : m = 1 := by have := k.isLt; omega
    subst m
    exact fourier_expansion_one k

/-- The untwisted holomorphic components are periodic and meromorphic at the cusp.
Their rational Fourier series converge at every point of the upper half plane. -/
theorem fourier_expansion (m : ℕ) (k : Fin m) :
    Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 ∧
    MeromorphicAt (UpperHalfPlane.cuspFunction 1 (untwist k)) 0 ∧
    (∀ n : ℤ, ∃ c : ℚ, (fourier k).coeff n = (c : ℂ)) ∧
    ∀ τ : ℍ, HasSum (fun n : ℤ ↦ (fourier k).coeff n * Periodic.qParam 1 (τ : ℂ)^n) (untwist k τ) :=
  fourier_expansion_of_periodic m k (periodic_untwist m k)

/-- Reduction reads the entry indexed by 3k in the full row. This form
uses the actual finite index, avoiding reduction modulo 9m. -/
theorem g_eq_wall (τ : ℂ) {m : ℕ} (k : Fin m) :
    g τ m k = walls τ m ⟨3*k.val, by have := k.isLt; omega⟩ := by
  change atIndex (walls τ m) (3 * (k.val : ℤ)) = _
  rw [show (3 : ℤ) * k.val = ((3*k.val : ℕ) : ℤ) by simp]
  exact atIndex_nat_lt _ (by have := k.isLt; omega)

/-- In residue zero the translation multiplier is one. -/
theorem untwist_zero {m : ℕ} [NeZero m] :
    untwist (0 : Fin m) = fun τ : ℍ ↦ g τ m 0 := by
  funext τ
  simp [untwist, phase, Function.Periodic.qParam]

/-- Express the width-one function with the specified correction exponent. -/
theorem untwist_eq_exp_mul {m : ℕ} (k : Fin m) (r : ℂ) (hr : -(phase m k.val : ℂ) = r) :
    untwist k = fun τ : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (r * (τ : ℂ))) * g τ m k := by
  funext τ
  simp only [untwist, hr, Function.Periodic.qParam, Complex.ofReal_one, div_one]

/-- The holomorphic component at a reduced index, with its translation phase removed, as a
convergent Laurent series in the ordinary cusp parameter. -/
theorem hasLaurentExpansion_untwist {m : ℕ} (k : Fin m) : HasLaurentExpansion 1 (untwist k) where
  width_pos := zero_lt_one
  holomorphic := untwist_mdifferentiable k (holomorphic m k)
  periodic := (fourier_expansion m k).1
  meromorphic := (fourier_expansion m k).2.1

/-- The Fourier series of the original scalar component on the upper half-plane.
The coefficient of index n in the width-one Laurent expansion occurs at
exponent n + φ, where φ is the translation exponent of k. -/
theorem hasSum_fourier_g {m : ℕ} (k : Fin m) (τ : ℍ) :
    HasSum (fun n : ℤ ↦ (TauCeti.UpperHalfPlane.laurentQExpansion 1 (untwist k)).coeff n *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) + phase m k.val) * (τ : ℂ)))
      (g τ m k) := by
  let z := (phase m k.val : ℂ) * (τ : ℂ)
  have hs := ((hasLaurentExpansion_untwist k).hasSum τ).mul_left (Periodic.qParam 1 z)
  have hg : Periodic.qParam 1 z * untwist k τ = g τ m k := by
    rw [untwist, ← mul_assoc, ← Periodic.qParam_one_add, neg_mul, show z = (phase m k.val : ℂ) * (τ : ℂ) from rfl,
      add_neg_cancel]
    simp [Periodic.qParam]
  rw [hg] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [TauCeti.Periodic.qParam_zpow, Periodic.qParam, Complex.ofReal_one, div_one, div_one,
    mul_left_comm, ← Complex.exp_add]
  congr 2
  unfold z
  ring

end DegreeNine
