module

public import FormalNeighborhoods.DegreeNine.Fourier.Defs
public import FormalNeighborhoods.ModularForms.LaurentExpansion
import FormalNeighborhoods.DegreeNine.Completion.Basic

/-!
# Convergence of untwisted Fourier expansions

A periodic holomorphic function with a meromorphic cusp has a Laurent
expansion that converges throughout the upper half-plane. Passing from a
ramified cusp coordinate to width one identifies the integer exponents.
-/

public section
noncomputable section
namespace DegreeNine

open UpperHalfPlane Filter Function TauCeti.UpperHalfPlane
open scoped Manifold Topology

theorem untwist_mdifferentiable {m : ℕ} (k : Fin m)
    (h : AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet) : MDiff (untwist k) := by
  intro τ
  have hu : AnalyticAt ℂ (fun t ↦ Function.Periodic.qParam 1 (-(phase m k.val : ℂ) * t) *
      g t m k) (τ : ℂ) := (by
    unfold Function.Periodic.qParam
    fun_prop : AnalyticAt ℂ (fun t ↦ Function.Periodic.qParam 1 (-(phase m k.val : ℂ) * t))
      (τ : ℂ)).mul (h (τ : ℂ) τ.2)
  exact hu.differentiableAt.mdifferentiableAt.comp τ (mdifferentiable_coe τ)

/-- Descend meromorphy and compare Laurent expansions on the finite cyclic cusp cover. -/
theorem untwist_expansion_root_cusp {m : ℕ} (k : Fin m)
    (hol : MDiff (untwist k)) (per : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1)
    (L : ℕ+) (mero : MeromorphicAt (UpperHalfPlane.cuspFunction (L : ℕ) (untwist k)) 0) :
    FormalNeighborhoods.HasLaurentExpansion 1 (untwist k) ∧
      laurentQExpansion (L : ℕ) (untwist k) = LaurentSeries.expand ℂ L (fourier k) := by
  have hmer := meromorphicAt_cuspFunction_of_pnat_mul zero_lt_one per hol L
    (by simpa only [mul_one] using mero)
  exact ⟨⟨zero_lt_one, hol, per, hmer⟩,
    by simpa only [mul_one] using laurentQExpansion_pnat_mul per hmer L⟩

/-- The final Fourier conclusion follows once the arithmetic Laurent expansion
has been obtained on a finite cyclic cover of the cusp. -/
theorem fourier_expansion_of_root_cusp {m : ℕ} (k : Fin m)
    (hol : AnalyticOnNhd ℂ (fun τ ↦ g τ m k) UpperHalfPlane.upperHalfPlaneSet)
    (per : Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1) (L : ℕ+)
    (mero : MeromorphicAt (UpperHalfPlane.cuspFunction (L : ℕ) (untwist k)) 0)
    (rat : ∀ n : ℤ, ∃ c : ℚ, (laurentQExpansion (L : ℕ) (untwist k)).coeff n = (c : ℂ)) :
    Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction 1 (untwist k)) 0 ∧
      (∀ n : ℤ, ∃ c : ℚ, (fourier k).coeff n = (c : ℂ)) ∧
      ∀ τ : ℍ, HasSum (fun n : ℤ ↦ (fourier k).coeff n *
        Function.Periodic.qParam 1 (τ : ℂ)^n) (untwist k τ) := by
  obtain ⟨h, hL⟩ := untwist_expansion_root_cusp k (untwist_mdifferentiable k hol) per L mero
  refine ⟨per, h.meromorphic, ?_, h.hasSum⟩
  intro n
  obtain ⟨c, hc⟩ := rat ((L : ℕ) * n)
  rw [hL, LaurentSeries.coeff_expand_mul] at hc
  exact ⟨c, hc⟩

/-- The Fourier expansion of the normalized height-one holomorphic component. -/
theorem fourier_expansion_one (k : Fin 1) :
    Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction 1 (untwist k)) 0 ∧
      (∀ n : ℤ, ∃ c : ℚ, (fourier k).coeff n = (c : ℂ)) ∧
      ∀ τ : ℍ, HasSum (fun n : ℤ ↦ (fourier k).coeff n *
        Function.Periodic.qParam 1 (τ : ℂ)^n) (untwist k τ) := by
  have h : untwist k = (1 : ℍ → ℂ) := by
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    funext τ
    have hG := congrFun (g_one (τ : ℂ) τ.2) 0
    simp only [untwist, hG, phase, Fin.val_zero, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div,
      sub_self, Rat.cast_zero, neg_zero, zero_mul, Function.Periodic.qParam, Complex.ofReal_one,
      mul_zero, zero_div, Complex.exp_zero, mul_one, Pi.one_apply]
  have hp : Periodic ((1 : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 := fun _ ↦ rfl
  have hM : MeromorphicAt (UpperHalfPlane.cuspFunction 1 (1 : ℍ → ℂ)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 1
  have hD : MDiff (1 : ℍ → ℂ) := mdifferentiable_const
  have hC : ∀ τ : ℍ, HasSum (fun n : ℤ ↦ (laurentQExpansion 1 (1 : ℍ → ℂ)).coeff n *
      Function.Periodic.qParam 1 (τ : ℂ)^n) ((1 : ℍ → ℂ) τ) :=
    (FormalNeighborhoods.HasLaurentExpansion.mk zero_lt_one hD hp hM).hasSum
  have hSeries : fourier k = 1 := by rw [show fourier k = laurentQExpansion 1 (untwist k) from rfl, h,
    laurentQExpansion_one]
  rw [h]
  refine ⟨hp, hM, ?_, ?_⟩
  · intro j
    rw [hSeries, HahnSeries.coeff_one]
    split_ifs
    · exact ⟨1, Rat.cast_one.symm⟩
    · exact ⟨0, Rat.cast_zero.symm⟩
  · simpa only [hSeries, laurentQExpansion_one] using hC

end DegreeNine
