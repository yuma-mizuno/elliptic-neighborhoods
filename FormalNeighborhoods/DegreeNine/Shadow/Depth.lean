module

public import FormalNeighborhoods.ModularForms.ShadowDepth
public import FormalNeighborhoods.DegreeNine.Completion.Component
public import FormalNeighborhoods.DegreeNine.Shadow.Component
public import FormalNeighborhoods.DegreeNine.Theta.HalfIntegral
import TauCeti.Analysis.Complex.Sqrt

/-!
# Differential depth of scalar completions

A weighted antiholomorphic derivative lies in the span of products of a
conjugate theta shadow with two lower-depth factors. The two factor depths
and one derivative fit within the depth bound of height minus one.
-/

public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods (ShadowProduct ShadowDepthLE shadowDepthLE_zero_iff)

open scoped ComplexConjugate Topology

private theorem scalar_one_analytic (k : Fin 1) :
    AnalyticOnNhd ℂ (fun τ ↦ H 1 k τ (conj τ)) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hnear : ∀ᶠ z : ℂ in 𝓝 τ, 0 < z.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτ
  refine (analyticAt_const (v := (1 : ℂ))).congr ?_
  filter_upwards [hnear] with z hz
  have hu : (conj z).im < 0 := by simpa using hz
  rw [H_eq, (first_level z (conj z) hz hu).1]
  rfl

private theorem diagonal_prefactor (τ : UpperHalfPlane) :
    (τ.im : ℂ) * Complex.sqrt τ.im *
      (3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I * τ.im * Complex.sqrt τ.im)) =
    3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I) := by
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  have hs : Complex.sqrt τ.im ≠ 0 := by
    intro h
    apply hy
    simpa [h] using (Complex.sq_sqrt (τ.im : ℂ)).symm
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Every component has differential depth at most its height minus one. -/
theorem shadow_depth (m : ℕ) (k : Fin m) :
    ShadowDepthLE (m-1) (fun τ ↦ H m k τ (conj τ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm : 0 < m := k.pos
    by_cases hm₁ : m = 1
    · subst m
      exact (shadowDepthLE_zero_iff _).mpr (scalar_one_analytic k)
    obtain ⟨hPart,_,_,_,hEquation⟩ := mock_component m k
    let d := m-1
    have hd : 0 < d := by dsimp [d]; omega
    refine ShadowDepthLE.of_mem_span hPart.diagonal hd ?_
    let term (a : Fin m) : UpperHalfPlane → ℂ :=
      if ha : 0 < a.val then
        let b := m-a.val
        let r : Fin (a.val+b) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
        (Real.sqrt ((m : ℝ) * a.val * b) : ℂ) •
          ∑ i : Fin a.val, ∑ j : Fin b, fun τ : UpperHalfPlane ↦
            conj (kernel τ i j r) * H a.val i τ (conj (τ : ℂ)) * H b j τ (conj (τ : ℂ))
      else 0
    let c : ℂ := 3 * (Real.sqrt 2 : ℂ) / (32 * Real.pi * Complex.I)
    have hsum : (fun τ : UpperHalfPlane ↦
      (τ.im : ℂ) * Complex.sqrt τ.im *
        TauCeti.conjWirtingerDeriv (fun z ↦ H m k z (conj z)) τ 1) = c • ∑ a, term a := by
      funext τ
      rw [hEquation τ τ.im_pos]
      simp only [source, ← Complex.im_eq_sub_conj, UpperHalfPlane.coe_im, starRingEnd_self_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [← mul_assoc, diagonal_prefactor]
      unfold c
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : 0 < a.val
      · simp only [term, dite_eq_left ha, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      · simp only [term, dite_eq_right ha, Pi.zero_apply]
    rw [hsum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro a _
    by_cases ha : 0 < a.val
    · let b := m-a.val
      have hb : 0 < b := Nat.sub_pos_of_lt a.isLt
      have hb' : b < m := by dsimp [b]; omega
      let r : Fin (a.val+b) := k.cast (by rw [Nat.add_sub_of_le a.isLt.le])
      let ia : Fin d := ⟨a.val-1, by dsimp [d]; omega⟩
      let ib : Fin d := ⟨b-1, by dsimp [d,b] at *; omega⟩
      simp only [term, dite_eq_left ha]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      apply Submodule.sum_mem
      intro j _
      obtain ⟨N,hN,θ,hθ⟩ := shadow_entry i j r
      let product : ShadowProduct d :=
        { i := ia
          j := ib
          depth_le := by dsimp [ia,ib,d,b]; omega
          u := fun z ↦ H a.val i z (conj z)
          v := fun z ↦ H b j z (conj z)
          N := N
          level_pos := hN
          θ := θ }
      apply Submodule.subset_span
      exact ⟨product,ih a.val a.isLt i,ih b hb' j,
        funext fun τ ↦ by simp only [product,ShadowProduct.eval,hθ τ,r,b]⟩
    · simp [term,ha]

end DegreeNine
