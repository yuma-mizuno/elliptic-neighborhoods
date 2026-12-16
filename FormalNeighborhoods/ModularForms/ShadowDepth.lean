module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.NumberTheory.ModularForms.HalfIntegral.Basic
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Differential depth for weight one-half shadows

The normalized antiholomorphic derivative lies in the span of conjugated
forms times products of two lower-depth factors. The two depth indices
record how the derivative reduces the available depth.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open scoped ComplexConjugate

/-- A product of two lower-depth factors and the conjugate of a weight
one-half modular form, with room in the depth budget for one derivative. -/
structure ShadowProduct (d : ℕ) where
  i : Fin d
  j : Fin d
  depth_le : i.val + j.val + 1 ≤ d
  u : ℂ → ℂ
  v : ℂ → ℂ
  N : ℕ
  level_pos : 0 < N
  θ : TauCeti.HalfIntegralForm 0 (CongruenceSubgroup.Gamma (4*N))

/-- The function represented by a single term of the shadow. -/
def ShadowProduct.eval {d : ℕ} (t : ShadowProduct d) (τ : UpperHalfPlane) : ℂ :=
  conj (t.θ τ) * t.u τ * t.v τ

/-- Generator functions for a given predicate on the two factors. -/
def ShadowProduct.generators (d : ℕ) (bounded : Fin d → (ℂ → ℂ) → Prop) :
    Set (UpperHalfPlane → ℂ) :=
  {p | ∃ t : ShadowProduct d, bounded t.i t.u ∧ bounded t.j t.v ∧ p = t.eval}

/-- A bound on the depth of a real analytic function on ℍ, relative to
weight 1/2 shadows. A derivative costs one step. The two factors of each
product divide the remaining budget. The span consists of finite linear
combinations with constant complex coefficients. This definition concerns
the differential equation only. The modular transformations are separate. -/
def ShadowDepthLE (d : ℕ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℝ f {τ : ℂ | 0 < τ.im} ∧
  (AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im} ∨
    (0 < d ∧ (fun τ : UpperHalfPlane ↦
      (τ.im : ℂ) * Complex.sqrt τ.im * TauCeti.conjWirtingerDeriv f τ 1) ∈
      Submodule.span ℂ (ShadowProduct.generators d (fun i F ↦ ShadowDepthLE i.val F))))
termination_by d
decreasing_by exact Fin.isLt _

/-- At depth zero the differential condition reduces to holomorphy on ℍ. -/
@[simp]
theorem shadowDepthLE_zero_iff (f : ℂ → ℂ) :
    ShadowDepthLE 0 f ↔ AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im} := by
  rw [ShadowDepthLE]
  simp only [Nat.lt_irrefl, false_and, or_false]
  exact ⟨And.right, fun h ↦ ⟨h.restrictScalars (𝕜 := ℝ),h⟩⟩

theorem ShadowDepthLE.analyticOnNhd {d : ℕ} {f : ℂ → ℂ} (h : ShadowDepthLE d f) :
    AnalyticOnNhd ℝ f {τ : ℂ | 0 < τ.im} := by
  rw [ShadowDepthLE] at h
  exact h.1

theorem ShadowDepthLE.of_holomorphic {d : ℕ} {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f {τ : ℂ | 0 < τ.im}) : ShadowDepthLE d f := by
  rw [ShadowDepthLE]
  exact ⟨h.restrictScalars (𝕜 := ℝ), Or.inl h⟩

/-- A decomposition of the normalized antiholomorphic derivative into
admissible products gives a positive depth bound. -/
theorem ShadowDepthLE.of_mem_span {d : ℕ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℝ f {τ : ℂ | 0 < τ.im}) (hd : 0 < d)
    (hs : (fun τ : UpperHalfPlane ↦
      (τ.im : ℂ) * Complex.sqrt τ.im * TauCeti.conjWirtingerDeriv f τ 1) ∈
        Submodule.span ℂ (ShadowProduct.generators d (fun i F ↦ ShadowDepthLE i.val F))) :
    ShadowDepthLE d f := by
  rw [ShadowDepthLE]
  exact ⟨hf, Or.inr ⟨hd, hs⟩⟩

/-- The depth bounds form an increasing filtration. A product contributing
at depth d retains the same two factor depths at every larger bound. -/
theorem ShadowDepthLE.mono {d e : ℕ} {f : ℂ → ℂ} (hf : ShadowDepthLE d f) (h : d ≤ e) :
    ShadowDepthLE e f := by
  rw [ShadowDepthLE] at hf
  rcases hf with ⟨ha, hol | ⟨hd, hs⟩⟩
  · exact .of_holomorphic hol
  refine .of_mem_span ha (hd.trans_le h) (Submodule.span_mono ?_ hs)
  rintro p ⟨t, hu, hv, rfl⟩
  exact ⟨{ i := t.i.castLE h
           j := t.j.castLE h
           depth_le := t.depth_le.trans h
           u := t.u
           v := t.v
           N := t.N
           level_pos := t.level_pos
           θ := t.θ }, hu, hv, rfl⟩

end FormalNeighborhoods
