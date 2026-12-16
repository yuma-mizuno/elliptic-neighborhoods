module

public import FormalNeighborhoods.Harmonic.Hamilton.Strict.Transport
public import FormalNeighborhoods.Harmonic.Hamilton.Strict.Calculus

/-! The two transported coordinate images and their descent to the marked surface. -/

public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff ComplexConjugate

variable {d : Data} {h : Walls d} {H : ℂ → Walls d} {b : ℝ} {m : ℕ}

theorem poisson_normal_base : poissonBracket entireNormal entireBase =
    (kappa⁻¹ : ℂ) • entireNormal := by
  apply Subtype.ext
  rw [poissonBracket_apply,Subalgebra.coe_smul,Algebra.smul_def,PowerSeries.algebraMap_apply]
  change bracket X Series.base = C (fun _ ↦ kappa⁻¹) * X
  have hb : dz Series.base = 1 := Series.Axis.horizontal_base
  have hx : dz (X : Series) = 0 := Series.Axis.horizontal_X
  rw [bracket, hb, hx, euler,derivative_X,mul_one,mul_one,zero_mul,sub_zero]

theorem normal_order : JetEq 1 entireNormal.val 0 := by
  intro j hj
  rw [show j = 0 by omega, map_zero]
  exact coeff_zero_X

theorem vertical_normal_bracket (hH : IsCompletion h H) (hs : Irrational b) (y : ℝ) :
    let V := verticalLimit (gaussian_smallTail hH hs) y
    poissonBracket (V entireNormal) (V entireBase) = (kappa⁻¹ : ℂ) • V entireNormal := by
  intro V
  unfold V
  rw [← verticalLimit_poisson,poisson_normal_base]
  exact map_smul (verticalHom (gaussian_smallTail hH hs) y) _ _

theorem strictTransport_deckZ (hH : IsCompletion h H) (hs : Irrational b) {ss : List ℚ}
    (hss : IsSlopeList d (-b*d.n) m ss) (a : ℤ) (n : ℕ) :
    JetEq (m+1) (deckPull d (a,n) (strictTransport hH hs entireBase))
      (Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal)
        ((hamiltonStep h ss)^[n] (Series.base + C (fun _ ↦ (a : ℂ))))) := by
  let G := entireBase + algebraMap ℂ entireSeries (a : ℂ)
  have he : G.val = Series.base + C (fun _ ↦ (a : ℂ)) := by
    unfold G
    rw [Subalgebra.coe_add,Subalgebra.coe_algebraMap,PowerSeries.algebraMap_apply]
    rfl
  rw [← he]
  exact strictTransport_lattice hH hs hss a n entireBase G ((deckPull_int_base d a).trans he.symm)

theorem strictTransport_deckT (hH : IsCompletion h H) (hs : Irrational b) {ss : List ℚ}
    (hss : IsSlopeList d (-b*d.n) m ss) (a : ℤ) (n : ℕ) :
    JetEq (m+1) (deckPull d (a,n) (strictTransport hH hs entireNormal))
      (Series.pull (strictTransport hH hs entireBase) (strictTransport hH hs entireNormal)
        ((hamiltonStep h ss)^[n] X)) := by
  apply strictTransport_lattice hH hs hss a n entireNormal entireNormal
  ext j z
  rw [coeff_deckPull_int]
  change coeff j (X : Series) _ = coeff j (X : Series) _
  rw [coeff_X]
  split <;> rfl

theorem strictTransport_apply (hH : IsCompletion h H) (hs : Irrational b) (F : entireSeries) :
    strictTransport hH hs F = strictRead d (H (conj d.τ))
      (fun r ↦ transport ((gaussianRectangle d hH).horizontalPath (realDepth d)) b r
        (verticalLimit (gaussian_smallTail hH hs) (realDepth d) F)) := by
  apply evaluateSeries_ext
  intro z
  rw [strictTransport_eval,standardTransport_apply,evaluateSeries_strictRead]

end FormalNeighborhoods
