module

public import TauCeti.NumberTheory.ModularForms.JacobiTheta.Sections
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Analytic.Constructions

/-!
# Joint analyticity of theta sections

For positive level the second argument of the Jacobi theta function stays
in the upper half-plane. The resulting section varies holomorphically
with the period and with the point on the universal cover.
-/

public section
noncomputable section

namespace FormalNeighborhoods

open Filter
attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-- Holomorphic dependence of the theta function before choosing a chart on the upper half-plane. -/
theorem analyticAt_characteristicTheta (N : ℕ) (hN : 0 < N) (j : Fin N) {τ z : ℂ}
    (hτ : 0 < τ.im) :
    AnalyticAt ℂ (fun q : ℂ × ℂ ↦ TauCeti.characteristicTheta N q.1 0 0 j.val q.2) (τ,z) := by
  let S : Set (ℂ × ℂ) := {q | 0 < q.2.im}
  have hS : IsOpen S := (Complex.continuous_im.comp continuous_snd).isOpen_preimage _ isOpen_Ioi
  have hd : DifferentiableOn ℂ (fun x : ℂ × ℂ ↦ jacobiTheta₂ x.1 x.2) S := fun q hq ↦
    (hasFDerivAt_jacobiTheta₂ q.1 hq).differentiableAt.differentiableWithinAt
  let g (q : ℂ × ℂ) : ℂ × ℂ := ((N : ℂ) * q.2 + ((j.val : ℂ)+0) * q.1 - 0, (N : ℂ) * q.1)
  have hg : AnalyticAt ℂ g (τ,z) := by unfold g; fun_prop
  have him : 0 < (g (τ,z)).2.im := by
    change 0 < ((N : ℂ) * τ).im
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    positivity
  have hc := (hd.analyticAt_of_finiteDimensional (hS.mem_nhds him)).comp hg
  simp only [TauCeti.characteristicTheta_apply]
  refine (by fun_prop : AnalyticAt ℂ (fun q : ℂ × ℂ ↦
    Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℕ) : ℤ) + (0 : ℝ)) * q.2)) (τ,z)).mul ?_
  exact hc.congr (Eventually.of_forall fun q ↦ by
    simp only [Function.comp_apply, g, Int.cast_natCast, Complex.ofReal_zero])

end FormalNeighborhoods
