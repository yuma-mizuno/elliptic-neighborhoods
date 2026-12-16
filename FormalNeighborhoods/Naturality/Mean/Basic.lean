module

public import FormalNeighborhoods.Naturality.Metric

/-! Invariance of normalized torus averages. Translation invariance on both
tori lets us compare the two means by interchanging two compact integrals. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open MeasureTheory Set

/-- Invariance of a function under translations by both lattice periods and their integral
combinations. -/
def DoublyPeriodic (d : Data) (f : ℂ → ℂ) : Prop := ∀ l z, f (d.shift l z) = f z

theorem DoublyPeriodic.mean_shift {f : ℂ → ℂ} (h : DoublyPeriodic d f) (w : ℂ) :
    torusMean d (fun z ↦ f (z+w)) = torusMean d f := by
  have hp : Function.Periodic f 1 := fun z ↦ by simpa [Data.shift] using h (1,0) z
  have hq : Function.Periodic f d.τ := fun z ↦ by simpa [Data.shift] using h (0,1) z
  let s := w.im / d.τ.im
  let r := w.re - s*d.τ.re
  have ew : w = r + s*d.τ := by
    apply Complex.ext
    · simp [r]
    · simp [s,div_mul_cancel₀ _ d.hτ.ne']
  rw [torusMean_eq_translated_rectangle d hp hq r s,torusMean]
  rw [← zero_add s,show (0 : ℝ) + s + 1 = 1+s by ring,
    ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [← zero_add r,show (0 : ℝ) + r + 1 = 1+r by ring,
    ← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [ew]
  push_cast
  ring_nf

private abbrev square := (Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1)

private def coord (d : Data) (p : ℝ × ℝ) := (p.2 : ℂ) + p.1*d.τ

private theorem mean_integral (d : Data) {f : ℂ → ℂ} (hf : Continuous f) :
    torusMean d f = ∫ p in square, f (coord d p) := by
  have hc : Continuous (fun p ↦ f (coord d p)) := hf.comp (by unfold coord; fun_prop)
  have hi := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc :
    IsCompact square) (μ := (volume : Measure ℝ).prod volume)
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  rw [torusMean, square,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hi]
  simp only [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ioc_ae_eq_Icc,coord]

theorem torusMean_swap (d d' : Data) {f : ℂ → ℂ → ℂ}
    (hf : Continuous (Function.uncurry f)) :
    torusMean d (fun z ↦ torusMean d' (f z)) =
      torusMean d' (fun w ↦ torusMean d (fun z ↦ f z w)) := by
  have aux {a b : Data} {g : ℂ → ℂ → ℂ} (hg : Continuous (Function.uncurry g)) :
      torusMean a (fun z ↦ torusMean b (g z)) =
        ∫ p in square, ∫ q in square, g (coord a p) (coord b q) := by
    have hc : Continuous (fun z ↦ torusMean b (g z)) := by
      unfold torusMean
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hg.comp (show Continuous (fun q : (ℂ × ℝ) × ℝ ↦
        (q.1.1,(q.2 : ℂ) + q.1.2 * b.τ)) by fun_prop)
    rw [mean_integral a hc]
    exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) (fun p _ ↦
      mean_integral b (hg.comp (continuous_const.prodMk continuous_id)))
  rw [aux hf,aux (g := fun w z ↦ f z w) (hf.comp continuous_swap)]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  have hc : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (coord d x.1) (coord d' x.2)) :=
    hf.comp (show Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (coord d x.1,coord d' x.2)) by unfold coord; fun_prop)
  have hs : IsCompact square := isCompact_Icc.prod isCompact_Icc
  exact hc.continuousOn.integrableOn_compact (hs.prod hs)

theorem torusMean_const (d : Data) (a : ℂ) : torusMean d (fun _ ↦ a) = a := by
  simp [torusMean]

theorem DoublyPeriodic.mark {f : ℂ → ℂ} (h : DoublyPeriodic d' f) (A : Marking d d') :
    DoublyPeriodic d (f ∘ A.point) := by
  intro l z
  simp only [Function.comp_apply,Marking.point,A.base,h (A.L l)]

theorem DoublyPeriodic.mean_mark {f : ℂ → ℂ} (hp : DoublyPeriodic d' f) (hf : Continuous f)
    (A : Marking d d') : torusMean d (f ∘ A.point) = torusMean d' f := by
  have hw (w : ℂ) : torusMean d (fun z ↦ f (A.point z + w)) = torusMean d (f ∘ A.point) := by
    rw [← (hp.mark A).mean_shift (w / A.α)]
    congr 1
    funext z
    simp only [Function.comp_apply, Marking.point, mul_add, mul_div_cancel₀ _ A.scale]
    ring_nf
  have hz (z : ℂ) : torusMean d' (fun w ↦ f (A.point z + w)) = torusMean d' f := by
    simp_rw [add_comm (A.point z)]
    exact hp.mean_shift _
  have e := torusMean_swap d d' (f := fun z w ↦ f (A.point z + w))
    (hf.comp (show Continuous (fun p : ℂ × ℂ ↦ A.point p.1 + p.2) by
      unfold Marking.point; fun_prop))
  simp_rw [hw,hz,torusMean_const] at e
  exact e.symm

end FormalNeighborhoods
