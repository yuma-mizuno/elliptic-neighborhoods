module

public import FormalNeighborhoods.Naturality.Linear
public import FormalNeighborhoods.Naturality.Area
public import Mathlib.Analysis.Complex.Liouville

/-! The holomorphic normal multiplier relates the two theta metrics up to
a constant, and identifies the two Chern connections. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries Filter Series
open scoped Topology ContDiff ComplexConjugate

variable {d d' : Data} {h : Walls d} {h' : Walls d'} {μ ν : ℝ} {m : ℕ}


open Real TauCeti
open Complex (I)

namespace Marking
variable (A : Marking d d')

/-- The real part is half the log ratio of the two metric coefficients. -/
def gauge (z : ℂ) : ℂ :=
  π * d.n * (((d'.τ.im : ℂ) / d.τ.im - A.α^2) * z^2 / 2 -
    2 * I * A.α * A.t.im * z + (A.t.im : ℂ)^2) / d'.τ.im

theorem gauge_re (z : ℂ) :
    (A.gauge z).re = π * d.n * ((A.point z).im^2 / d'.τ.im - z.im^2 / d.τ.im) := by
  have ha := A.area
  rw [Complex.normSq_apply] at ha
  have ey : d'.τ.im / d.τ.im = A.α.re * A.α.re + A.α.im * A.α.im :=
    (div_eq_iff d.hτ.ne').mpr ha.symm
  have er : (d'.τ.im : ℂ) / d.τ.im = (Complex.normSq A.α : ℂ) := by
    rw [← Complex.ofReal_div,ey,Complex.normSq_apply]
  have ez : z.im ^ 2 / d.τ.im = (A.α.re * A.α.re + A.α.im * A.α.im) * z.im ^ 2 / d'.τ.im := by
    rw [← ey]
    field_simp [d.hτ.ne',d'.hτ.ne']
  rw [gauge,er,ez]
  simp only [point, pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.add_re,Complex.sub_im,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im,
    Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.re_ofNat,Complex.im_ofNat]
  field_simp [d'.hτ.ne']
  ring

theorem gauge_deriv (z : ℂ) : HasDerivAt A.gauge
    (thetaConnectionForm d.n d.τ z - A.α * thetaConnectionForm d'.n d'.τ (A.point z)) z := by
  unfold gauge
  have h := ((((hasDerivAt_id' z).pow 2).const_mul
    ((d'.τ.im : ℂ) / d.τ.im - A.α^2) |>.div_const 2).sub
      ((hasDerivAt_id' z).const_mul (2 * I * A.α * A.t.im)) |>.add_const ((A.t.im : ℂ)^2)
      |>.const_mul ((π : ℂ) * d.n) |>.div_const (d'.τ.im : ℂ))
  convert h using 1
  have hi (w : ℂ) : 2 * I * (w.im : ℂ) = w - conj w := by apply Complex.ext <;> simp; ring
  have hp := hi (A.point z)
  simp only [point,map_add,map_mul] at hp
  simp only [thetaConnectionForm_def,← A.degree,point]
  push_cast
  field_simp [A.scale,d.hτ.ne',d'.hτ.ne',Complex.I_ne_zero]
  linear_combination d.n * (d'.τ.im : ℂ) * hi z - d.n * (d.τ.im : ℂ) * A.α * hp +
    d.n * (d.τ.im : ℂ) * A.α * hi A.t + d.n * conj z * A.area_complex

/-- The normal multiplier after dividing out the exponential of the marking's holomorphic gauge. -/
def normalized (z : ℂ) := A.r z / Complex.exp (A.gauge z)

theorem normalized_norm (z : ℂ) :
    ‖A.normalized z‖ ^ 2 = ‖A.r z‖ ^ 2 * thetaMetric d'.n d'.τ (A.point z) /
      thetaMetric d.n d.τ z := by
  rw [normalized,norm_div,div_pow,Complex.norm_exp, A.gauge_re, sq (Real.exp _),
    ← Real.exp_add,thetaMetric_def,thetaMetric_def, ← A.degree,mul_div_assoc,
    ← Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
  push_cast
  congr 2
  ring

theorem normalized_norm_shift (l : ℤ × ℤ) (z : ℂ) :
    ‖A.normalized (d.shift l z)‖ = ‖A.normalized z‖ := by
  have he := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (A.normal l z)
  simp only [norm_mul,mul_pow] at he
  have h₁ : thetaMetric d.n d.τ (d.shift l z) * ‖d.factor l z‖ ^ 2 =
      thetaMetric d.n d.τ z :=
    thetaMetric_add_mul_norm_thetaFactor_sq d.hτ.ne' _ _ _
  have h₂ : thetaMetric d'.n d'.τ (d'.shift (A.L l) (A.point z)) *
      ‖d'.factor (A.L l) (A.point z)‖ ^ 2 = thetaMetric d'.n d'.τ (A.point z) :=
    thetaMetric_add_mul_norm_thetaFactor_sq d'.hτ.ne' _ _ _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normalized_norm, normalized_norm,show A.point (d.shift l z) = d'.shift (A.L l) (A.point z)
    from A.base l z,div_eq_div_iff (thetaMetric_pos _).ne' (thetaMetric_pos _).ne',← h₁,← h₂]
  change ‖A.r (d.shift l z)‖ ^ 2 * ‖d.factor l z‖ ^ 2 =
    ‖d'.factor (A.L l) (A.point z)‖ ^ 2 * ‖A.r z‖ ^ 2 at he
  linear_combination thetaMetric d.n d.τ (d.shift l z) *
    thetaMetric d'.n d'.τ (d'.shift (A.L l) (A.point z)) * he

theorem normalized_eq (z : ℂ) : A.normalized z = A.normalized 0 := by
  have hn : Differentiable ℂ A.normalized :=
    A.regular.div (Differentiable.cexp (fun w ↦ (A.gauge_deriv w).differentiableAt))
      fun _ ↦ Complex.exp_ne_zero _
  let σ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  have hp (z : ℂ) (w : ℂ) (hw : w ∈ σ.periodPair.lattice) :
      ‖A.normalized (z+w)‖ = ‖A.normalized z‖ := by
    obtain ⟨n,m,rfl⟩ := PeriodPair.mem_lattice.mp hw
    simp only [UpperHalfPlane.periodPair_ω₁,UpperHalfPlane.periodPair_ω₂,mul_one]
    rw [add_comm ((n : ℂ) * σ), ← add_assoc]
    exact A.normalized_norm_shift (m,n) z
  obtain ⟨C,hC⟩ := (IsZLattice.isCompact_range_of_periodic σ.periodPair.lattice _
    hn.continuous.norm hp).isBounded.bddAbove
  apply hn.apply_eq_apply_of_bounded _ z 0
  exact isBounded_iff_forall_norm_le.mpr ⟨C,by rintro _ ⟨w,rfl⟩; exact hC ⟨w,rfl⟩⟩

theorem multiplier_deriv (z : ℂ) : HasDerivAt A.r
    ((thetaConnectionForm d.n d.τ z - A.α * thetaConnectionForm d'.n d'.τ (A.point z)) * A.r z) z := by
  have e : A.r = fun w ↦ A.normalized 0 * Complex.exp (A.gauge w) := by
    funext w
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp (A.normalized_eq w)
  rw [e]
  convert (A.gauge_deriv z).cexp.const_mul (A.normalized 0) using 1
  ring

end Marking
end FormalNeighborhoods
