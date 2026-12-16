module

public import FormalNeighborhoods.Theta.Bracket.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The theta bracket

The lattice multipliers are compatible with the weighted Poisson bracket on theta sections. Bracketing sections of weights `a` and `b` gives a section of weight `a + b`.
-/

public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data}

/-- Membership in a theta piece amounts to entire analyticity and the prescribed transformation
under every lattice translation. -/
theorem thetaPiece_mem_iff {m : ℕ} {f : ℂ → ℂ} :
    f ∈ ThetaPiece d m ↔
      Differentiable ℂ f ∧ ∀ l z, f (d.shift l z) = d.factor l z ^ m * f z := by
  have factor_pow (l : ℤ × ℤ) (z : ℂ) :
      TauCeti.thetaFactor (↑(d.n * m) : ℤ) d.τ 0 0 l.1 l.2 z = d.factor l z ^ m := by
    rw [Data.factor, TauCeti.thetaFactor_def, TauCeti.thetaFactor_def, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  constructor
  · intro hf
    refine ⟨(TauCeti.mem_thetaSections_iff.mp hf).1, fun l z ↦ ?_⟩
    rw [← factor_pow]
    exact TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections hf l.1 l.2 z
  · rintro ⟨hf, h⟩
    refine TauCeti.mem_thetaSections_iff_differentiable_and_forall_add_eq_thetaFactor_mul.mpr
      ⟨hf, fun a b z ↦ ?_⟩
    rw [factor_pow (a, b)]
    exact h (a, b) z

theorem Data.factor_nonzero (d : Data) (l : ℤ × ℤ) (z : ℂ) : d.factor l z ≠ 0 :=
  TauCeti.thetaFactor_ne_zero l.1 l.2 z

/-- The derivative of a theta section transforms by the product rule for the lattice multiplier. -/
theorem thetaPiece_deriv_shift {m : ℕ} (f : ThetaPiece d m) (l : ℤ × ℤ) (z : ℂ) :
    deriv f.val (d.shift l z) =
      d.factor l z ^ m * (deriv f.val z - kappa * d.n * l.2 * m * f.val z) := by
  have h := thetaPiece_mem_iff.mp f.property
  have shift_deriv : HasDerivAt (d.shift l) 1 z :=
    ((hasDerivAt_id z).add_const (l.1 : ℂ)).add_const (l.2 * d.τ)
  have factor_deriv : HasDerivAt (fun w ↦ d.factor l w ^ m)
      ((m : ℂ) * -(kappa * d.n * l.2) * d.factor l z ^ m) z := by
    have hf := TauCeti.hasDerivAt_thetaFactor (k := (d.n : ℤ)) (τ := d.τ)
      (α := 0) (β := 0) l.1 l.2 z
    have hf' : HasDerivAt (d.factor l) (-(kappa * d.n * l.2) * d.factor l z) z := by
      change HasDerivAt (fun w ↦ TauCeti.thetaFactor (d.n : ℤ) d.τ 0 0 l.1 l.2 w) _ z
      simpa only [kappa, Data.factor, Int.cast_natCast] using hf
    convert hf'.pow m using 1
    cases m with
    | zero => simp
    | succ m => simp [pow_succ]; ring
  have hcomp := (h.1 (d.shift l z)).hasDerivAt.comp z shift_deriv
  have hmul := factor_deriv.mul (h.1 z).hasDerivAt
  have hfun : f.val ∘ d.shift l = fun w ↦ d.factor l w ^ m * f.val w := funext (h.2 l)
  rw [hfun] at hcomp
  have he := hcomp.deriv.symm.trans hmul.deriv
  rw [mul_one] at he
  rw [he]
  ring

/-- The weighted theta bracket of sections of weights `a` and `b` is a theta section of weight `a
+ b`. -/
theorem thetaBracket_mem {a b : ℕ} (f : ThetaPiece d a) (g : ThetaPiece d b) :
    thetaBracket a b f.val g.val ∈ ThetaPiece d (a+b) := by
  have hf := thetaPiece_mem_iff.mp f.property
  have hg := thetaPiece_mem_iff.mp g.property
  refine thetaPiece_mem_iff.mpr ⟨?_, fun l z ↦ ?_⟩
  · have hdf : Differentiable ℂ (deriv f.val) :=
      fun z ↦ (hf.1.analyticAt z).deriv.differentiableAt
    have hdg : Differentiable ℂ (deriv g.val) :=
      fun z ↦ (hg.1.analyticAt z).deriv.differentiableAt
    exact (((hg.1.const_mul (b : ℂ)).mul hdf).sub ((hf.1.const_mul (a : ℂ)).mul hdg)).div_const _
  · simp only [thetaBracket, hf.2, hg.2, thetaPiece_deriv_shift, pow_add, div_eq_mul_inv]
    ring

end FormalNeighborhoods
