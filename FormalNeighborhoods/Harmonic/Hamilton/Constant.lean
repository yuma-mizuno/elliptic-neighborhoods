module

public import FormalNeighborhoods.Harmonic.Hamilton.Stability
public import FormalNeighborhoods.Harmonic.Hamilton.Rectangle
public import FormalNeighborhoods.Harmonic.Formal.Raising
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Transport of constant Hamiltonians and a commuting family on one wall. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff

theorem HamiltonPath.ext {A B : HamiltonPath} (h : ∀ t, A.field t = B.field t) : A = B := by
  cases A
  cases B
  congr
  exact funext h

/-- The Hamiltonian path obtained by holding one formal Hamiltonian constant in time. -/
def constPath (H : entireSeries) (hH : JetEq 1 H.val 0) : HamiltonPath where
  field _ := H.val
  entire _ := H.property
  positive _ := (hH 0 (by decide)).trans (map_zero _)
  continuous m := (show Continuous (coeff m H.val) from
    continuous_iff_continuousAt.mpr fun z ↦ (H.property m z).continuousAt).comp continuous_snd

namespace ConstantFlow

variable (H F : entireSeries)

/-- The iterates of the fixed Hamiltonian derivation acting on the initial series. -/
def iter (k : ℕ) := (poissonBracket H)^[k] F

theorem iter_succ (k : ℕ) : iter H F (k+1) = poissonBracket H (iter H F k) :=
  Function.iterate_succ_apply' _ _ _

theorem iter_val (k : ℕ) : (iter H F k).val = (bracket H.val)^[k] F.val := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ,poissonBracket_apply,ih,Function.iterate_succ_apply']

/-- The finite exponential of the constant Hamiltonian derivation through a specified number of
iterates. -/
def approx (n : ℕ) (t : ℝ) : entireSeries :=
  ∑ k ∈ Finset.range n, ((t : ℂ)^k / k.factorial) • iter H F k

/-- The coefficientwise exponential solution for the constant Hamiltonian path. -/
def sol (t : ℝ) : Series := PowerSeries.mk fun j ↦ coeff j (approx H F (j+1) t).val

theorem coe_sum (s : Finset ℕ) (f : ℕ → entireSeries) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val :=
  map_sum entireSeries.val f s

theorem coeff_approx (n j : ℕ) (t : ℝ) (z : ℂ) :
    coeff j (approx H F n t).val z =
      ∑ k ∈ Finset.range n, ((t : ℂ)^k / k.factorial) * coeff j (iter H F k).val z := by
  simp only [approx, coe_sum,Subalgebra.coe_smul,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul]
  rfl

theorem approx_eqBelow (hH : JetEq 1 H.val 0) (n : ℕ) (t : ℝ) :
    JetEq n (sol H F t) (approx H F n t).val := by
  intro j hj
  funext z
  rw [sol,coeff_mk,coeff_approx,coeff_approx]
  apply Finset.sum_subset (Finset.range_mono hj)
  intro k _ h
  have hk : j < k := by rw [Finset.mem_range] at h; omega
  rw [iter_val,bracket_iterate_order hH (show JetEq 0 F.val 0 from fun _ h ↦ False.elim
    (Nat.not_lt_zero _ h)) k j (by omega),map_zero,Pi.zero_apply,mul_zero]

theorem deriv_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)^(k+1) / (k+1).factorial) ((t : ℂ)^k / k.factorial) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  convert ((hd.fun_pow (k+1)).div_const ((k+1).factorial : ℂ)) using 1
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have h : ((k+1 : ℕ) : ℂ) ≠ 0 := by positivity
  field_simp

theorem solution (hH : JetEq 1 H.val 0) :
    SolvesTransport (constPath H hH) 0 F.val (sol H F) := by
  constructor
  · ext m z
    rw [sol, coeff_mk, coeff_approx,Finset.sum_range_succ']
    simp [iter]
  · intro j t z
    have e := (JetEq.refl H.val).bracket (approx_eqBelow H F hH (j+1) t) j (by omega)
    change HasDerivAt _ (coeff j (bracket H.val (sol H F t)) z) t
    rw [e, ← poissonBracket_apply]
    have hsol (r : ℝ) : coeff j (sol H F r) z = coeff j (approx H F (j+1+1) r).val z :=
      congrFun (approx_eqBelow H F hH _ r j (by omega)) z
    simp_rw [hsol,coeff_approx]
    simp only [Finset.sum_range_succ' _ (j+1)]
    have hd := HasDerivAt.fun_sum (u := Finset.range (j+1))
      (fun k _ ↦ (deriv_pow k t).mul_const (coeff j (iter H F (k+1)).val z))
    simp only [pow_zero]
    convert hd.add_const (1 / (0 : ℕ).factorial * coeff j (iter H F 0).val z) using 1
    simp only [approx, map_sum, map_smul,coe_sum,Subalgebra.coe_smul,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [iter_succ, Algebra.smul_def,PowerSeries.algebraMap_apply,coeff_C_mul]
    rfl

end ConstantFlow

theorem transport_constant (H : entireSeries) (hH : JetEq 1 H.val 0) (F : entireSeries) :
    (transport (constPath H hH) 0 1 F).val = hamiltonFlow H.val F.val := by
  rw [show (transport (constPath H hH) 0 1 F).val = _ from
    congrFun (transport_unique (transport_solves _ _ _) (ConstantFlow.solution H F hH)) 1]
  ext j z
  simp only [ConstantFlow.sol,hamiltonFlow,coeff_mk,ConstantFlow.coeff_approx,ConstantFlow.iter_val,
    Complex.ofReal_one,one_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end FormalNeighborhoods
