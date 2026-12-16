module

import FormalNeighborhoods.Analysis.QParam
public import FormalNeighborhoods.DegreeNine.Completion.Basic
public import FormalNeighborhoods.DegreeNine.Fourier.Defs
import FormalNeighborhoods.DegreeNine.Theta.Unary
import FormalNeighborhoods.Completion.Walls

/-!
# Translation of the reduced theta kernel and the Fourier untwisting
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open Filter
open scoped Topology ComplexConjugate

local notation "e" => Function.Periodic.qParam 1

private theorem conj_e_rat (q : ℚ) : conj (e (q : ℂ)) = e (-(q : ℂ)) := by
  have htwo : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two]; simp
  simp [Function.Periodic.qParam, ← Complex.exp_conj, htwo]

private def modePhase (m : ℕ) (l : ℤ) : ℂ :=
  (l : ℂ)^2 / (2 * m) - (l : ℂ) / 2

private theorem modePhase_modEq {m : ℕ} (i : Fin m) (l : ℤ) (hl : l ≡ i.val [ZMOD m]) :
    ∃ n : ℤ, modePhase m l = (phase m i.val : ℂ) + n := by
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hl.symm
  obtain ⟨j, hj⟩ := Int.even_mul_pred_self r
  refine ⟨(i.val : ℤ) * r + m * j, ?_⟩
  have hl' : l = i.val + (m : ℤ) * r := by omega
  have hC : (r : ℂ) * (r - 1) = j + j := by exact_mod_cast hj
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  rw [hl']
  simp only [modePhase, phase, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  push_cast
  field_simp
  linear_combination (m : ℂ) ^ 2 * hC

private theorem kernel_translate (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    kernel (τ+1) i j k =
      e ((phase a i.val + phase b j.val - phase (a+b) k.val : ℚ) : ℂ) * kernel τ i j k := by
  have hτ' : 0 < (τ + 1).im := by simpa using hτ
  refine (unary_theta (τ+1) hτ' i j k).unique
    (((unary_theta τ hτ i j k).mul_left _).congr_fun fun l ↦ ?_)
  split_ifs with h
  · have ⟨p, hp⟩ := modePhase_modEq i _ h.1
    have ⟨q, hq⟩ := modePhase_modEq j _ h.2
    let c : ℂ := (((a : ℂ) + b) * l - a * (k.val : ℂ))^2 / (2 * a * b * ((a : ℂ) + b))
    have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.pos.ne'
    have hab : (a : ℂ) + b ≠ 0 := by
      rw [← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr k.pos.ne'
    have hmode : c = modePhase a l + modePhase b ((k.val : ℤ) - l) - (phase (a+b) k.val : ℂ) := by
      simp [c, modePhase, phase]
      field_simp
      ring
    have hphase : e c = e ((phase a i.val + phase b j.val - phase (a+b) k.val : ℚ) : ℂ) := by
      rw [hmode, hp, hq]
      have he :
          (phase a i.val : ℂ) + p + ((phase b j.val : ℂ) + q) - (phase (a+b) k.val : ℂ) =
            ((phase a i.val + phase b j.val - phase (a+b) k.val : ℚ) : ℂ) + ((p+q : ℤ) : ℂ) := by
        push_cast
        ring
      rw [he, Function.Periodic.qParam_one_add, Function.Periodic.qParam_one_intCast, mul_one]
    simp only [mul_div_assoc]
    change e ((τ+1) * c) = e (_ : ℂ) * e (τ * c)
    rw [add_mul, one_mul, Function.Periodic.qParam_one_add, hphase, mul_comm]
  · simp

/-- The theta tensor pairing intertwines the translation matrices at its two input levels and
its output level. -/
theorem pair_translate (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ} (x : Vec a) (y : Vec b) :
    pair (τ+1) (T x) (T y) = T (pair τ x y) := by
  funext k
  simp only [T, pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kernel_translate τ hτ, map_mul, conj_e_rat]
  have he :
      e (-((phase a i.val + phase b j.val - phase (a+b) k.val : ℚ) : ℂ)) *
        e (phase a i.val : ℂ) * e (phase b j.val : ℂ) = e (phase (a+b) k.val : ℂ) := by
    rw [← Function.Periodic.qParam_one_add, ← Function.Periodic.qParam_one_add]
    congr 1
    push_cast
    ring
  rw [← he]
  ac_rfl

theorem g_translate_of_completion {m : ℕ} (h : IsCompletion completed)
    (translate : ∀ τ u : ℂ, 0 < τ.im → u.im < 0 →
      completed (τ+1) (u+1) m = T (completed τ u m)) (τ : ℂ) (hτ : 0 < τ.im) :
    g (τ+1) m = T (g τ m) := by
  funext k
  have := FormalNeighborhoods.im_atBot_neBot
  have hτ' : 0 < (τ + 1).im := by simpa using hτ
  have hShift : Tendsto (fun u : ℂ ↦ u + 1) (comap Complex.im atBot) (comap Complex.im atBot) := by
    apply tendsto_comap_iff.mpr
    simpa [Function.comp_def] using (tendsto_comap : Tendsto Complex.im (comap Complex.im atBot) atBot)
  have hL := (h.pointwise_limit hτ' m k).comp hShift
  have hR := (h.pointwise_limit hτ m k).const_mul (e (phase m k.val : ℂ))
  have he : (fun u ↦ completed (τ+1) (u+1) m k) =ᶠ[comap Complex.im atBot]
      fun u ↦ e (phase m k.val : ℂ) * completed τ u m k := by
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with u hu
    exact congrFun (translate τ u hτ hu) k
  exact tendsto_nhds_unique (hL.congr' he) hR

theorem periodic_untwist_of_g_translate {m : ℕ} (k : Fin m)
    (translate : ∀ τ : ℂ, 0 < τ.im → g (τ+1) m = T (g τ m)) :
    Function.Periodic (untwist k ∘ UpperHalfPlane.ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex (h := 1)
  intro τ
  simp only [untwist, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm 1 (τ : ℂ)]
  rw [translate τ τ.im_pos]
  simp only [T, mul_add, mul_one, Function.Periodic.qParam_one_add, mul_assoc]
  have he : e (-(phase m k.val : ℂ)) * e (phase m k.val : ℂ) = 1 := by
    rw [← Function.Periodic.qParam_one_add, neg_add_cancel]
    simp [Function.Periodic.qParam]
  rw [← mul_assoc (e (-(phase m k.val : ℂ))), he, one_mul]

/-- The shadow pairing intertwines translation, with the phase of the output component. -/
theorem shadow_translate {a b : ℕ} (τ : ℂ) (hτ : 0 < τ.im)
    (x : Vec a) (y : Vec b) (k : Fin (a+b)) :
    pair (τ+1) (T x) (T y) k =
      Function.Periodic.qParam 1 (phase (a+b) k.val) * pair τ x y k :=
  congrFun (pair_translate τ hτ x y) k

end DegreeNine
