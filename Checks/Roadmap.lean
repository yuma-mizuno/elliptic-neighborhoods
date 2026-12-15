module

import EllipticNeighborhoods
import Solution

/-! Small checks of the order conventions, wall orientation and final signatures. -/

example : Challenge.HarmonicCoordinatesTheorem := Challenge.harmonicCoordinates_full
example : Challenge.ProjectionComparisonTheorem := Challenge.harmonicProjection_full

open EllipticNeighborhoods PowerSeries

-- A normal coordinate can agree through degree m while its quotient by X
-- differs in degree m. This includes m = 0.
example (m : ℕ) :
    EqBelow (m+1) (X + X^(m+1) : Series) X ∧
    ¬ EqBelow (m+1) (Series.tail (X + X^(m+1))) (Series.tail X) := by
  constructor
  · intro j hj
    rw [map_add,coeff_X_pow,ite_eq_right (by omega),add_zero]
  · intro he
    have e := he m (by omega)
    rw [Series.coeff_tail,Series.coeff_tail,map_add,coeff_X_pow,ite_eq_left rfl] at e
    simp at e

-- A nonconstant coefficient, with both a base displacement and a normal unit.
example (Z U : Series) :
    Series.pull Z (X * U) (Series.base * X) = Z * (X * U) := by
  have h : coeff 0 (X * U) = 0 := by simp
  have e := pull_pow_X Z _ h 1
  rw [pow_one,pow_one] at e
  rw [pull_mul_entire _ _ h entire_base entire_X,Series.pull_base_eq,e]

-- The commutator detects the order of the two slopes. Equal slopes commute
-- even when the two modes have different heights.
example : bracket (wallMonomial 1 1) (wallMonomial 0 1) = wallMonomial 1 2 := by
  rw [bracket_monomial]
  norm_num [show (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 from map_one C]

example : bracket (wallMonomial 1 1) (wallMonomial 2 2) = 0 := by
  rw [bracket_monomial]
  norm_num [show (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 from map_zero C]

-- Two centers, with r acting first since its center lies to the left of q's.
example {d : Data} (h : Walls d) {a b : ℝ} {q r : ℚ} {m : ℕ}
    (hi : WallInterval d m a b [q,r]) (F : entireSeries) :
    wallCenter d r < wallCenter d q ∧
    TendsThrough m
      (fun t ↦ transport ((gaussianRectangle d (completion_spec h)).horizontalPath t)
        a b (deckStepAlgHom d F))
      (wallAlgHom h q (wallAlgHom h r (deckStepAlgHom d F))) := by
  refine ⟨wallCenter_lt (by simpa using hi.sorted), ?_⟩
  simpa only [standardStepAlgHom,AlgHom.comp_apply] using
    horizontal_limit_interval (completion_spec h) (horizontalApproximation (completion_spec h)) hi F

-- At slope zero both heights contribute to one and the same wall.
example {d : Data} (h : Walls d) (z : ℂ) :
    coeff 1 (wall h 0) z = h.entry 1 0 ∧ coeff 2 (wall h 0) z = h.entry 2 0 := by
  simp [wall]
-- The first interaction between slopes 1 and 1/2 is in degree three.
example : bracket (wallMonomial 1 1) (wallMonomial 1 2) = wallMonomial 2 3 := by
  rw [bracket_monomial]
  norm_num [show (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 from map_one C]

example (d : Data) (hn : d.n = 1) (μ : ℝ) (hl : 0 < μ) (hr : μ < 1/2) :
    IsSlopeList d μ 2 [1/2,1] := by
  refine ⟨by norm_num, fun s ↦ ?_⟩
  rw [hn]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Nat.cast_one]
  constructor
  · rintro (rfl|rfl)
    · refine ⟨by push_cast; exact hr, by push_cast; linarith, 2, by decide, le_rfl, 1, ?_⟩
      norm_num
    · refine ⟨by push_cast; linarith, by push_cast; linarith, 1, by decide, by decide, 1, ?_⟩
      norm_num
  · rintro ⟨hs,ht,m,hm,hm',j,hj⟩
    have e : (s : ℝ) * m = (j : ℝ) := by exact_mod_cast hj
    interval_cases m <;> norm_num at e hj
    · have h₁ : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
      have h₂ : j < 2 := by exact_mod_cast (show (j:ℝ) < 2 by linarith)
      rw [show j = 1 by omega] at hj
      right
      simpa using hj
    · have h₁ : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
      have h₂ : j < 3 := by exact_mod_cast (show (j:ℝ) < 3 by linarith)
      interval_cases j <;> norm_num at hj
      · left; linarith
      · right; linarith
