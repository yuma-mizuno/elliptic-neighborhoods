module

public import EllipticNeighborhoods.Geometry.Vertical

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


namespace Series

variable {F G Z W T V ρ σ : Series}

def tail (V : Series) : Series := PowerSeries.mk fun k ↦ coeff (k+1) V

theorem coeff_tail (V : Series) (k : ℕ) : coeff k (tail V) = coeff (k+1) V := coeff_mk _ _

theorem near_tail (hv : coeff 0 V =ᶠ[𝓝 z] 0) : Near z V (X * tail V) := by
  intro k
  cases k with
  | zero => simpa only [show coeff 0 (X * tail V) = 0 by simp] using hv
  | succ k => simp [coeff_tail]

def LogPair (ρ Z V : Series) (z : ℂ) : Prop :=
  coeff 0 V =ᶠ[𝓝 z] 0 ∧ sameAt z (X * jacobian Z V) (V * ρ)

theorem LogPair.defect_tail (h : LogPair ρ Z V z) : sameAt z (defect ρ Z (tail V)) 0 := by
  have he := evaluate_eq_iff.mpr h.2
  have ht := near_tail h.1
  have he' : evaluate z (jacobian Z V) = evaluate z (jacobian Z (X * tail V)) := by
    have e₁ : evaluate z (derivative V) = evaluate z (derivative (X * tail V)) :=
      (Axis.vertical.congr ht).evaluate
    have e₂ : evaluate z (dz V) = evaluate z (dz (X * tail V)) :=
      (Axis.horizontal.congr ht).evaluate
    simp only [jacobian, map_sub, map_mul, e₁, e₂]
  rw [map_mul, he', map_mul, ht.evaluate, map_mul, mul_assoc] at he
  have hx : evaluate z X ≠ 0 := by
    intro e
    have h₁ := congrArg (coeff 1) e
    simp only [coeff_evaluate] at h₁
    simp at h₁
  apply evaluate_eq_iff.mp
  rw [defect, map_sub, map_mul, mul_left_cancel₀ hx he, sub_self, map_zero]

theorem logPair_X (h : sameAt z (defect ρ Z T) 0) : LogPair ρ Z (X*T) z := by
  have e := evaluate_eq_iff.mpr h
  rw [defect, map_sub, map_zero, sub_eq_zero] at e
  refine ⟨by simp, evaluate_eq_iff.mp ?_⟩
  rw [map_mul, e, mul_assoc, map_mul _ X]

theorem LogPair.compose (h : LogPair σ F G (coeff 0 Z z))
    (hZ : Z ∈ coeffsAnalytic z) (hV : V ∈ coeffsAnalytic z) (hv : coeff 0 V =ᶠ[𝓝 z] 0)
    (hne : coeff 1 V z ≠ 0) (hF : F ∈ coeffsAnalytic (coeff 0 Z z))
    (hG : G ∈ coeffsAnalytic (coeff 0 Z z)) (hs : σ ∈ coeffsAnalytic (coeff 0 Z z))
    (hn : Near (coeff 0 Z z) (X * jacobian F G) (G * σ))
    (he : sameAt z (X * pull Z V σ * jacobian Z V) (V * ρ)) :
    LogPair ρ (pull Z V F) (pull Z V G) z := by
  refine ⟨?_, ?_⟩
  · filter_upwards [(hZ 0).continuousAt.eventually h.1] with w hw
    exact (coeff_zero_pull Z V G w).trans hw
  have hv' : coeff 0 V z = 0 := hv.eq_of_nhds
  have hj : jacobian F G ∈ coeffsAnalytic (coeff 0 Z z) := by
    let A := coeffsAnalytic (coeff 0 Z z)
    exact A.sub_mem (A.mul_mem (Axis.vertical.analytic hG) (Axis.horizontal.analytic hF))
      (A.mul_mem (Axis.horizontal.analytic hG) (Axis.vertical.analytic hF))
  have a := hn.pull V
  have hx : (X : Series) ∈ coeffsAnalytic (coeff 0 Z z) := transverse.property
  rw [evaluate_eq_iff.mpr (pull_mul_at hv' hx hj),
    evaluate_eq_iff.mpr (pull_mul_at hv' hG hs), map_mul, map_mul,
    evaluate_eq_iff.mpr (pull_X_at hv')] at a
  have b := evaluate_eq_iff.mpr he
  simp only [map_mul] at b
  have hvn : evaluate z V ≠ 0 := by
    intro e
    exact hne ((coeff_evaluate z V 1).symm.trans (by rw [e, map_zero]))
  apply evaluate_eq_iff.mp
  rw [map_mul, evaluate_eq_iff.mpr (pull_form_comp hZ hV hv hF hG), map_mul, map_mul]
  apply mul_left_cancel₀ hvn
  linear_combination evaluate z X * evaluate z (jacobian Z V) * a + evaluate z (pull Z V G) * b


/-- The horizontal coordinate (up to a translation), log Jacobian and
the first transverse coefficient determine the whole transverse series. -/
theorem vertical_unique_below {a : ℂ}
    (h : ∀ᶠ w in 𝓝 z, LogPair ρ Z V w ∧ LogPair ρ W T w ∧
        coeff 0 ρ w = 1 ∧ coeff 0 (dz Z) w = 1 ∧ coeff 1 V w = coeff 1 T w ∧
        AgreeBelow w m Z (W + C (fun _ : ℂ ↦ a))) :
    AgreeBelow z (m+1) V T := by
  have aux (k : ℕ) (hk : k ≤ m) : ∀ᶠ w in 𝓝 z, AgreeBelow w k (tail V) (tail T) := by
    induction k with
    | zero => exact Eventually.of_forall fun _ _ h₀ ↦ (Nat.not_lt_zero _ h₀).elim
    | succ k ih =>
      have hw := ih (by omega)
      filter_upwards [eventually_eventually_nhds.mpr h,
        eventually_eventually_nhds.mpr hw] with w he hprev
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | eq
      · exact hprev.self_of_nhds l lt
      subst l
      obtain ⟨h₁,h₂,hρ,hz,hv,_⟩ := he.self_of_nhds
      by_cases hk0 : k = 0
      · rw [hk0, coeff_tail, coeff_tail]
        exact hv
      have ha (j) (hj : j < k) : coeff j (tail V) =ᶠ[𝓝 w] coeff j (tail T) :=
        hprev.mono fun _ hy ↦ hy _ hj
      have e := defect_difference hρ hz ha
      have hb (j) (hj : j < k+1) : coeff j Z =ᶠ[𝓝 w] coeff j (W + C (fun _ : ℂ ↦ a)) :=
        he.mono fun _ hy ↦ hy.2.2.2.2.2 _ (hj.trans_le hk)
      have hd : AgreeBelow w (k+1) (dz Z) (dz W) := by
        intro j hj
        have hh := hb j hj
        rw [map_add, coeff_C] at hh
        rw [coeff_dz, coeff_dz, hh.deriv_eq]
        split
        · exact deriv_add_const (f := coeff j W) a
        · rw [add_zero]
      have hl : AgreeBelow w (k+1) (euler Z) (euler W) := by
        intro j hj
        rw [coeff_euler, coeff_euler, Pi.mul_apply, Pi.mul_apply, (hb j hj).eq_of_nhds, map_add, coeff_C]
        split_ifs with hzero
        · simp [hzero]
        · simp
      have hdef : AgreeBelow w (k+1) (defect ρ Z (tail T)) (defect ρ W (tail T)) := by
        rw [defect, defect, jacobian_X, jacobian_X]
        have hr (A : Series) : AgreeBelow w (k+1) A A := fun _ _ ↦ rfl
        exact (((hr _).mul hd).sub ((hr _).mul hl)).sub (hr _)
      rw [h₁.defect_tail, hdef k (Nat.lt_succ_self _), h₂.defect_tail, sub_self] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast hk0))
  intro k hk
  cases k with
  | zero =>
    exact h.self_of_nhds.1.1.eq_of_nhds.trans h.self_of_nhds.2.1.1.eq_of_nhds.symm
  | succ k =>
    rw [← coeff_tail, ← coeff_tail]
    exact (aux m le_rfl).self_of_nhds k (by omega)

end Series
end EllipticNeighborhoods
