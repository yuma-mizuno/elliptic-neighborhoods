module

public import EllipticNeighborhoods.Geometry.Transition

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


/-- Partial horizontal coordinate on the cylinder. At order zero the
coordinate changes by an integer, at positive orders it glues. -/
structure BaseLift (S : Surface d) (Z : Patch S → Series) (m : ℕ) : Prop where
  analytic : ∀ i, ∀ z ∈ i.U, Z i ∈ coeffsAnalytic z
  zero : ∀ i, ∀ z ∈ i.U, coeff 0 (Z i) z = z
  glue : ∀ i j (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U →
    AgreeBelow z m (i.transfer j (Z j)) (Z i + C (fun _ : ℂ ↦ (a : ℂ)))

namespace BaseLift

theorem initial (S : Surface d) : BaseLift S (fun _ ↦ base) 1 where
  analytic _ _ _ := coordinate.property
  zero _ z _ := by simp [base]
  glue i j a z hi hj := by
    intro k hk
    obtain rfl : k = 0 := by omega
    change coeff 0 (pull (i.transZ j) (i.transT j) base) z = _
    rw [pull_base_eq, (Overlap.int i j a hi hj).Z0]
    simp [base]

variable {Z : Patch S → Series} (h : BaseLift S Z m)
include h in
theorem near (i j : Patch S) (a : ℤ) (hi : z ∈ i.U) (hj : z + a ∈ j.U) :
    ∀ k < m, coeff k (i.transfer j (Z j)) =ᶠ[𝓝 z] coeff k (Z i + C (fun _ : ℂ ↦ (a : ℂ))) := by
  intro k hk
  filter_upwards [i.U.isOpen.mem_nhds hi,
    (continuousAt_id.add continuousAt_const).eventually (j.U.isOpen.eventually_mem hj)]
    with w hw hw' using h.glue i j a w hw hw' k hk

def error (g : BoundaryGerm d) (Z : g.Chart → Series) (m : ℕ)
    (i j : g.Chart) (_a : ℤ) (z : ℂ) : ℂ :=
  (coeff m (Z i) z - coeff m (i.transfer j (Z j)) z) * conormal g i z ^ m

theorem split_error {Z : g.Chart → Series} (h : BaseLift g.S Z m) (hm : 0 < m) :
    ∃ B : g.Chart → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (B i) i.U) ∧
      ∀ i j (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U →
        error g Z m i j a z - B i z + B j (z+a) = 0 := by
  apply Cylinder.split
  · intro i j a z hi hj
    have e := Overlap.int i j a hi hj
    exact (((h.analytic i z hi m).sub ((e.transfer (h.analytic j _ hj)) m)).mul
      ((conormal_analytic g i z hi).pow m)).differentiableAt
  · intro i j k a b z hi hj hk
    have e := Overlap.int i j a hi hj
    have e' := Overlap.int j k b hj hk
    have hlead := e.leading_shift hm (e'.transfer (h.analytic k _ hk)) (h.analytic j _ hj)
      b (h.near j k b hj hk)
    rw [e.composition e' (h.analytic k _ hk) m] at hlead
    unfold error
    rw [← change_jac_int g i j a hi hj, mul_pow]
    linear_combination conormal g i z ^ m * hlead

def adjust (g : BoundaryGerm d) (Z : g.Chart → Series) (m : ℕ) (B : g.Chart → ℂ → ℂ)
    (i : g.Chart) : Series :=
  Z i - PowerSeries.monomial m (fun w ↦ B i w / conormal g i w ^ m)

theorem adjust_below (g : BoundaryGerm d) (Z : g.Chart → Series) (m : ℕ)
    (B : g.Chart → ℂ → ℂ) (i : g.Chart) : EqBelow m (adjust g Z m B i) (Z i) := by
  intro k hk
  simp [adjust, coeff_monomial, hk.ne]

theorem adjust_at (g : BoundaryGerm d) (Z : g.Chart → Series) (m : ℕ)
    (B : g.Chart → ℂ → ℂ) (i : g.Chart) (z : ℂ) :
    coeff m (adjust g Z m B i) z = coeff m (Z i) z - B i z / conormal g i z ^ m := by
  simp [adjust]

theorem adjust_analytic {Z : g.Chart → Series} (h : BaseLift g.S Z m)
    {B : g.Chart → ℂ → ℂ} (hb : ∀ i, AnalyticOnNhd ℂ (B i) i.U) (i : g.Chart) (hz : z ∈ i.U) :
    adjust g Z m B i ∈ coeffsAnalytic z := by
  intro k
  rw [adjust, map_sub, coeff_monomial]
  apply (h.analytic i z hz k).sub
  split
  · exact (hb i z hz).div ((conormal_analytic g i z hz).pow m) (pow_ne_zero _ (conormal_ne g i hz))
  · exact analyticAt_const


theorem adjust_glue {Z : g.Chart → Series} (h : BaseLift g.S Z m) (hm : 0 < m)
    {B : g.Chart → ℂ → ℂ} (hb : ∀ i, AnalyticOnNhd ℂ (B i) i.U)
    (he : ∀ i j (a : ℤ) z, z ∈ i.U → z + (a : ℂ) ∈ j.U →
        error g Z m i j a z - B i z + B j (z+a) = 0) :
    BaseLift g.S (adjust g Z m B) (m+1) := by
  refine ⟨fun i _ hz ↦ h.adjust_analytic hb i hz, ?_, ?_⟩
  · intro i w hw
    rw [adjust_below _ _ _ _ _ 0 hm, h.zero i w hw]
  intro i j a w hi hj k hk
  have e := Overlap.int i j a hi hj
  have hn (l) (hl : l < m) :
      coeff l (adjust g Z m B j) =ᶠ[𝓝 (w+a)] coeff l (Z j) := by
    rw [adjust_below _ _ _ _ _ l hl]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | eq
  · rw [e.transfer_below hn _ hl, h.glue i j a w hi hj _ hl, map_add, map_add,
      adjust_below _ _ _ _ _ _ hl]
  · subst k
    have hh := e.leading (h.adjust_analytic hb j hj) (h.analytic j _ hj) hn
    rw [adjust_at] at hh
    rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero, adjust_at]
    have h₀ := pow_ne_zero m (conormal_ne g i hi)
    have h₁ := pow_ne_zero m (conormal_ne g j hj)
    have hc : jac (change i j) (w,0) ^ m * conormal g i w ^ m = conormal g j (w+a) ^ m :=
      (mul_pow _ _ m).symm.trans (congrArg (· ^ m) (change_jac_int g i j a hi hj))
    have he' := he i j a w hi hj
    unfold error at he'
    apply mul_right_cancel₀ h₀
    rw [sub_mul, div_mul_cancel₀ _ h₀]
    have hd := congrArg (· * conormal g i w ^ m) hh
    rw [mul_assoc, hc, sub_right_comm, sub_self, zero_sub, neg_mul,
      div_mul_cancel₀ _ h₁] at hd
    linear_combination hd - he'

theorem lift_next {Z : g.Chart → Series} (h : BaseLift g.S Z m) (hm : 0 < m) :
    ∃ Z' : g.Chart → Series, BaseLift g.S Z' (m+1) ∧ ∀ i, EqBelow m (Z' i) (Z i) := by
  obtain ⟨B,hb,he⟩ := h.split_error hm
  exact ⟨_, h.adjust_glue hm hb he, adjust_below g Z m B⟩

theorem correct_periodic {Z : g.Chart → Series} (h : BaseLift g.S Z (m+1)) (hm : 0 < m)
    {K : ℂ → ℂ} (hK : Differentiable ℂ K) (hp : Function.Periodic K 1) :
    BaseLift g.S (adjust g Z m (fun _ ↦ K)) (m+1) := by
  have h' : BaseLift g.S Z m :=
    ⟨h.analytic, h.zero, fun i j a w hi hj ↦ (h.glue i j a w hi hj).mono (Nat.le_succ m)⟩
  apply h'.adjust_glue hm (fun i _ _ ↦ hK.analyticAt _)
  intro i j a w hi hj
  have e := h.glue i j a w hi hj m (Nat.lt_succ_self _)
  rw [map_add, coeff_C, ite_eq_right hm.ne', add_zero] at e
  have hp' : K (w+a) = K w := by simpa using hp.int_mul a w
  simp [error, e, hp']

end BaseLift
end EllipticNeighborhoods
