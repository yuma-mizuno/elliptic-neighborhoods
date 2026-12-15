module

public import EllipticNeighborhoods.Completion.Solution
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Dependence on the initial coefficients. A finite sum of separated terms
allows primitives to be taken on the parameter side alone. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter
open scoped Topology

variable {d : Data}

def HasVariation (f : Walls d → ℂ) : Prop :=
  ∀ h, ∃ l : Walls d →ₗ[ℂ] ℂ, ∀ (γ : ℂ → Walls d) (ξ : Walls d),
    γ 0 = h → (∀ m k, HasDerivAt (fun t ↦ γ t m k) (ξ m k) 0) →
      HasDerivAt (fun t ↦ f (γ t)) (l ξ) 0

namespace HasVariation

variable {f g : Walls d → ℂ}

theorem const (a : ℂ) : HasVariation (d := d) (fun _ ↦ a) :=
  fun _ ↦ ⟨0, fun _ _ _ _ ↦ hasDerivAt_const _ _⟩

theorem coord (m : ℕ) (k : Fin (d.n * m)) : HasVariation (d := d) (fun h ↦ h m k) := by
  intro h
  let l : Walls d →ₗ[ℂ] ℂ := {
    toFun := fun ξ ↦ ξ m k
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact ⟨l, fun _ _ _ hd ↦ hd m k⟩

theorem add (hf : HasVariation f) (hg : HasVariation g) :
    HasVariation (fun h ↦ f h + g h) := by
  intro h
  obtain ⟨l, hl⟩ := hf h
  obtain ⟨r, hr⟩ := hg h
  exact ⟨l + r, fun γ ξ he hd ↦ (hl γ ξ he hd).add (hr γ ξ he hd)⟩

theorem mul (hf : HasVariation f) (hg : HasVariation g) :
    HasVariation (fun h ↦ f h * g h) := by
  intro h
  obtain ⟨l, hl⟩ := hf h
  obtain ⟨r, hr⟩ := hg h
  refine ⟨g h • l + f h • r, fun γ ξ he hd ↦ ?_⟩
  have H := (hl γ ξ he hd).mul (hr γ ξ he hd)
  simp only [he, mul_comm (l ξ)] at H
  exact H

theorem line (hf : HasVariation f) (h : Walls d) :
    ∃ l : Walls d →ₗ[ℂ] ℂ, ∀ ξ : Walls d, HasDerivAt (fun t : ℂ ↦ f (h + t • ξ)) (l ξ) 0 := by
  obtain ⟨l, hl⟩ := hf h
  refine ⟨l, fun ξ ↦ hl (fun t ↦ h + t • ξ) ξ (by simp) ?_⟩
  intro m k
  have H := ((hasDerivAt_id' (0 : ℂ)).mul_const (ξ m k)).const_add (h m k)
  rw [one_mul] at H
  exact H

end HasVariation

/-- Finite sums of products of a function of initial data and a regular function of u. -/
inductive Separated (d : Data) : (Walls d → ℂ → ℂ) → Prop
  | term {p : Walls d → ℂ} {g : ℂ → ℂ} (hp : HasVariation p) (hg : RegularBelow g) :
      Separated d (fun h u ↦ p h * g u)
  | add {f g} (hf : Separated d f) (hg : Separated d g) :
      Separated d (fun h u ↦ f h u + g h u)

namespace Separated

variable {f g : Walls d → ℂ → ℂ}

theorem left {p : Walls d → ℂ} (hp : HasVariation p) : Separated d (fun h _ ↦ p h) := by
  simpa only [mul_one] using term hp (RegularBelow.const 1)

theorem right {p : ℂ → ℂ} (hp : RegularBelow p) : Separated d (fun _ u ↦ p u) := by
  simpa only [one_mul] using term (HasVariation.const (d := d) 1) hp

theorem mul (hf : Separated d f) (hg : Separated d g) :
    Separated d (fun h u ↦ f h u * g h u) := by
  induction hf with
  | @term p a hp ha =>
    induction hg with
    | @term q b hq hb =>
      simpa only [mul_mul_mul_comm (p _) (q _)] using term (hp.mul hq) (ha.mul hb)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Walls d → ℂ → ℂ}
    (h : ∀ i ∈ s, Separated d (F i)) : Separated d (fun a z ↦ ∑ i ∈ s, F i a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using right (d := d) (RegularBelow.const 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem variation (hf : Separated d f) (u : ℂ) : HasVariation (fun h ↦ f h u) := by
  induction hf with
  | term hp _ => exact hp.mul (HasVariation.const _)
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem primitive (hf : Separated d f) :
    ∃ G : Walls d → ℂ → ℂ, Separated d G ∧ ∀ h,
      Tendsto (G h) (comap Complex.im atBot) (𝓝 0) ∧
      ∀ u : ℂ, u.im < 0 → HasDerivAt (G h) (f h u / (halfPeriod d u * rootPeriod d u)) u := by
  induction hf with
  | @term p g hp hg =>
    have hd (u : ℂ) (hu : u.im < 0) : DifferentiableAt ℂ
        (fun z ↦ g z / (halfPeriod d z * rootPeriod d z)) u := by
      have hy : DifferentiableAt ℂ (halfPeriod d) u := by unfold halfPeriod; fun_prop
      have hlog := hy.clog (Or.inl (halfPeriod_pos d hu))
      exact (hg.diff u hu).div (hy.mul (hlog.div_const 2).cexp)
        (mul_ne_zero (halfPeriod_ne_zero d hu) (Complex.exp_ne_zero _))
    obtain ⟨P, hP, hlim⟩ := primitiveAtMinusIInfinity hd (halfPeriod_decay d hg) 0
    refine ⟨fun h u ↦ p h * P u,
      term hp (RegularBelow.of_limit _ (fun u hu ↦ (hP u hu).differentiableAt) hlim),
      fun h ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · simpa only [mul_zero] using hlim.const_mul (p h)
    · rw [mul_div_assoc]
      exact (hP u hu).const_mul _
  | add _ _ hf hg =>
    obtain ⟨F, hF, pF⟩ := hf
    obtain ⟨G, hG, pG⟩ := hg
    refine ⟨_, hF.add hG, fun h ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · simpa only [add_zero] using (pF h).1.add (pG h).1
    · rw [add_div]
      exact ((pF h).2 u hu).add ((pG h).2 u hu)

end Separated

private theorem separated_numerator {m : ℕ}
    (hH : ∀ a < m, ∀ j, Separated d (fun h u ↦ completion h u a j)) (k : Fin (d.n * m)) :
    Separated d (fun h ↦ anomalyNumerator d (completion h) m k) := by
  unfold anomalyNumerator
  refine (Separated.right (RegularBelow.const _)).mul (Separated.sum _ fun a _ ↦ ?_)
  dsimp only
  refine (Separated.right (RegularBelow.const _)).mul (Separated.sum _ fun i _ ↦
    Separated.sum _ fun j _ ↦ ?_)
  have ha : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ by
    have hi := Nat.zero_lt_of_lt i.isLt
    rw [h, Nat.mul_zero] at hi
    omega
  exact ((Separated.right (regular_starMatrix (productFormula d) i j
    (k.cast (by rw [Nat.add_sub_of_le a.isLt.le])))).mul (hH _ a.isLt i)).mul (hH _ (by omega) j)

private theorem regular_indicator : RegularBelow (fun u : ℂ ↦ if u.im < 0 then 1 else 0) := by
  refine RegularBelow.of_limit 1 (fun u hu ↦ ?_) ?_
  · apply (differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hu)] with z hz
    exact ite_eq_left hz
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_comap.eventually (eventually_lt_atBot (0 : ℝ))] with z hz
    exact (ite_eq_left hz).symm

theorem separated_completion (m : ℕ) (k : Fin (d.n * m)) :
    Separated d (fun h u ↦ completion h u m k) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨G, hG, pG⟩ := (separated_numerator ih k).primitive
    have e : (fun (h : Walls d) u ↦ completion h u m k) =
        fun h u ↦ (G h u + h m k) * (if u.im < 0 then 1 else 0) := by
      funext h u
      split
      next hu =>
        have e := sub_eq_of_same_deriv ((completion_spec h).initial m k) (pG h).1
          (fun z hz ↦ ⟨_, (completion_spec h).equation m k z hz, by
            rw [anomaly_eq_div (productFormula d) (completion h) m k hz]
            exact (pG h).2 z hz⟩) u hu
        rw [sub_zero] at e
        rw [mul_one, add_comm]
        exact sub_eq_iff_eq_add.mp e
      next hu =>
        rw [(completion_spec h).outside u (not_lt.mp hu), mul_zero]
        rfl
    rw [e]
    exact (hG.add (Separated.left (HasVariation.coord m k))).mul (Separated.right regular_indicator)

/-- A single complex linear map simultaneously represents all directional
derivatives. Its diagonal blocks are identities and it preserves the filtration. -/
theorem completion_variation (h : Walls d) (u : ℂ) (hu : u.im < 0) :
    ∃ J : Walls d →ₗ[ℂ] Walls d,
      (∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ completion (h + t • ξ) u m k) (J ξ m k) 0) ∧
      ∀ (ξ : Walls d) (m : ℕ), (∀ a < m, ξ a = 0) → J ξ m = ξ m := by
  choose L hL using fun m k ↦ ((separated_completion m k).variation u).line h
  let J : Walls d →ₗ[ℂ] Walls d := {
    toFun := fun ξ m k ↦ L m k ξ
    map_add' := fun x y ↦ funext fun m ↦ funext fun k ↦ map_add (L m k) x y
    map_smul' := fun c x ↦ funext fun m ↦ funext fun k ↦ map_smul (L m k) c x }
  refine ⟨J, fun ξ m k ↦ hL m k ξ, fun ξ m low ↦ ?_⟩
  funext k
  have he : (fun t : ℂ ↦ completion (h + t • ξ) u m k) =
      fun t : ℂ ↦ completion h u m k + t * ξ m k := by
    funext t
    have e := (completion_spec (h + t • ξ)).sub_eq (completion_spec h)
      (m := m) (fun a ha ↦ by simp [low a ha]) k u hu
    change _ = h m k + t * ξ m k - h m k at e
    rw [add_sub_cancel_left] at e
    rw [add_comm (completion h u m k)]
    exact sub_eq_iff_eq_add.mp e
  have ht := ((hasDerivAt_id' (0 : ℂ)).mul_const (ξ m k)).const_add (completion h u m k)
  rw [one_mul] at ht
  apply (hL m k ξ).unique
  rw [he]
  exact ht

end EllipticNeighborhoods
