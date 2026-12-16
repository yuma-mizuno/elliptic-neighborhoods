module

public import FormalNeighborhoods.Completion.Solution
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Weighted polynomial dependence on initial data

Each homogeneous polynomial is paired with a regular function of the lower period.
Integration acts on the latter, leaving the polynomial and its weight unchanged.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open Filter MvPolynomial
open scoped Topology

variable {I : Type} {w : I → ℕ} {m n : ℕ} {d : Data}

/-- Finite sums of weighted polynomials times functions regular below the real axis. -/
inductive PolynomialFamily (w : I → ℕ) (m : ℕ) : ((I → ℂ) → ℂ → ℂ) → Prop
  | term {p : MvPolynomial I ℂ} {g : ℂ → ℂ}
      (hp : IsWeightedHomogeneous w p m) (hg : RegularBelow g) :
      PolynomialFamily w m (fun x u ↦ eval x p * g u)
  | add {f g} (hf : PolynomialFamily w m f) (hg : PolynomialFamily w m g) :
      PolynomialFamily w m (fun x u ↦ f x u + g x u)

namespace PolynomialFamily
variable {f g : (I → ℂ) → ℂ → ℂ}

theorem specialize (hf : PolynomialFamily w m f) (u : ℂ) :
    ∃ p : MvPolynomial I ℂ, IsWeightedHomogeneous w p m ∧ ∀ x, f x u = eval x p := by
  induction hf with
  | @term p g hp _ =>
    exact ⟨_, hp.C_mul (g u), fun x ↦ by simp [mul_comm]⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨p,hp,ep⟩ := h₁
    obtain ⟨q,hq,eq⟩ := h₂
    exact ⟨_, hp.add hq, fun x ↦ by simp only [map_add, ep, eq]⟩

theorem mul (hf : PolynomialFamily w m f) (hg : PolynomialFamily w n g) :
    PolynomialFamily w (m+n) (fun x u ↦ f x u * g x u) := by
  induction hf with
  | @term p a hp ha =>
    induction hg with
    | @term q b hq hb =>
      simpa only [map_mul, mul_mul_mul_comm (eval _ p) (eval _ q)] using
        term (hp.mul hq) (ha.mul hb)
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂

theorem regular_mul {r : ℂ → ℂ} (hr : RegularBelow r) (hf : PolynomialFamily w m f) :
    PolynomialFamily w m (fun x u ↦ r u * f x u) := by
  simpa only [map_one, one_mul, zero_add] using
    (term (isWeightedHomogeneous_one ℂ w) hr).mul hf

theorem sum {ι : Type} (s : Finset ι) {F : ι → (I → ℂ) → ℂ → ℂ}
    (h : ∀ i ∈ s, PolynomialFamily w m (F i)) :
    PolynomialFamily w m (fun x u ↦ ∑ i ∈ s, F i x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using term (isWeightedHomogeneous_zero ℂ w m) (RegularBelow.const 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

theorem primitive (d : Data) (hf : PolynomialFamily w m f) :
    ∃ G : (I → ℂ) → ℂ → ℂ, PolynomialFamily w m G ∧ ∀ h,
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
    refine ⟨fun h u ↦ eval h p * P u,
      term hp (RegularBelow.of_limit _ (fun u hu ↦ (hP u hu).differentiableAt) hlim),
      fun h ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · simpa only [mul_zero] using hlim.const_mul (eval h p)
    · rw [mul_div_assoc]
      exact (hP u hu).const_mul _
  | add _ _ hf hg =>
    obtain ⟨F, hF, pF⟩ := hf
    obtain ⟨G, hG, pG⟩ := hg
    refine ⟨_, hF.add hG, fun h ↦ ⟨?_, fun u hu ↦ ?_⟩⟩
    · simpa only [add_zero] using (pF h).1.add (pG h).1
    · rw [add_div]
      exact ((pF h).2 u hu).add ((pG h).2 u hu)

end PolynomialFamily

/-- A scalar function of a family of walls of a prescribed weight. -/
def HasWeight (w : I → ℕ) (m : ℕ) (f : (I → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial I ℂ, IsWeightedHomogeneous w p m ∧ ∀ x, f x = eval x p

private theorem numerator_family (H : (I → ℂ) → ℂ → Walls d)
    (low : ∀ a < m, ∀ j, PolynomialFamily w a (fun x u ↦ H x u a j))
    (k : Fin (d.n * m)) : PolynomialFamily w m (fun x ↦ anomalyNumerator d (H x) m k) := by
  unfold anomalyNumerator
  refine PolynomialFamily.regular_mul (RegularBelow.const _) (.sum _ fun a _ ↦ ?_)
  dsimp only
  refine PolynomialFamily.regular_mul (RegularBelow.const _) (.sum _ fun i _ ↦
    .sum _ fun j _ ↦ ?_)
  have ha : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ by
    have hi := Nat.zero_lt_of_lt i.isLt
    rw [h, Nat.mul_zero] at hi
    omega
  have r := regular_starMatrix (productFormula d) i j (k.cast (by rw [Nat.add_sub_of_le a.isLt.le]))
  have h := (PolynomialFamily.regular_mul r (low _ a.isLt i)).mul (low _ (by omega) j)
  simpa only [Nat.add_sub_of_le a.isLt.le] using h

theorem completion_correction (h : (I → ℂ) → Walls d)
    (low : ∀ a < m, ∀ j, HasWeight w a (fun x ↦ h x a j)) (k : Fin (d.n*m)) :
    PolynomialFamily w m (fun x u ↦ completion (h x) u m k -
      h x m k * (if u.im < 0 then 1 else 0)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have prev (a : ℕ) (ha : a < m) (j : Fin (d.n*a)) :
        PolynomialFamily w a (fun x u ↦ completion (h x) u a j) := by
      obtain ⟨p,hp,ep⟩ := low a ha j
      have hh := (ih a ha (fun b hb ↦ low b (hb.trans ha)) j).add
        (PolynomialFamily.term hp RegularBelow.indicator_one)
      simp only [← ep, sub_add_cancel] at hh
      exact hh
    obtain ⟨G, hG, pG⟩ := (numerator_family (fun x ↦ completion (h x)) prev k).primitive d
    have e : (fun x u ↦ completion (h x) u m k - h x m k * (if u.im < 0 then 1 else 0)) =
        fun x u ↦ (if u.im < 0 then 1 else 0) * G x u := by
      funext x u
      split
      next hu =>
        have he := sub_eq_of_same_deriv ((completion_spec (h x)).initial m k) (pG x).1
          (fun z hz ↦ ⟨_, (completion_spec (h x)).equation m k z hz, by
            rw [anomaly_eq_div (productFormula d) (completion (h x)) m k hz]
            exact (pG x).2 z hz⟩) u hu
        rw [mul_one, one_mul]
        rw [sub_zero] at he
        exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))
      next hu =>
        rw [(completion_spec (h x)).outside u (not_lt.mp hu), mul_zero, zero_mul, sub_zero]
        rfl
    rw [e]
    exact PolynomialFamily.regular_mul RegularBelow.indicator_one hG

end FormalNeighborhoods
