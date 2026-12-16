module

public import FormalNeighborhoods.Completion.Weight
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! At height m the dependence on any affine line of initial conditions is
polynomial of degree at most m. Interpolation uses nodes independent of the
period and of the lower half-plane variable. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.Completion
open Filter Polynomial
open scoped Topology
variable {d : Data} {m n : ℕ} {f g : ℂ → ℂ}

/-- The function agrees on the complex line with a polynomial of degree at most the prescribed
bound. -/
def LineDegree (m : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ P : ℂ[X], P.natDegree ≤ m ∧ ∀ t, f t = P.eval t

theorem LineDegree.const (c : ℂ) (m : ℕ) : LineDegree m (fun _ ↦ c) :=
  ⟨C c, by simp, fun t ↦ by simp⟩

theorem LineDegree.affine (c a : ℂ) (hm : 0 < m) : LineDegree m (fun t ↦ c + t*a) := by
  refine ⟨C c + X * C a, natDegree_add_le _ _ |>.trans (max_le ?_ ?_), fun t ↦ by simp only [eval_add, eval_C, eval_mul, eval_X]⟩
  · simp
  · exact (natDegree_mul_le.trans (by simpa using (show 1 ≤ m from hm)))

theorem LineDegree.mul (hf : LineDegree m f) (hg : LineDegree n g) :
    LineDegree (m+n) (fun t ↦ f t * g t) := by
  obtain ⟨P,hP,eP⟩ := hf
  obtain ⟨Q,hQ,eQ⟩ := hg
  exact ⟨P*Q, natDegree_mul_le.trans (Nat.add_le_add hP hQ), fun t ↦ by simp only [eP,eQ,eval_mul]⟩

theorem LineDegree.const_mul (c : ℂ) (hf : LineDegree m f) : LineDegree m (fun t ↦ c * f t) := by
  simpa only [zero_add] using (LineDegree.const c 0).mul hf

theorem LineDegree.sum {ι : Type} (s : Finset ι) {U : ι → ℂ → ℂ} (h : ∀ i, LineDegree m (U i)) :
    LineDegree m (fun t ↦ ∑ i ∈ s, U i t) := by
  choose P hP eP using h
  exact ⟨∑ i ∈ s, P i, natDegree_sum_le_of_forall_le _ _ (fun i _ ↦ hP i), fun t ↦ by
    simp only [eP,eval_finsetSum]⟩

/-- The natural-number interpolation node embedded in the complex line. -/
def node (i : ℕ) : ℂ := i
/-- The Lagrange basis polynomial of one node among the integers from zero through `m`. -/
def poly (m i : ℕ) := Lagrange.basis (Finset.range (m+1)) node i

private theorem nodes (m : ℕ) : Set.InjOn node (Finset.range (m+1) : Set ℕ) :=
  (show Function.Injective node from fun _ _ h ↦ Nat.cast_injective (R := ℂ) h).injOn

theorem LineDegree.recover (hf : LineDegree m f) (t : ℂ) :
    f t = ∑ i ∈ Finset.range (m+1), f (node i) * (poly m i).eval t := by
  obtain ⟨P,hP,eP⟩ := hf
  have he := Lagrange.eq_interpolate (f := P) (nodes m) (by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP))
  simp only [eP]
  exact (congrArg (Polynomial.eval t) he).trans (by
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, poly])

/-- The derivative at zero of the Lagrange basis polynomial for the given node. -/
def slope (m i : ℕ) : ℂ := (poly m i).derivative.eval 0

theorem LineDegree.derivative (hf : LineDegree m f) :
    HasDerivAt f (∑ i ∈ Finset.range (m+1), f (node i) * slope m i) 0 := by
  have eq := funext hf.recover
  conv => arg 1; rw [eq]
  exact HasDerivAt.fun_sum fun i _ ↦ ((poly m i).hasDerivAt 0).const_mul _

theorem anomaly_line (H : ℂ → Walls d) (u : ℂ)
    (low : ∀ a < m, ∀ k, LineDegree a (fun t ↦ H t a k)) (k : Fin (d.n*m)) :
    LineDegree m (fun t ↦ anomaly d u (H t) m k) := by
  unfold anomaly
  by_cases hu : u.im < 0
  · simp only [dite_eq_left hu]
    refine LineDegree.const_mul _ (LineDegree.sum _ fun a ↦
      LineDegree.const_mul _ (LineDegree.sum _ fun i ↦ LineDegree.sum _ fun j ↦ ?_))
    have ha : 0 < a.val := Nat.pos_of_ne_zero fun he ↦ by simpa [he] using i.isLt
    have e := (low _ a.isLt i).mul (low (m-a.val) (by omega) j)
    rw [Nat.add_sub_of_le a.isLt.le] at e
    simp only [mul_assoc]
    exact LineDegree.const_mul _ e
  · simp only [dite_eq_right hu]
    exact LineDegree.const 0 m

theorem line_initial (h ξ : Walls d) (k : Fin (d.n*m)) :
    LineDegree m (fun t : ℂ ↦ (h + t • ξ) m k) :=
  LineDegree.affine _ _ (Nat.pos_of_ne_zero fun he ↦ by simpa [he] using k.isLt)

theorem completion_line (h ξ : Walls d) {u : ℂ} (hu : u.im < 0) (k : Fin (d.n*m)) :
    LineDegree m (fun t : ℂ ↦ completion (h + t • ξ) u m k) := by
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    let H (t : ℂ) := completion (h + t • ξ)
    let s := Finset.range (m+1)
    let P := Lagrange.interpolate s node (fun i ↦ H (node i) u m k)
    have hdeg : P.degree < ((m+1 : ℕ) : WithBot ℕ) := by
      simpa only [s, Finset.card_range] using
        Lagrange.degree_interpolate_lt (fun i ↦ H (node i) u m k) (nodes m)
    have hn : P.natDegree ≤ m := by
      by_cases hp : P = 0
      · simp [hp]
      rw [degree_eq_natDegree hp] at hdeg
      exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg)
    refine ⟨P, hn, fun t ↦ ?_⟩
    let B (i : ℕ) := (poly m i).eval t
    let interp (z : ℂ) := ∑ i ∈ s, H (node i) z m k * B i
    have hlim : Tendsto interp (comap Complex.im atBot)
        (𝓝 (∑ i ∈ s, (h + node i • ξ) m k * B i)) :=
      tendsto_finsetSum s fun i _ ↦ ((completion_spec _).initial m k).mul_const _
    rw [← (line_initial h ξ k).recover t] at hlim
    have hd (z : ℂ) (hz : z.im < 0) :
        HasDerivAt interp (anomaly d z (H t z) m k) z := by
      have hp := anomaly_line (fun w ↦ H w z) z (fun a ha j ↦ ih a ha hz j) k
      rw [hp.recover t]
      exact HasDerivAt.fun_sum fun i _ ↦ ((completion_spec _).equation m k z hz).mul_const _
    have he := sub_eq_of_same_deriv ((completion_spec (h+t • ξ)).initial m k) hlim
      (fun z hz ↦ ⟨_,(completion_spec _).equation m k z hz, hd z hz⟩) u hu
    rw [sub_self, sub_eq_zero] at he
    exact he.trans (by simp only [interp, B, poly, P, s, Lagrange.interpolate_apply, eval_finsetSum,
      eval_mul, eval_C])

end FormalNeighborhoods.Completion
