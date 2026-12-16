module

public import FormalNeighborhoods.Completion.Polynomial

/-! The inverse is computed by successively subtracting the correction from lower rows. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open MvPolynomial
variable {d : Data} {u : ℂ} {m M : ℕ}

namespace Completion

/-- The difference between completed and original wall coordinates at the fixed lower parameter. -/
def correction (u : ℂ) (h : Walls d) : Walls d := completion h u - h

theorem correction_congr (hu : u.im < 0) {h h' : Walls d} (low : ∀ a < m, h a = h' a) :
    correction u h m = correction u h' m := by
  funext k
  have e := (completion_spec h).sub_eq (completion_spec h') low k u hu
  simp only [correction, Pi.sub_apply]
  linear_combination e

/-- Recover the next wall row by subtracting the completion correction determined by the strictly
lower rows. -/
def nextRow (u : ℂ) (y : Walls d) (m : ℕ)
    (prev : ∀ a < m, Fin (d.n*a) → ℂ) : Fin (d.n*m) → ℂ :=
  y m - correction (d := d) u (fun a ↦ if ha : a < m then prev a ha else 0) m

/-- The wall data recovered in increasing order from the completed coordinates. -/
def inverse (u : ℂ) (y : Walls d) : Walls d :=
  Nat.lt_wfRel.wf.fix (C := fun a ↦ Fin (d.n*a) → ℂ) (nextRow u y)

theorem inverse_eq (hu : u.im < 0) (y : Walls d) (m : ℕ) :
    inverse u y m = y m - correction u (inverse u y) m := by
  have e : inverse u y m = nextRow u y m (fun a _ ↦ inverse u y a) :=
    Nat.lt_wfRel.wf.fix_eq (C := fun a ↦ Fin (d.n*a) → ℂ) (nextRow u y) m
  rw [e, nextRow]
  exact congrArg (y m - ·) (correction_congr hu (fun a ha ↦ dite_eq_left ha))

theorem inverse_congr (hu : u.im < 0) {y y' : Walls d} (low : ∀ a < m, y a = y' a) :
    ∀ a < m, inverse u y a = inverse u y' a := by
  intro a ha
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [inverse_eq hu y, inverse_eq hu y', low a ha,
      correction_congr hu (fun b hb ↦ ih b hb (hb.trans ha))]

theorem inverse_left (hu : u.im < 0) (h : Walls d) : inverse u (completion h u) = h := by
  funext a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [inverse_eq hu, correction_congr hu ih, correction, Pi.sub_apply, sub_sub_cancel]

theorem inverse_right (hu : u.im < 0) (y : Walls d) : completion (inverse u y) u = y := by
  funext a
  have e := inverse_eq hu y a
  rw [correction, Pi.sub_apply] at e
  rw [sub_sub_eq_add_sub, add_comm, add_sub_assoc, eq_comm, add_eq_left, sub_eq_zero] at e
  exact e.symm

variable {I : Type} {w : I → ℕ}

theorem correction_weight (hu : u.im < 0) (h : (I → ℂ) → Walls d)
    (low : ∀ a < m, ∀ j, HasWeight w a (fun x ↦ h x a j)) (k : Fin (d.n*m)) :
    HasWeight w m (fun x ↦ correction u (h x) m k) := by
  simpa only [HasWeight, correction, Pi.sub_apply, ite_eq_left hu, mul_one] using
    (completion_correction h low k).specialize u

theorem inverse_weight (hu : u.im < 0) (h : (I → ℂ) → Walls d)
    (low : ∀ a < m, ∀ j, HasWeight w a (fun x ↦ h x a j)) :
    ∀ a < m, ∀ j, HasWeight w a (fun x ↦ inverse u (h x) a j) := by
  intro a ha j
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    obtain ⟨p,hp,ep⟩ := low a ha j
    obtain ⟨q,hq,eq⟩ := correction_weight (m := a) (w := w) hu
      (fun x ↦ inverse u (h x)) (fun b hb ↦ ih b hb (hb.trans ha)) j
    refine ⟨_, hp.sub hq, fun x ↦ ?_⟩
    dsimp only at ep eq ⊢
    rw [inverse_eq hu, Pi.sub_apply, map_sub, ep, eq]

/-- The entries of a wall family through the specified transverse degree. -/
def cut (M : ℕ) (h : Walls d) : ThetaIndex d.n M → ℂ := fun i ↦ h i.1.val i.2

theorem extend_cut (h : Walls d) : ∀ a < M+1, ThetaVector.extend (cut M h) a = h a := by
  intro a ha
  funext j
  simp [ThetaVector.extend, cut, Nat.le_of_lt_succ ha]

theorem complete_cut (hu : u.im < 0) (h : Walls d) (M : ℕ) :
    cut M (completion (d := d) (ThetaVector.extend (cut M h)) u) = cut M (completion h u) := by
  funext i
  have hi := i.1.isLt
  have e := (completion_spec (d := d) (ThetaVector.extend (cut M h))).sub_eq
    (completion_spec h) (m := i.1.val) (fun a ha ↦ extend_cut h a (ha.trans hi)) i.2 u hu
  rw [extend_cut h _ hi, sub_self] at e
  exact sub_eq_zero.mp e

theorem invert_cut (hu : u.im < 0) (h : Walls d) (M : ℕ) :
    cut M (inverse (d := d) u (ThetaVector.extend (cut M h))) = cut M (inverse u h) := by
  funext i
  exact congrFun (inverse_congr hu (extend_cut (M := M) h) i.1.val i.1.isLt) i.2

/-- The equivalence on finite wall coordinates induced by completion at a fixed lower-half-plane
parameter. -/
def equiv (d : Data) (M : ℕ) (hu : u.im < 0) :
    (ThetaIndex d.n M → ℂ) ≃ (ThetaIndex d.n M → ℂ) where
  toFun x := cut M (completion (d := d) (ThetaVector.extend x) u)
  invFun x := cut M (inverse (d := d) u (ThetaVector.extend x))
  left_inv x := by
    dsimp only
    rw [invert_cut hu, inverse_left hu]
    funext i
    simp [cut, ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt]
  right_inv x := by
    dsimp only
    rw [complete_cut hu, inverse_right hu]
    funext i
    simp [cut, ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt]

/-- Restrict parameters to the heights strictly below the selected output. -/
def lower (i : ThetaIndex d.n M) (x : {j : ThetaIndex d.n M // j.1.val < i.1.val} → ℂ) :
    Walls d :=
  fun a k ↦ if h : a < i.1.val then x ⟨⟨⟨a, h.trans i.1.isLt⟩, k⟩, h⟩ else 0

theorem lower_spec (i : ThetaIndex d.n M) (x : ThetaIndex d.n M → ℂ) :
    ∀ a < i.1.val, ThetaVector.extend x a = lower (d := d) i (fun j ↦ x j.val) a := by
  intro a ha
  funext k
  simp [ThetaVector.extend, lower, ha, Nat.le_of_lt_succ (ha.trans i.1.isLt)]

theorem lower_weight (i : ThetaIndex d.n M) :
    ∀ a < i.1.val, ∀ k, HasWeight (fun j : {j : ThetaIndex d.n M // j.1.val < i.1.val} ↦
      j.val.1.val) a (fun x ↦ lower (d := d) i x a k) := by
  intro a ha k
  refine ⟨X ⟨⟨⟨a, ha.trans i.1.isLt⟩, k⟩, ha⟩, isWeightedHomogeneous_X _ _ _, ?_⟩
  intro x
  simp [lower, ha]

end Completion

open Completion

/-- At every truncation the completed coefficients give a unitriangular polynomial
automorphism. Both corrections are homogeneous in strictly lower coordinates. -/
theorem exists_truncatedCompletionEquiv (d : Data) (M : ℕ) {u : ℂ} (hu : u.im < 0) :
    let I := ThetaIndex d.n M
    ∃ (F : (I → ℂ) ≃ (I → ℂ))
      (P Q : (i : I) → MvPolynomial {j : I // j.1.val < i.1.val} ℂ),
      (∀ i, (P i).IsWeightedHomogeneous (fun j ↦ j.val.1.val) i.1.val ∧
        (Q i).IsWeightedHomogeneous (fun j ↦ j.val.1.val) i.1.val) ∧
      (∀ x i, F x i = x i + MvPolynomial.eval (fun j ↦ x j.val) (P i)) ∧
      (∀ x i, F.symm x i = x i + MvPolynomial.eval (fun j ↦ x j.val) (Q i)) ∧
      ∀ (h : Walls d) (H : ℂ → Walls d), IsCompletion h H →
        ∀ i, F (fun j ↦ h j.1.val j.2) i = H u i.1.val i.2 := by
  intro I
  choose P hP eP using fun i : I ↦
    correction_weight hu _ (lower_weight (d := d) i) i.2
  choose R hR eR using fun i : I ↦
    correction_weight hu _ (inverse_weight hu _ (lower_weight (d := d) i)) i.2
  refine ⟨equiv d M hu, P, fun i ↦ -R i, fun i ↦ ⟨hP i, (hR i).neg⟩, ?_, ?_, ?_⟩
  · intro x i
    have e := congrFun (correction_congr hu (lower_spec (d := d) i x)) i.2
    have he := e.trans (eP i _)
    change completion (d := d) (ThetaVector.extend x) u i.1.val i.2 = _
    rw [← he, correction, Pi.sub_apply, Pi.sub_apply, add_comm (x i)]
    simp [ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt]
  · intro x i
    have e := congrFun (correction_congr hu (inverse_congr hu (lower_spec (d := d) i x))) i.2
    have he := e.trans (eR i _)
    change inverse (d := d) u (ThetaVector.extend x) i.1.val i.2 = _
    rw [map_neg, ← he, inverse_eq hu, Pi.sub_apply, sub_eq_add_neg]
    simp [ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt]
  · intro h H sol i
    rw [sol.unique (completion_spec h)]
    exact congrFun (complete_cut hu h M) i

end FormalNeighborhoods
