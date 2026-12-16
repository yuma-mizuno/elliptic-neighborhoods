module

public import FormalNeighborhoods.Formal.Euler
public import Mathlib.RingTheory.PowerSeries.Order

/-! Finite-order congruences and assembly of a compatible tower of power series. -/
public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

variable {R : Type*} [CommSemiring R]

/-- Agreement of all coefficients strictly below the indicated degree. -/
@[expose] def JetEq (k : ℕ) (f g : R⟦X⟧) : Prop :=
  ∀ j < k, coeff j f = coeff j g

namespace JetEq

variable {a b k : ℕ} {f g f' g' : R⟦X⟧}

theorem refl (f : R⟦X⟧) : JetEq k f f := fun _ _ ↦ rfl

theorem symm (h : JetEq k f g) : JetEq k g f := fun j hj ↦ (h j hj).symm

theorem trans (h : JetEq k f g) (h' : JetEq k g f') : JetEq k f f' :=
  fun j hj ↦ (h j hj).trans (h' j hj)

theorem mono (h : JetEq b f g) (hab : a ≤ b) : JetEq a f g :=
  fun j hj ↦ h j (hj.trans_le hab)

theorem add (hf : JetEq k f f') (hg : JetEq k g g') :
    JetEq k (f + g) (f' + g') := by
  intro j hj
  rw [map_add, map_add, hf j hj, hg j hj]

theorem euler (h : JetEq k f g) : JetEq k (euler f) (euler g) := by
  intro j hj
  rw [coeff_euler, coeff_euler, h j hj]

end JetEq

theorem coeff_mul_congr {k j : ℕ} {f g f' g' : R⟦X⟧}
    (hf : JetEq k f f') (hg : JetEq k g g') (hj : j < k) :
    coeff j (f * g) = coeff j (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_antidiagonal.mp hp
  rw [hf _ (by omega), hg _ (by omega)]

theorem JetEq.mul {k : ℕ} {f g f' g' : R⟦X⟧}
    (hf : JetEq k f f') (hg : JetEq k g g') : JetEq k (f * g) (f' * g') :=
  fun _ hj ↦ coeff_mul_congr hf hg hj

theorem JetEq.pow {k : ℕ} {f g : R⟦X⟧} (h : JetEq k f g) (n : ℕ) :
    JetEq k (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp [JetEq.refl]
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem eqBelow_zero (f g : R⟦X⟧) : JetEq 0 f g :=
  fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

theorem eqBelow_one_iff (f g : R⟦X⟧) :
    JetEq 1 f g ↔ coeff 0 f = coeff 0 g := by
  constructor
  · exact fun h ↦ h 0 Nat.zero_lt_one
  · intro h j hj
    rw [Nat.lt_one_iff.mp hj]
    exact h

theorem eqBelow_zero_iff_le_order {k : ℕ} {f : R⟦X⟧} :
    JetEq k f 0 ↔ ↑k ≤ f.order := by
  simpa only [JetEq, map_zero] using (PowerSeries.nat_le_order_iff (φ := f) (n := k)).symm

/-- Multiplication adds the lower bounds on the orders of the factors. -/
theorem jetOrder_mul {a b : ℕ} {f g : R⟦X⟧}
    (hf : JetEq a f 0) (hg : JetEq b g 0) : JetEq (a + b) (f * g) 0 := by
  apply eqBelow_zero_iff_le_order.mpr
  rw [Nat.cast_add]
  exact (add_le_add (eqBelow_zero_iff_le_order.mp hf) (eqBelow_zero_iff_le_order.mp hg)).trans
    (PowerSeries.le_order_mul f g)

/-- Take coefficient `j` at the first stage containing that coefficient. -/
@[expose] def assembleJets (f : ℕ → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun j ↦ coeff j (f (j + 1))

theorem assemble_spec (f : ℕ → R⟦X⟧) (h : ∀ k, JetEq k (f (k + 1)) (f k)) (k : ℕ) :
    JetEq k (assembleJets f) (f k) := by
  induction k with
  | zero => exact eqBelow_zero _ _
  | succ k ih =>
    intro j hj
    obtain hjk | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
    · exact (ih j hjk).trans (h k j hjk).symm
    · simp [assembleJets]

theorem assemble_unique (f : ℕ → R⟦X⟧) {g : R⟦X⟧}
    (hg : ∀ k, JetEq k g (f k)) : g = assembleJets f := by
  ext j
  simpa [assembleJets] using hg (j + 1) j (Nat.lt_succ_self j)

end FormalNeighborhoods
