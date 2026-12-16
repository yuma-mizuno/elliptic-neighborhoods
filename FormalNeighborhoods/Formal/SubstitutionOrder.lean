module

public import FormalNeighborhoods.Formal.Wall.ConstantTerm
public import Mathlib.RingTheory.PowerSeries.Order

/-!
# Agreement of formal series below a fixed order

Coefficientwise agreement below an order is stable under the algebraic operations on formal series. Compatible finite pieces determine a single series with those jets.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods.WallConstantTerm

open PowerSeries

variable {R : Type*} [CommRing R]

theorem AgreeBelow.refl (k : ℕ) (f : R⟦X⟧) : AgreeBelow k f f := fun _ _ ↦ rfl

theorem AgreeBelow.symm {k : ℕ} {f g : R⟦X⟧} (h : AgreeBelow k f g) : AgreeBelow k g f :=
  fun j hj ↦ (h j hj).symm

theorem AgreeBelow.trans {k : ℕ} {f g H : R⟦X⟧} (h : AgreeBelow k f g) (h' : AgreeBelow k g H) :
    AgreeBelow k f H := fun j hj ↦ (h j hj).trans (h' j hj)

theorem AgreeBelow.mono {k l : ℕ} {f g : R⟦X⟧} (h : AgreeBelow k f g) (hl : l ≤ k) :
    AgreeBelow l f g := fun j hj ↦ h j (hj.trans_le hl)

theorem AgreeBelow.add {k : ℕ} {f f' g g' : R⟦X⟧}
    (hf : AgreeBelow k f f') (hg : AgreeBelow k g g') : AgreeBelow k (f + g) (f' + g') := by
  intro j hj
  rw [map_add, map_add, hf j hj, hg j hj]

theorem AgreeBelow.sub {k : ℕ} {f f' g g' : R⟦X⟧}
    (hf : AgreeBelow k f f') (hg : AgreeBelow k g g') : AgreeBelow k (f - g) (f' - g') := by
  intro j hj
  rw [map_sub, map_sub, hf j hj, hg j hj]

theorem AgreeBelow.pow {k : ℕ} {f g : R⟦X⟧} (h : AgreeBelow k f g) (n : ℕ) :
    AgreeBelow k (f ^ n) (g ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact AgreeBelow.refl k 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem AgreeBelow.neg_zero {k : ℕ} {f : R⟦X⟧} (h : AgreeBelow k f 0) : AgreeBelow k (-f) 0 := by
  intro j hj
  simp only [map_neg, h j hj, map_zero]
  exact _root_.neg_zero

theorem agreeBelow_sub_zero_iff {k : ℕ} {f g : R⟦X⟧} : AgreeBelow k (f-g) 0 ↔ AgreeBelow k f g := by
  simp only [AgreeBelow, map_sub, map_zero, sub_eq_zero]

theorem agreeBelow_zero (f g : R⟦X⟧) : AgreeBelow 0 f g := fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

theorem agreeBelow_one_iff (f g : R⟦X⟧) : AgreeBelow 1 f g ↔ coeff 0 f = coeff 0 g := by
  refine ⟨fun h ↦ h 0 Nat.zero_lt_one, fun h j hj ↦ ?_⟩
  simpa only [Nat.lt_one_iff.mp hj] using h

theorem agreeBelow_zero_iff_le_order {k : ℕ} {f : R⟦X⟧} : AgreeBelow k f 0 ↔ ↑k ≤ f.order := by
  simpa only [AgreeBelow, map_zero] using (PowerSeries.nat_le_order_iff (φ := f) (n := k)).symm

theorem order_mul {a b : ℕ} {f g : R⟦X⟧}
    (hf : AgreeBelow a f 0) (hg : AgreeBelow b g 0) : AgreeBelow (a + b) (f * g) 0 := by
  apply agreeBelow_zero_iff_le_order.mpr
  rw [Nat.cast_add]
  exact (add_le_add (agreeBelow_zero_iff_le_order.mp hf) (agreeBelow_zero_iff_le_order.mp hg)).trans
    (PowerSeries.le_order_mul f g)

/-- Take each coefficient at the first jet that contains it. -/
def assemble (f : ℕ → R⟦X⟧) : R⟦X⟧ := PowerSeries.mk fun j ↦ coeff j (f (j+1))

/-- The assembled series agrees with each stage below the order at which that stage has
stabilized. -/
theorem assemble_spec (f : ℕ → R⟦X⟧) (h : ∀ k, AgreeBelow k (f (k+1)) (f k)) (k : ℕ) :
    AgreeBelow k (assemble f) (f k) := by
  induction k with
  | zero => exact agreeBelow_zero _ _
  | succ k ih =>
    intro j hj
    obtain hlt | rfl := (Nat.lt_succ_iff.mp hj).lt_or_eq
    · exact (ih j hlt).trans (h k j hlt).symm
    · simp [assemble]

end FormalNeighborhoods.WallConstantTerm
