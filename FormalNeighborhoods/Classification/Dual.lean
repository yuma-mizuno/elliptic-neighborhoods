module

public import FormalNeighborhoods.Formal.Wall.Value

/-! Wall coefficients as a family of theta functionals. -/

public section

namespace FormalNeighborhoods

/-- Positive-height theta functionals determine arbitrary wall coefficients and can be prescribed
independently. -/
theorem wallValue_bijective (d : Data) :
    Function.Bijective (fun h : Walls d ↦ fun m : ℕ+ ↦ wallValue h m.val) := by
  refine ⟨?_, ?_⟩
  · intro h k he
    funext m i
    have hm : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
    have e : wallValue h m = wallValue k m := congrFun he ⟨m, hm⟩
    exact congrFun (wallValue_row_injective e) i
  · intro F
    let h : Walls d := fun m i ↦
      F ⟨m, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)⟩ (sigma d m i)
    refine ⟨h, ?_⟩
    funext m
    apply ext_sigma m.property
    intro i
    exact (wallValue_sigma h i).trans (by cases m; rfl)

end FormalNeighborhoods
