module

public import FormalNeighborhoods.Naturality.Mean.Wall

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
    simpa only [wallValue_sigma] using LinearMap.congr_fun e (sigma d m i)
  · intro F
    let h : Walls d := fun m i ↦
      F ⟨m, Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)⟩ (sigma d m i)
    refine ⟨h, ?_⟩
    funext m
    apply LinearMap.ext
    intro g
    let B := normalizedBasis d m.val m.property
    have hg : g = ∑ i, B.symm g i • sigma d m.val i :=
      (B.apply_symm_apply g).symm.trans (normalizedBasis_apply d m.val m.property _)
    have hi (i : Fin (d.n * m.val)) : wallValue h m.val (sigma d m.val i) =
        F m (sigma d m.val i) := by
      rw [wallValue_sigma]
      cases m
      rfl
    rw [hg]
    simp only [map_sum, map_smul, hi]

end FormalNeighborhoods
