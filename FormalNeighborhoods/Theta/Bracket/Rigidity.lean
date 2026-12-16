module

public import FormalNeighborhoods.Polar.FirstWall
public import FormalNeighborhoods.Theta.Bracket.LowOrders
public import FormalNeighborhoods.Formal.Wall.Value

/-! Rigidity of liftable walls from the first discrepancy in the Poisson quotient. -/

public section

namespace FormalNeighborhoods

variable {d : Data} {h k : Walls d} {μ ν : ℝ} {M m : ℕ}

/-- Equality of the lower rows reduces equality at the next row to vanishing of the discrepancy
on the Poisson quotient. -/
theorem wall_row_eq_of_first_difference (hm : 0 < m)
    (hh : LiftsThrough h μ (m-1)) (hk : LiftsThrough k ν (m-1)) (he : ∀ j < m, h j = k j)
    (vanishes : ∀ ξ : Module.Dual ℂ (PoissonQuotient d m),
      wallValue (h-k) m = ξ.comp (thetaBracketSpan d m).mkQ → ξ = 0) : h m = k m := by
  obtain ⟨ξ, hξ⟩ := first_wall_difference hm hh hk he
  have hzero := vanishes ξ hξ
  rw [hzero, LinearMap.zero_comp, wallValue_sub, sub_eq_zero] at hξ
  exact wallValue_row_injective hξ

/-- To compare two liftable prefixes, it suffices to compare the rows at the positive heights
where the Poisson quotient is nonzero, given equality of the lower rows. -/
theorem LiftsThrough.eq_rows_of_eq_on_quotients
    (hh : LiftsThrough h μ (M-1)) (hk : LiftsThrough k ν (M-1))
    (he : ∀ m ≤ M, 0 < m → 0 < Module.finrank ℂ (PoissonQuotient d m) →
      (∀ j < m, h j = k j) → h m = k m) : ∀ m ≤ M, h m = k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · funext i
      simpa using i.isLt
    have lower (j : ℕ) (hj : j < m) : h j = k j := ih j hj (hj.le.trans hmM)
    rcases Nat.eq_zero_or_pos (Module.finrank ℂ (PoissonQuotient d m)) with hQ | hQ
    · have : FiniteDimensional ℂ (ThetaPiece d m) :=
        Module.Finite.of_basis (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
      have : Subsingleton (PoissonQuotient d m) := Module.finrank_zero_iff.mp hQ
      have hle : m - 1 ≤ M - 1 := Nat.sub_le_sub_right hmM 1
      apply wall_row_eq_of_first_difference hm (fun j hj hjm ↦ hh j hj (hjm.trans hle))
        (fun j hj hjm ↦ hk j hj (hjm.trans hle)) lower
      intro ξ _
      exact Subsingleton.elim ξ 0
    · exact he m hmM hm hQ lower

/-- Two liftable walls agree if the rows at the positive heights with nonzero Poisson quotient
agree whenever all lower rows do. -/
theorem LiftsAll.eq_of_eq_on_quotients (hh : LiftsAll h μ) (hk : LiftsAll k ν)
    (he : ∀ m > 0, 0 < Module.finrank ℂ (PoissonQuotient d m) →
      (∀ j < m, h j = k j) → h m = k m) : h = k := by
  funext m
  exact LiftsThrough.eq_rows_of_eq_on_quotients (fun j _ _ ↦ hh j) (fun j _ _ ↦ hk j)
    (fun j _ ↦ he j) m le_rfl

/-- In degree at least five the first row determines every liftable wall. -/
theorem liftable_rigidity (hn : 5 ≤ d.n) {h k : Walls d} {μ ν : ℝ}
    (hh : LiftsAll h μ) (hk : LiftsAll k ν) (he : h 1 = k 1) : h = k := by
  apply hh.eq_of_eq_on_quotients hk
  intro m hm hQ _
  rcases Nat.eq_or_lt_of_le hm with rfl | hm'
  · exact he
  · have hzero := finrank_poissonQuotient_eq_zero_of_five_le d (m := m) hn (by omega)
    omega

end FormalNeighborhoods
