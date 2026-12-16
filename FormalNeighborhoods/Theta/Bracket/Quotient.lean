module

public import FormalNeighborhoods.Theta.Bracket.Exceptional.Small
public import FormalNeighborhoods.Theta.Bracket.Exceptional.Large

/-! # The dimensions of the homogeneous Poisson quotients -/

public section
noncomputable section
namespace FormalNeighborhoods

/-- The degree table bounds the independent lifting parameters by weight six. -/
theorem finrank_thetaBracketQuotient (d : Data) (m : ℕ) :
    Module.finrank ℂ (PoissonQuotient d m) =
      match m with
      | 0 => 1
      | 1 => d.n
      | 2 => if d.n = 1 then 2 else if d.n ≤ 3 then 3 else if d.n = 4 then 2 else 0
      | 3 => if d.n ≤ 2 then 2 else if d.n = 3 then 1 else 0
      | 4 => if d.n = 1 then 2 else if d.n = 2 then 1 else 0
      | 5 | 6 => if d.n = 1 then 1 else 0
      | _ => 0 := by
  obtain h | h | h | h | h | h | h | h :
      m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ 7 ≤ m := by omega
  · subst m
    exact finrank_poissonQuotient_zero d
  · subst m
    exact finrank_poissonQuotient_one d
  · subst m
    by_cases hn : d.n ≤ 4
    · have he := finrank_poissonQuotient_two_of_le_four d hn
      have hh : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ d.n = 4 := by have := d.hn; omega
      rcases hh with hh | hh | hh | hh <;> simpa [hh] using he
    · simpa [show d.n ≠ 1 by omega, show ¬ d.n ≤ 3 by omega, show d.n ≠ 4 by omega] using
        finrank_poissonQuotient_eq_zero_of_five_le d (m := 2) (by omega) (by decide)
  · subst m
    have hh : d.n = 1 ∨ d.n = 2 ∨ d.n = 3 ∨ 4 ≤ d.n := by have := d.hn; omega
    rcases hh with hh | hh | hh | hh
    · simpa [hh] using finrank_poissonQuotient_three_degree_one d hh
    · simpa [hh] using finrank_poissonQuotient_three_degree_two d hh
    · simpa [hh] using finrank_poissonQuotient_three_degree_three d hh
    · simpa [show ¬ d.n ≤ 2 by omega, show d.n ≠ 3 by omega] using
        finrank_poissonQuotient_eq_zero_after_small_heights d (m := 3) (by omega)
  · subst m
    have hh : d.n = 1 ∨ d.n = 2 ∨ 3 ≤ d.n := by have := d.hn; omega
    rcases hh with hh | hh | hh
    · simpa [hh] using finrank_poissonQuotient_four_degree_one d hh
    · simpa [hh] using finrank_poissonQuotient_four_degree_two d hh
    · simpa [show d.n ≠ 1 by omega, show d.n ≠ 2 by omega] using
        finrank_poissonQuotient_eq_zero_after_small_heights d (m := 4) (by omega)
  · subst m
    by_cases hn : d.n = 1
    · simpa [hn] using finrank_poissonQuotient_five_degree_one d hn
    · simpa [hn] using finrank_poissonQuotient_eq_zero_after_small_heights d (m := 5)
        (by have := d.hn; omega)
  · subst m
    by_cases hn : d.n = 1
    · simpa [hn] using finrank_poissonQuotient_six_degree_one d hn
    · simpa [hn] using finrank_poissonQuotient_eq_zero_after_small_heights d (m := 6)
        (by have := d.hn; omega)
  · have hh := finrank_poissonQuotient_eq_zero_after_small_heights d (m := m)
      (by have := d.hn; omega)
    rw [hh]
    split <;> omega

end FormalNeighborhoods