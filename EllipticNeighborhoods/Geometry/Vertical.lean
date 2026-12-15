module

public import EllipticNeighborhoods.Geometry.BaseLift

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


namespace Series

variable {F G Z Z' R R' ρ : Series}

/-- The power series equation for the remaining coordinate T = X R. -/
def defect (ρ Z R : Series) : Series := jacobian Z (X * R) - R * ρ

theorem defect_analytic (hρ : ρ ∈ coeffsAnalytic z) (hZ : Z ∈ coeffsAnalytic z)
    (hR : R ∈ coeffsAnalytic z) : defect ρ Z R ∈ coeffsAnalytic z := by
  let A := coeffsAnalytic z
  have ht := A.mul_mem (transverse (c := z)).property hR
  exact A.sub_mem (A.sub_mem (A.mul_mem (Axis.vertical.analytic ht) (Axis.horizontal.analytic hZ))
    (A.mul_mem (Axis.horizontal.analytic ht) (Axis.vertical.analytic hZ))) (A.mul_mem hR hρ)

theorem AgreeBelow.dz (h : ∀ k < m, coeff k F =ᶠ[𝓝 z] coeff k G) :
    AgreeBelow z m (EllipticNeighborhoods.dz F) (EllipticNeighborhoods.dz G) := by
  intro k hk
  rw [coeff_dz, coeff_dz, (h k hk).deriv_eq]

theorem defect_congr (hZ : ∀ k < m, coeff k Z =ᶠ[𝓝 z] coeff k Z')
    (hR : ∀ k < m, coeff k R =ᶠ[𝓝 z] coeff k R') :
    AgreeBelow z m (defect ρ Z R) (defect ρ Z' R') := by
  have a : AgreeBelow z m Z Z' := fun k hk ↦ (hZ k hk).eq_of_nhds
  have b : AgreeBelow z m R R' := fun k hk ↦ (hR k hk).eq_of_nhds
  rw [defect, defect, jacobian_X, jacobian_X]
  exact (((b.add b.euler).mul (AgreeBelow.dz hZ)).sub ((AgreeBelow.dz hR).mul a.euler)).sub
    (b.mul (fun _ _ ↦ rfl))

theorem defect_eqBelow (ρ : Series) (hZ : EqBelow m Z Z') (hR : EqBelow m R R') :
    EqBelow m (defect ρ Z R) (defect ρ Z' R') :=
  fun k hk ↦ funext fun _ ↦ defect_congr (fun l hl ↦ (hZ l hl).eventuallyEq)
    (fun l hl ↦ (hR l hl).eventuallyEq) k hk

theorem defect_difference (hρ : coeff 0 ρ z = 1) (hz : coeff 0 (dz Z) z = 1)
    (hR : ∀ k < m, coeff k R =ᶠ[𝓝 z] coeff k R') :
    coeff m (defect ρ Z R) z - coeff m (defect ρ Z R') z =
      (m : ℂ) * (coeff m R z - coeff m R' z) := by
  have b : AgreeBelow z m R R' := fun k hk ↦ (hR k hk).eq_of_nhds
  rw [defect, defect, jacobian_X, jacobian_X]
  simp only [map_sub, Pi.sub_apply]
  rw [sub_sub_sub_comm]
  conv_lhs => lhs; rw [sub_sub_sub_comm]
  rw [coeff_mul_diff (b.add b.euler) (fun _ _ ↦ rfl),
    coeff_mul_diff (AgreeBelow.dz hR) (fun _ _ ↦ rfl), coeff_mul_diff b (fun _ _ ↦ rfl),
    hz, hρ]
  simp only [map_add, Pi.add_apply, coeff_euler, Pi.mul_apply, Pi.natCast_apply, Nat.cast_zero,
    Pi.zero_apply]
  ring

theorem defect_zero (hρ : coeff 0 ρ z = 1) (hz : coeff 0 (dz Z) z = 1) (R : Series) :
    coeff 0 (defect ρ Z R) z = 0 := by
  rw [defect, jacobian_X]
  have mul (A B : Series) : coeff 0 (A*B) = coeff 0 A * coeff 0 B := by simp
  simp only [map_sub, Pi.sub_apply, mul, map_add,
    Pi.mul_apply, hz, hρ,
    coeff_euler, Nat.cast_zero, zero_mul, add_zero, mul_zero, sub_zero, mul_one,
    sub_self]


def verticalSeq (ρ Z : Series) (r : ℂ → ℂ) : ℕ → Series
  | 0 => C r
  | n+1 =>
    let R := verticalSeq ρ Z r n
    R - PowerSeries.monomial (n+1)
      (fun z ↦ coeff (n+1) (defect ρ Z R) z / ((n : ℂ)+1))

def vertical (ρ Z : Series) (r : ℂ → ℂ) := assemble (verticalSeq ρ Z r)

variable (ρ Z : Series) (r : ℂ → ℂ)

theorem verticalSeq_below (n : ℕ) :
    EqBelow (n+1) (verticalSeq ρ Z r (n+1)) (verticalSeq ρ Z r n) := by
  intro l hl
  simp [verticalSeq, coeff_monomial, hl.ne]

theorem vertical_below (n : ℕ) : EqBelow (n+1) (vertical ρ Z r) (verticalSeq ρ Z r n) :=
  (assemble_spec _ (fun k ↦ (verticalSeq_below ρ Z r k).mono (Nat.le_succ k)) _).trans
    (verticalSeq_below ρ Z r n)

theorem vertical_zero : coeff 0 (vertical ρ Z r) = r := by
  rw [vertical_below _ _ _ 0 0 (by decide), verticalSeq]
  simp

variable {ρ Z r}

theorem vertical_analytic (hρ : ρ ∈ coeffsAnalytic z) (hZ : Z ∈ coeffsAnalytic z)
    (hr : AnalyticAt ℂ r z) : vertical ρ Z r ∈ coeffsAnalytic z := by
  have ha (n : ℕ) : verticalSeq ρ Z r n ∈ coeffsAnalytic z := by
    induction n with
    | zero => exact (constant r hr).property
    | succ n ih =>
      intro k
      simp only [verticalSeq, map_sub, coeff_monomial]
      apply (ih k).sub
      split
      · exact (defect_analytic hρ hZ ih (n+1)).div analyticAt_const (Nat.cast_add_one_ne_zero n)
      · exact analyticAt_const
  intro k
  rw [vertical_below _ _ _ k k (Nat.lt_succ_self k)]
  exact ha k k

theorem vertical_solves (hρ : coeff 0 ρ z = 1) (hz : coeff 0 (dz Z) z = 1) (r : ℂ → ℂ) :
    sameAt z (defect ρ Z (vertical ρ Z r)) 0 := by
  intro n
  rw [map_zero, Pi.zero_apply, defect_eqBelow _ (EqBelow.refl _) (vertical_below ρ Z r n)
    n (Nat.lt_succ_self _)]
  cases n with
  | zero => exact defect_zero hρ hz _
  | succ n =>
    have e := defect_difference hρ hz (m := n+1)
      (fun k hk ↦ (verticalSeq_below ρ Z r n k hk).eventuallyEq)
    have h : coeff (n+1) (verticalSeq ρ Z r (n+1)) z =
        coeff (n+1) (verticalSeq ρ Z r n) z -
          coeff (n+1) (defect ρ Z (verticalSeq ρ Z r n)) z / ((n : ℂ)+1) := by
      simp [verticalSeq]
    rw [h, sub_right_comm, sub_self, zero_sub, Nat.cast_succ, mul_neg,
      mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero _)] at e
    exact sub_eq_neg_self.mp e

end Series
end EllipticNeighborhoods
