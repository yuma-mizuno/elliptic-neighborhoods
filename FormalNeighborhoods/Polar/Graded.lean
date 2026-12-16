module

public import FormalNeighborhoods.Polar.Variation
import TauCeti.Analysis.Complex.Theta.Vanishing

/-! The leading section and compatibility of the standard projection with inclusion of poles. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm

variable {d : Data} {μ : ℝ} {M k : ℕ} {h : Walls d} {ss : List ℚ}
    {F : Series} {x : ThetaVector d.n M}

/-- The wall sequence with a single coefficient equal to one, used to read a coordinate of the
standard projection. -/
def atom (k : ℕ) (j : Fin (d.n*k)) : Walls d := Pi.single k (Pi.single j 1)

theorem pair_atom (hk : k ≤ M) (j : Fin (d.n*k)) (x : ThetaVector d.n M) :
    pair (d := d) (atom k j) x = x.2 ⟨⟨k, Nat.lt_succ_of_le hk⟩, j⟩ := by
  rw [pair, Fintype.sum_sigma, Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (M+1))]
  · simp [atom, Pi.single_apply]
  · intro a _ ha
    have ne : a.val ≠ k := fun he ↦ ha (Fin.ext he)
    simp [atom, Pi.single_eq_of_ne ne]
  · simp

theorem standard_top (hs : IsSlopeList d μ M ss) (hF : IsPolarClass h μ M F)
    (hx : IsStandardValue h M ss F x) : (thetaLevel d x M le_rfl).val = coeff 0 F := by
  rcases Nat.eq_zero_or_pos M with rfl | hm
  · have hf : coeff 0 F ∈ TauCeti.thetaSections 0 d.τ 0 0 := hF.leading
    obtain ⟨c, hc⟩ := (TauCeti.mem_thetaSections_zero_iff_const d.hτ.ne'
      ⟨0, Int.cast_zero⟩ ⟨0, Int.cast_zero⟩).mp hf
    simp [thetaLevel, hx.1, transverseCT, hc]
  let f : ThetaPiece d M := ⟨_,hF.leading⟩
  let B := TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0
  have he (j : Fin (d.n*M)) : x.2 ⟨⟨M, Nat.lt_succ_self M⟩, j⟩ =
      (B.repr f j) / Complex.exp (kappa * d.τ * (j.val : ℂ)^2 / (2*d.n*M)) := by
    rw [← pair_atom (d := d) le_rfl, hx.2, wallVariation_top h _ hs hm
      (fun a ha ↦ Pi.single_eq_of_ne ha.ne _) F hF.leading]
    simp [wallValue, atom, Pi.single_apply, B, f,
      div_eq_mul_inv, mul_comm]
  suffices thetaLevel d x M le_rfl = f from congrArg Subtype.val this
  rw [thetaLevel, dite_eq_right hm.ne']
  refine Eq.trans ?_ (B.sum_repr f)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [he, sigma, smul_smul, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

theorem standard_inclusion (hs : IsSlopeList d μ M ss) (hx : IsStandardValue h M ss F x)
    {ts : List ℚ} (ht : IsSlopeList d μ (M+1) ts) {y : ThetaVector d.n (M+1)}
    (hy : IsStandardValue h (M+1) ts (X * F) y) :
    y.1 = x.1 ∧ ∀ j (hj : j ≤ M),
      thetaLevel d y j (Nat.le.step hj) = thetaLevel d x j hj := by
  have scalar : y.1 = x.1 := by rw [hy.1, hx.1, transverseCT, transverseCT, coeff_succ_X_mul]
  refine ⟨scalar, fun j hj ↦ ?_⟩
  by_cases hj₀ : j = 0
  · simp [thetaLevel, hj₀, scalar]
  rw [thetaLevel, thetaLevel, dite_eq_right hj₀, dite_eq_right hj₀]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have eq (ξ : Walls d) : pair ξ y = pair ξ x := by
    rw [hy.2, hx.2, transverseCT, transverseCT, mul_left_comm, coeff_succ_X_mul]
    rw [(wallVariation_depth h ξ hs ht (Nat.le_succ M)).mul
      (show AgreeBelow (M+1) F F from fun _ _ ↦ rfl) M (Nat.lt_succ_self _)]
  rw [← pair_atom (d := d) (Nat.le.step hj), ← pair_atom (d := d) hj, eq]

/-- The top theta coordinate is the leading section, and multiplication by the normal variable
preserves the scalar and lower theta coordinates. -/
theorem standard_graded {h : Walls d} {μ : ℝ} {M : ℕ} {ss : List ℚ}
    (hs : IsSlopeList d μ M ss) {F : Series} (hF : IsPolarClass h μ M F)
    {x : ThetaVector d.n M} (hx : IsStandardValue h M ss F x) :
    (thetaLevel d x M le_rfl).val = coeff 0 F ∧
    ∀ ts, IsSlopeList d μ (M+1) ts → ∀ y, IsStandardValue h (M+1) ts (X * F) y →
      y.1 = x.1 ∧ ∀ j (hj : j ≤ M),
        thetaLevel d y j (Nat.le.step hj) = thetaLevel d x j hj :=
  ⟨standard_top hs hF hx, fun _ ht _ hy ↦ standard_inclusion hs hx ht hy⟩

end FormalNeighborhoods
