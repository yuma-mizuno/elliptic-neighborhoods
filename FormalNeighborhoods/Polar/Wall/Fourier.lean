module

public import FormalNeighborhoods.Theta.Coordinates
public import FormalNeighborhoods.Polar.Slope.Basic

/-!
# Fourier coefficients of a single wall row

The slopes contributing to one transverse degree index Fourier representatives of its wall coefficients. Integration against a theta section extracts the corresponding wall functional.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries

variable {d : Data} {μ : ℝ} {m : ℕ}

private def mode (d : Data) (m : ℕ) (u : ThetaPiece d m) (p : ℤ) : ℂ :=
  Complex.exp (-kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m))) *
    TauCeti.twistedFourierCoeff 0 u.val p

private theorem mode_periodic (hm : 0 < m) (u : ThetaPiece d m) :
    Function.Periodic (mode d m u) ((d.n * m : ℕ) : ℤ) := by
  intro p
  rw [mode, TauCeti.twistedFourierCoeff_add_natCast_of_mem_thetaSections u.property, mode,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hn : (d.n : ℂ) ≠ 0 := by exact_mod_cast d.hn.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  simp only [mul_zero, sub_zero, add_zero, kappa]
  field_simp
  ring

private theorem mode_emod (hm : 0 < m) (u : ThetaPiece d m) (p : ℤ) :
    mode d m u p = mode d m u (p % ((d.n * m : ℕ) : ℤ)) := by
  have hp := (mode_periodic hm u).int_mul (p / ((d.n * m : ℕ) : ℤ))
    (p % ((d.n * m : ℕ) : ℤ))
  change mode d m u (p % _ + p / ((d.n * m : ℕ) : ℤ) * _) = _ at hp
  simpa only [Int.emod_add_ediv_mul] using hp

private def representative (d : Data) (μ : ℝ) (m : ℕ) (j : Fin (d.n * m)) : ℤ :=
  (j.val : ℤ) + (↑(d.n * m) : ℤ) * (⌊(μ * m - j.val) / ((d.n * m : ℕ) : ℝ)⌋ + 1)

private theorem representative_emod (j : Fin (d.n * m)) :
    representative d μ m j % ((d.n * m : ℕ) : ℤ) = (j.val : ℤ) := by
  rw [representative, Int.add_emod, Int.mul_emod, Int.emod_self, zero_mul, Int.zero_emod,
    add_zero, Int.emod_emod]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt)

private theorem representative_bounds (hm : 0 < m) (j : Fin (d.n * m)) :
    μ * m < (representative d μ m j : ℝ) ∧
      (representative d μ m j : ℝ) ≤ (μ + d.n) * m := by
  have hN : 0 < ((d.n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos d.hn hm
  have hl := (div_lt_iff₀ hN).1 (Int.lt_floor_add_one ((μ * m - j.val) / ((d.n * m : ℕ) : ℝ)))
  have hu := (le_div_iff₀ hN).1 (Int.floor_le ((μ * m - j.val) / ((d.n * m : ℕ) : ℝ)))
  constructor <;> simp only [representative, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]
  · linarith
  · push_cast at hu ⊢
    linarith

private theorem representative_unique (hm : 0 < m) (j : Fin (d.n * m)) (p : ℤ)
    (hmod : p % ((d.n * m : ℕ) : ℤ) = (j.val : ℤ)) (hl : μ * m < (p : ℝ))
    (hu : (p : ℝ) ≤ (μ + d.n) * m) : p = representative d μ m j := by
  let N := ((d.n * m : ℕ) : ℤ)
  have hN : 0 < ((d.n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos d.hn hm
  have hp : (j.val : ℤ) + N * (p / N) = p := by
    rw [← hmod, Int.emod_add_mul_ediv]
  have hpR : (j.val : ℝ) + ((d.n * m : ℕ) : ℝ) * ((p / N : ℤ) : ℝ) = (p : ℝ) := by
    exact_mod_cast hp
  have hfloor : ⌊(μ * m - j.val) / ((d.n * m : ℕ) : ℝ)⌋ = p / N - 1 := by
    rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel]
    constructor
    · apply (le_div_iff₀ hN).2
      push_cast at hpR ⊢
      linarith
    · apply (div_lt_iff₀ hN).2
      linarith
  rw [representative, hfloor, sub_add_cancel]
  exact hp.symm

theorem eq_of_wall_index (hm : 0 < m) (j : Fin (d.n * m)) {p q : ℤ}
    (hp : p % ((d.n * m : ℕ) : ℤ) = (j.val : ℤ))
    (hq : q % ((d.n * m : ℕ) : ℤ) = (j.val : ℤ))
    (hpl : μ * m < (p : ℝ)) (hpu : (p : ℝ) ≤ (μ + d.n) * m)
    (hql : μ * m < (q : ℝ)) (hqu : (q : ℝ) ≤ (μ + d.n) * m) : p = q :=
  (representative_unique hm j p hp hpl hpu).trans (representative_unique hm j q hq hql hqu).symm

private def slope (d : Data) (μ : ℝ) (m : ℕ) (j : Fin (d.n * m)) : ℚ :=
  (representative d μ m j : ℚ) / m

private theorem slope_mul (hm : 0 < m) (j : Fin (d.n * m)) :
    slope d μ m j * m = (representative d μ m j : ℚ) := by
  exact div_mul_cancel₀ _ (by exact_mod_cast hm.ne')

private theorem slope_mem (hm : 0 < m) {ss : List ℚ} (hs : IsSlopeList d μ m ss)
    (j : Fin (d.n * m)) : slope d μ m j ∈ ss := by
  have hp := representative_bounds (μ := μ) hm j
  have hR : (slope d μ m j : ℝ) * m = (representative d μ m j : ℝ) := by
    exact_mod_cast slope_mul (μ := μ) hm j
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  exact (hs.2 _).2 ⟨lt_of_mul_lt_mul_right (hp.1.trans_eq hR.symm) hmR.le,
    le_of_mul_le_mul_right (hR.trans_le hp.2) hmR,
    m, hm, le_rfl, _, slope_mul hm j⟩

private theorem wall_top_integral (c : Walls d) (hm : 0 < m) (u : ThetaPiece d m)
    (s : ℚ) (p : ℤ) (hp : s * m = (p : ℚ)) :
    (∫ x : ℝ in 0..1, coeff m (wall c s) (x : ℂ) * u.val (x : ℂ)) =
      c.entry m p * mode d m u p := by
  rw [mode, ← mul_assoc, TauCeti.twistedFourierCoeff_eq_integral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [wall, coeff_mk, hp, Int.floor_intCast, hm, true_and, ite_true]
  rw [show -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m) + p * (x : ℂ)) =
    -kappa * (d.τ * (p : ℂ)^2 / (2 * d.n * m)) + -kappa * p * (x : ℂ) by ring,
    Complex.exp_add]
  simp only [kappa, Complex.ofReal_zero, add_zero, neg_mul]
  ring

private theorem wall_top_integral_eq_zero (c : Walls d) (u : ThetaPiece d m)
    (s : ℚ) (hn : ¬∃ p : ℤ, s * m = (p : ℚ)) :
    (∫ x : ℝ in 0..1, coeff m (wall c s) (x : ℂ) * u.val (x : ℂ)) = 0 := by
  have h : ¬ (⌊s * m⌋ : ℚ) = s * m := fun e ↦ hn ⟨_, e.symm⟩
  simp [wall, h]

theorem sum_wall_top_integral (c : Walls d) (hm : 0 < m) {ss : List ℚ}
    (hs : IsSlopeList d μ m ss) (u : ThetaPiece d m) :
    (ss.map fun s ↦ ∫ x : ℝ in 0..1, coeff m (wall c s) (x : ℂ) * u.val (x : ℂ)).sum =
      wallValue c m u := by
  classical
  let S := ss.toFinset.filter fun s ↦ ∃ p : ℤ, s * m = (p : ℚ)
  let J (s : ℚ) := ∫ x : ℝ in 0..1, coeff m (wall c s) (x : ℂ) * u.val (x : ℂ)
  calc
    _ = ∑ s ∈ S, J s := by
      rw [← List.sum_toFinset J hs.1.nodup]
      exact (Finset.sum_subset (Finset.filter_subset _ _) fun s hs' hn ↦
        wall_top_integral_eq_zero c u s (fun h ↦ hn (Finset.mem_filter.mpr ⟨hs', h⟩))).symm
    _ = ∑ j : Fin (d.n * m), J (slope d μ m j) := by
      symm
      apply Finset.sum_bij (fun j _ ↦ slope d μ m j)
      · intro j _
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (slope_mem hm hs j), _, slope_mul hm j⟩
      · intro j _ l _ he
        have he' : representative d μ m j = representative d μ m l := by
          exact_mod_cast (slope_mul (μ := μ) hm j).symm.trans
            ((congrArg (fun s : ℚ ↦ s * m) he).trans (slope_mul (μ := μ) hm l))
        apply Fin.ext
        exact_mod_cast (representative_emod (μ := μ) j).symm.trans
          ((congrArg (fun p ↦ p % ((d.n * m : ℕ) : ℤ)) he').trans (representative_emod (μ := μ) l))
      · intro s hsS
        obtain ⟨hsMem, p, hp⟩ := Finset.mem_filter.mp hsS
        obtain ⟨hl, hu, _⟩ := (hs.2 s).1 (List.mem_toFinset.mp hsMem)
        have hN : (0 : ℤ) < ((d.n * m : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos d.hn hm
        have hnr := Int.emod_nonneg p hN.ne'
        have hlt : (p % ((d.n * m : ℕ) : ℤ)).toNat < d.n * m := by
          have h := Int.emod_lt_of_pos p hN
          rw [← Int.toNat_of_nonneg hnr] at h
          exact_mod_cast h
        let j : Fin (d.n * m) := ⟨_, hlt⟩
        have hj : (j.val : ℤ) = p % ((d.n * m : ℕ) : ℤ) := Int.toNat_of_nonneg hnr
        have hpR : (s : ℝ) * m = (p : ℝ) := by exact_mod_cast hp
        have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
        have he := representative_unique hm j p hj.symm
          ((mul_lt_mul_of_pos_right hl hmR).trans_eq hpR)
          (hpR.symm.trans_le (mul_le_mul_of_nonneg_right hu hmR.le))
        exact ⟨j, Finset.mem_univ _, mul_right_cancel₀ (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0)
          ((slope_mul (μ := μ) hm j).trans (by rw [← he, hp]))⟩
      · intro j _
        rfl
    _ = _ := by
      rw [wallValue, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [J]
      rw [wall_top_integral c hm u _ _ (slope_mul hm j), mode_emod hm,
        representative_emod (μ := μ)]
      have hentry : c.entry m (representative d μ m j) = c m j := by
        rw [Walls.entry, representative_emod (μ := μ)]
        simp [j.isLt]
      rw [hentry, mode, LinearMap.smul_apply, Module.Basis.coord_apply,
        TauCeti.thetaSectionsBasis_repr_apply, smul_eq_mul]
      conv_rhs => rw [div_eq_mul_inv, ← Complex.exp_neg, mul_assoc]
      congr 2
      push_cast
      ring_nf

end FormalNeighborhoods
