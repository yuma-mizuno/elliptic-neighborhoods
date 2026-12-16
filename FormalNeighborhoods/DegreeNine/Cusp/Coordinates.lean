module

public import FormalNeighborhoods.DegreeNine.Cusp.Matrix
public import FormalNeighborhoods.DegreeNine.Cusp.Mode.Bounds
public import FormalNeighborhoods.DegreeNine.Wall.Modes

/-!
# Normalized coordinates for the cusp bracket matrix

A selected pair of theta modes determines the normalization of each row.
The normalized Gaussians organize contributing modes by residue classes and
give the width of the cusp coordinate used by the matrix.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open FormalNeighborhoods

/-- The representative in `Fin n` of an integer residue modulo a positive modulus. -/
def residueIndexOf (n : ℕ) [NeZero n] (t : ℤ) : Fin n :=
  (ZMod.finEquiv n).symm (t : ZMod n)

/-- The integer value of the residue representative is the Euclidean remainder. -/
theorem residueIndexOf_val (n : ℕ) [NeZero n] (t : ℤ) :
    ((residueIndexOf n t).val : ℤ) = t % n := by
  rw [residueIndexOf, ZMod.finEquiv_symm_val, ZMod.val_intCast]

private theorem residueIndexOf_iff (n : ℕ) [NeZero n] (x t : ℤ) :
    x % n = (residueIndexOf n t).val ↔ ∃ u : ℤ, x = t+(n : ℤ)*u := by
  rw [residueIndexOf_val]
  change x ≡ t [ZMOD n] ↔ _
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨-u, by linarith⟩
  · rintro ⟨u, hu⟩
    exact ⟨-u, by linarith⟩

private theorem cuspRowColumn_iff {m : ℕ} [NeZero (9*m)] (p j : Fin (9*m)) (h : ℤ) :
    cuspRowColumn p h = j ↔ ∃ v : ℤ, (j.val : ℤ) = p.val+9*h+9*(m : ℤ)*v := by
  have hcast : ((ZMod.finEquiv (9*m)) j : ZMod (9*m)) = (j.val : ZMod (9*m)) := by
    have h := ZMod.finEquiv_symm_val ((ZMod.finEquiv (9*m)) j)
    rw [RingEquiv.symm_apply_apply] at h
    rw [h, ZMod.natCast_zmod_val]
  rw [cuspRowColumn, ← (ZMod.finEquiv (9*m)).injective.eq_iff, RingEquiv.apply_symm_apply, hcast]
  have he := ZMod.intCast_eq_intCast_iff_dvd_sub ((p.val : ℤ)+9*h) (j.val : ℤ) (9*m)
  push_cast at he
  rw [he]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, by linarith⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by linarith⟩

private theorem cuspRow_r_delta (m : ℕ) (hm : 0 < m) (p : ℕ) :
    (m : ℤ)*((p/m : ℕ)+1 : ℤ) - p = cuspRowDifference m p := by
  have hmod := Nat.mod_lt p hm
  have hdiv := Nat.mod_add_div p m
  have hEq : m*(p/m+1)-p = cuspRowDifference m p := by
    unfold cuspRowDifference
    rw [Nat.mul_add, mul_one]
    omega
  have hle : p ≤ m*(p/m+1) := by
    rw [Nat.mul_add, mul_one]
    omega
  have h := congrArg (fun n : ℕ ↦ (n : ℤ)) hEq
  push_cast [Nat.cast_sub hle] at h
  exact h

private def convolutionIndices (m : ℕ) [NeZero (9*(m-1))] (P K r : ℤ) : Set ℤ :=
  {x | x % 9 = (residueIndexOf 9 r).val ∧
    (K-x) % (↑(9*(m-1) : ℕ) : ℤ) = (residueIndexOf (9*(m-1)) (P-r)).val}

private theorem convolutionIndices_iff {m : ℕ} [NeZero (9*(m-1))] (hm : 2 ≤ m)
    {P K r x : ℤ} :
    x ∈ convolutionIndices m P K r ↔
      ∃ u v : ℤ, x = r+9*u ∧ K-x = P-r+9*((m : ℤ)-1)*v := by
  change (x % 9 = (residueIndexOf 9 r).val ∧
    (K-x) % (↑(9*(m-1) : ℕ) : ℤ) = (residueIndexOf (9*(m-1)) (P-r)).val) ↔ _
  have hm' : 1 ≤ m := by omega
  rw [residueIndexOf_iff (9*(m-1)) (K-x) (P-r)]
  have h9 := residueIndexOf_iff 9 x r
  norm_num at h9
  rw [h9]
  push_cast [Nat.cast_sub hm']
  tauto

private def convolutionReindex {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) (p j : Fin (9*m)) (r : ℤ) :
    {h : ℤ // cuspRowColumn p h = j} ≃ convolutionIndices m p.val j.val r := by
  let v (h : ℤ) := ((j.val : ℤ)-p.val-9*h)/(9*(m : ℤ))
  have hv (h : ℤ) (hh : cuspRowColumn p h = j) :
      (j.val : ℤ) = p.val+9*h+9*(m : ℤ)*v h := by
    obtain ⟨v', hEq⟩ := (cuspRowColumn_iff p j h).mp hh
    have hD : 0 < 9*(m : ℤ) := by positivity
    rw [show v h = v' by
      dsimp [v]
      rw [show (j.val : ℤ)-p.val-9*h = 9*(m : ℤ)*v' by linarith, mul_comm, Int.mul_ediv_cancel _ hD.ne']]
    exact hEq
  let f (h : {h : ℤ // cuspRowColumn p h = j}) : convolutionIndices m p.val j.val r :=
    ⟨r+9*(h.val+v h.val), (convolutionIndices_iff hm).mpr
      ⟨h.val+v h.val, v h.val, rfl, by linarith [hv h.val h.property]⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro h q he
    have hV := congrArg Subtype.val he
    change r+9*(h.val+v h.val) = r+9*(q.val+v q.val) at hV
    have he' : h.val + v h.val = q.val + v q.val := by linarith
    have lm := hv h.val h.property
    have rm := hv q.val q.property
    have hm' : 1 < (m : ℤ) := by exact_mod_cast (by omega : 1 < m)
    apply Subtype.ext
    by_contra hne
    have h0 : v h.val - v q.val ≠ 0 := by
      intro hz
      exact hne (by linarith)
    have h1 : (9*((m : ℤ)-1)) * (v h.val-v q.val) = 0 := by
      linear_combination rm-lm-9*he'
    exact h0 ((mul_eq_zero.mp h1).resolve_left (by omega))
  · intro x
    obtain ⟨u, v', hx, hx'⟩ := (convolutionIndices_iff hm).mp x.property
    have hJ : (j.val : ℤ) = p.val+9*(u-v')+9*(m : ℤ)*v' := by linarith
    have hh := (cuspRowColumn_iff p j (u-v')).mpr ⟨v', hJ⟩
    refine ⟨⟨u-v', hh⟩, Subtype.ext ?_⟩
    change r+9*(u-v'+v (u-v')) = x.val
    have hV := hv (u-v') hh
    have hD : (9*(m : ℤ)) ≠ 0 := by positivity
    have he : v (u-v') = v' := mul_left_cancel₀ hD (by linarith)
    rw [he, sub_add_cancel, hx]

/-- The first coordinate of the basis pair in the selected obstruction row. -/
def cuspRowFirstMode (m p : ℕ) : ℤ := (p/m : ℕ)+1

/-- The width of the ramified cusp coordinate in which the height-`m` bracket matrix has
integral quadratic exponents. -/
def cuspWidth (m ramification : ℕ) : ℝ := 18*m*((m : ℝ)-1)*ramification

/-- The leading Gaussian term in a selected bracket row, including its bracket multiplier.
Dividing by it normalizes the right-hand side. -/
def cuspRowScale (τ : ℂ) (m p : ℕ) : ℂ :=
  (cuspRowDifference m p : ℂ) *
    Complex.exp (kappa * τ * (cuspRowDifference m p : ℂ)^2 / (18*m*((m : ℂ)-1)))

theorem cuspRowScale_ne_zero (τ : ℂ) {m : ℕ} (hm : 2 ≤ m) (p : ℕ) :
    cuspRowScale τ m p ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (cuspRowDifference_pos (by omega : 0 < m) p).ne')
    (Complex.exp_ne_zero _)

private theorem reindexed_delta {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) (p j : Fin (9*m)) (h : {h : ℤ // cuspRowColumn p h = j}) :
    (m : ℤ) * (convolutionReindex hm p j (cuspRowFirstMode m p.val) h).val - (j.val : ℤ) =
      (cuspRowDifference m p.val : ℤ)+9*((m : ℤ)-1)*h.val := by
  let v : ℤ := ((j.val : ℤ)-p.val-9*h.val)/(9*(m : ℤ))
  have hv : (j.val : ℤ) = p.val+9*h.val+9*(m : ℤ)*v := by
    obtain ⟨v', hEq⟩ := (cuspRowColumn_iff p j h.val).mp h.property
    have hD : 0 < 9*(m : ℤ) := by positivity
    rw [show v = v' by
      dsimp [v]
      rw [show (j.val : ℤ)-p.val-9*h.val = 9*(m : ℤ)*v' by linarith, mul_comm, Int.mul_ediv_cancel _ hD.ne']]
    exact hEq
  change (m : ℤ)*(cuspRowFirstMode m p.val+9*(h.val+v))-(j.val : ℤ) = _
  unfold cuspRowFirstMode
  exact by linear_combination cuspRow_r_delta m (by omega) p.val - hv

private theorem rowExponent_nonneg {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (h : ℤ) :
    0 ≤ ((cuspRowDifference m p : ℤ)+9*((m : ℤ)-1)*h)^2-(cuspRowDifference m p : ℤ)^2 := by
  by_cases hh : h = 0
  · simp [hh]
  · have H := selected_row_higher_exponent_pos hm (cuspRowDifference_le m p) hh
    exact_mod_cast sub_nonneg.mpr H.le

private theorem normalized_mode_term {τ : ℂ} {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))]
    (hm : 2 ≤ m) (p j : Fin (9*m)) {L : ℕ} (hL : 0 < L)
    (h : {h : ℤ // cuspRowColumn p h = j}) :
    let b := m-1
    let x := (convolutionReindex hm p j (cuspRowFirstMode m p.val) h).val
    let K := (j.val : ℤ)
    (((b : ℂ)*x - (K-x : ℤ)) *
      (Complex.exp (kappa * (τ * (x : ℂ)^2/18)) *
        Complex.exp (kappa * (τ * ((K-x : ℤ) : ℂ)^2/(18*b))))) /
      gaussian τ (9*m) j.val / cuspRowScale τ m p.val =
      (cuspRowWeight p j h.val : ℂ) *
        Function.Periodic.qParam (cuspWidth m L) τ ^ cuspRowExponent m p.val L h.val := by
  intro b x K
  have hb : (0 : ℂ) ≠ b := by
    have hN : b ≠ 0 := by omega
    exact (Nat.cast_ne_zero.mpr hN).symm
  have hb' : (b : ℂ) = (m : ℂ)-1 := by
    have hN : 1 ≤ m := by omega
    change ((m-1 : ℕ) : ℂ) = (m : ℂ)-1
    rw [Nat.cast_sub hN, Nat.cast_one]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let Δ := (cuspRowDifference m p.val : ℂ)
  have hx : (m : ℂ)*(x : ℂ)-(K : ℂ) = Δ+9*((m : ℂ)-1)*(h.val : ℂ) := by
    have hC := congrArg (fun z : ℤ ↦ (z : ℂ)) (reindexed_delta hm p j h)
    push_cast at hC
    exact hC
  have hLin : (b : ℂ)*(x : ℂ)-((K-x : ℤ) : ℂ) = Δ+9*((m : ℂ)-1)*(h.val : ℂ) := by
    push_cast
    rw [hb']
    linear_combination hx
  have hQuad : (x : ℂ)^2/18 + ((K-x : ℤ) : ℂ)^2/(18*b) - (K : ℂ)^2/(18*m) =
      ((m : ℂ)*(x : ℂ)-(K : ℂ))^2/(18*m*b) := by
    push_cast
    have he : (m : ℂ) = (b : ℂ)+1 := by linear_combination -hb'
    rw [he]
    have hbp : (b : ℂ)+1 ≠ 0 := he ▸ hm'
    field_simp [hb.symm, hbp]
    ring
  have hExp : Function.Periodic.qParam (cuspWidth m L) τ ^ cuspRowExponent m p.val L h.val =
      Complex.exp (kappa*τ*(((Δ+9*((m : ℂ)-1)*(h.val : ℂ))^2-Δ^2)/(18*m*b))) := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    have hNat := congrArg (fun z : ℤ ↦ (z : ℂ)) (Int.toNat_of_nonneg (rowExponent_nonneg hm p.val h.val))
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_pow, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_one] at hNat
    unfold cuspWidth cuspRowExponent
    push_cast
    rw [hNat, ← hb']
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    unfold kappa
    dsimp [Δ]
    field_simp
  rw [hLin, gaussian_eq, cuspRowScale, cuspRowWeight, ite_eq_left h.property, hExp]
  push_cast
  change _ / (Δ * Complex.exp _) = _
  rw [← hb', ← Complex.exp_add]
  have hNorm : Complex.exp (kappa * (τ * (x : ℂ)^2/18) + kappa * (τ * ((K-x : ℤ) : ℂ)^2/(18*b))) /
      Complex.exp (kappa * τ * (K : ℂ)^2/(18*m)) =
      Complex.exp (kappa * τ * ((Δ+9*((m : ℂ)-1)*(h.val : ℂ))^2/(18*m*b))) := by
    rw [← Complex.exp_sub, ← hx]
    congr 1
    linear_combination (kappa*τ)*hQuad
  rw [show (2 : ℂ)*(9*(m : ℂ)) = 18*m by ring]
  simp only [Int.cast_sub] at hNorm
  have hNorm' : Complex.exp (kappa * (τ * (x : ℂ)^2/18) + kappa * (τ * ((K : ℂ)-x)^2/(18*b))) /
      Complex.exp (kappa * τ * (j.val : ℂ)^2/(18*m)) =
      Complex.exp (kappa * τ * ((Δ+9*(b : ℂ)*(h.val : ℂ))^2/(18*m*b))) := by
    rw [hb']
    simpa only [K, Int.cast_natCast, hb'] using hNorm
  rw [mul_div_assoc, hNorm', mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  dsimp [Δ]
  ring

/-- The monomial-sum matrix used at the cusp agrees entrywise with the
Gaussian-normalized Fourier coordinates of the selected theta brackets. -/
theorem cuspMatrix_eq_bracket_coordinate {τ : ℂ} (hτ : 0 < τ.im)
    {m : ℕ} [NeZero (9*m)] [NeZero (9*(m-1))] (hm : 2 ≤ m)
    (p j : Fin (9*m)) {L : ℕ} (hL : 0 < L) :
    let b := m-1
    let r := cuspRowFirstMode m p.val
    let i := residueIndexOf (9*1) r
    let l := residueIndexOf (9*b) ((p.val : ℤ)-r)
    cuspMatrix L (Function.Periodic.qParam (cuspWidth m L) τ) p j =
      TauCeti.twistedFourierCoeff 0
        (bracket 1 b (sigma (data τ hτ) 1 i).val (sigma (data τ hτ) b l).val) j.val /
          gaussian τ (9*m) j.val / cuspRowScale τ m p.val := by
  intro b r i l
  let d := data τ hτ
  let P := (p.val : ℤ)
  let K := (j.val : ℤ)
  let S := convolutionIndices m P K r
  let F (x : ℤ) := (((b : ℂ)*x - (K-x : ℤ)) *
    (Complex.exp (kappa * (τ * (x : ℂ)^2/18)) *
      Complex.exp (kappa * (τ * ((K-x : ℤ) : ℂ)^2/(18*b))))) /
    gaussian τ (9*m) j.val / cuspRowScale τ m p.val
  have hCoeff := (sigma_bracket_coefficient d 1 b i l K).mul_right
    (gaussian τ (9*m) j.val)⁻¹ |>.mul_right (cuspRowScale τ m p.val)⁻¹
  have hSum : HasSum (S.indicator F)
      (TauCeti.twistedFourierCoeff 0 (bracket 1 b (sigma d 1 i).val (sigma d b l).val) K /
        gaussian τ (9*m) j.val / cuspRowScale τ m p.val) := by
    simp only [← div_eq_mul_inv] at hCoeff
    refine hCoeff.congr_fun fun x ↦ ?_
    let c₁ := x % (↑(9*1 : ℕ) : ℤ) = (i.val : ℤ)
    let c₂ := (K-x) % (↑(9*b : ℕ) : ℤ) = (l.val : ℤ)
    have hS : x ∈ S ↔ c₁ ∧ c₂ := Iff.rfl
    have hT₁ : thetaTerm d 1 i 0 x = if c₁ then Complex.exp (kappa * (τ * (x : ℂ)^2/18)) else 0 := by
      rw [thetaTerm]
      change (if c₁ then _ else _) = _
      split_ifs
      · congr 1
        norm_num [d, data]
      · rfl
    have hT₂ : thetaTerm d b l 0 (K-x) =
        if c₂ then Complex.exp (kappa * (τ * ((K-x : ℤ) : ℂ)^2/(18*b))) else 0 := by
      rw [thetaTerm]
      change (if c₂ then _ else _) = _
      split_ifs
      · congr 1
        norm_num [d, data]
      · rfl
    rw [Set.indicator, hT₁, hT₂]
    simp only [hS]
    by_cases h1 : c₁ <;> by_cases h2 : c₂ <;> simp [h1,h2,F,div_eq_mul_inv]
  rw [← hasSum_subtype_iff_indicator] at hSum
  have hR := (convolutionReindex hm p j r).hasSum_iff.mpr hSum
  let T (h : ℤ) := (cuspRowWeight p j h : ℂ) *
    Function.Periodic.qParam (cuspWidth m L) τ ^ cuspRowExponent m p.val L h
  let A : Set ℤ := {h | cuspRowColumn p h = j}
  have hR' : HasSum (T ∘ Subtype.val : A → ℂ)
      (TauCeti.twistedFourierCoeff 0 (bracket 1 b (sigma d 1 i).val (sigma d b l).val) K /
        gaussian τ (9*m) j.val / cuspRowScale τ m p.val) := by
    refine hR.congr_fun fun h ↦ ?_
    exact (normalized_mode_term (τ := τ) hm p j hL h).symm
  rw [hasSum_subtype_iff_indicator] at hR'
  refine (hR'.congr_fun fun h ↦ ?_).tsum_eq
  by_cases hh : cuspRowColumn p h = j
  · simp [A, hh, T]
  · simp [A, T, cuspRowWeight, hh]

end DegreeNine
