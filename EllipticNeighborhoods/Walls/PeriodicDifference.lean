module

public import EllipticNeighborhoods.Walls.NormalForm
public import EllipticNeighborhoods.Walls.Slopes

public import Mathlib.Analysis.Complex.Periodic

/-! The degree splitting for periodic entire functions on the covering plane. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open Function PowerSeries

private theorem qParam_one (z : ℂ) : Periodic.qParam 1 z = Complex.exp (kappa * z) := by
  simp [Periodic.qParam, kappa]

private theorem exp_kappa_surjective {x : ℂ} (hx : x ≠ 0) :
    ∃ z : ℂ, Complex.exp (kappa * z) = x := by
  refine ⟨Periodic.invQParam 1 x, ?_⟩
  rw [← qParam_one, Periodic.qParam_right_inv one_ne_zero hx]

private theorem exp_kappa_periodic : Periodic (fun z : ℂ ↦ Complex.exp (kappa * z)) 1 := by
  intro z
  have h := Complex.exp_int_mul_two_pi_mul_I 1
  have hk : Complex.exp kappa = 1 := by simpa only [kappa, Int.cast_one, one_mul] using h
  change Complex.exp (kappa * (z + 1)) = _
  rw [mul_add, mul_one, Complex.exp_add, hk, mul_one]

private theorem cuspFunction_differentiableOn {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hp : Periodic F 1) : DifferentiableOn ℂ (Periodic.cuspFunction 1 F) {0}ᶜ := by
  intro x hx
  obtain ⟨z, rfl⟩ := exp_kappa_surjective hx
  rw [← qParam_one]
  exact (Periodic.differentiableAt_cuspFunction one_ne_zero (by simpa using hp) (hF z)).differentiableWithinAt

/-- Laurent coefficients of the periodic function, in the `x^{-j}` convention. -/
@[expose] def periodicLaurentCoeff (F : ℂ → ℂ) (j : ℤ) : ℂ :=
  TauCeti.circleLaurentCoeff (Periodic.cuspFunction 1 F) 0 1 (-j)

theorem periodicLaurentCoeff_summable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hp : Periodic F 1) : LaurentSummable (periodicLaurentCoeff F) :=
  laurentSummable_coefficients (cuspFunction_differentiableOn hF hp)

theorem periodicLaurentCoeff_sum {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hp : Periodic F 1) (z : ℂ) :
    laurentSum (periodicLaurentCoeff F) (Complex.exp (kappa * z)) = F z := by
  unfold periodicLaurentCoeff
  rw [laurentSum_coefficients (cuspFunction_differentiableOn hF hp) (Complex.exp_ne_zero _),
    ← qParam_one]
  exact Periodic.eq_cuspFunction one_ne_zero (by simpa using hp) z

theorem LaurentSummable.entire_periodic_sum {r : ℤ → ℂ} (hr : LaurentSummable r) :
    Differentiable ℂ (fun z ↦ laurentSum r (Complex.exp (kappa * z))) ∧
      Periodic (fun z ↦ laurentSum r (Complex.exp (kappa * z))) 1 := by
  constructor
  · intro z
    have h₀ : DifferentiableAt ℂ (laurentSum r) (Complex.exp (kappa * z)) :=
      (hr.differentiableOn_sum _ (Complex.exp_ne_zero _)).differentiableAt
        (isClosed_singleton.isOpen_compl.mem_nhds (Complex.exp_ne_zero _))
    have h₁ : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (kappa * w)) z := by fun_prop
    exact h₀.comp z h₁
  · exact exp_kappa_periodic.comp (laurentSum r)

private theorem periodic_coefficients_equation {d : Data} {m : ℕ} [NeZero (d.n * m)]
    (hm : 0 < m) {R K : ℂ → ℂ} (hR : Differentiable ℂ R) (hRp : Periodic R 1)
    (hK : Differentiable ℂ K) (hKp : Periodic K 1) {cut : Fin (d.n * m) → ℤ}
    {a : Fin (d.n * m) → ℂ}
    (heq : ∀ z, R z + K z - d.factor (0, 1) z ^ m * K (z + d.τ) =
      laurentSum (wallPart (d.n * m) (normalizingGaussian d m) cut a) (Complex.exp (kappa * z))) :
    DegreeSplit (d.n * m) (periodicLaurentCoeff R) (normalizingGaussian d m) cut
      (a, periodicLaurentCoeff K) := by
  let r := periodicLaurentCoeff R
  let k := periodicLaurentCoeff K
  let w := wallPart (d.n * m) (normalizingGaussian d m) cut a
  let a' : ℤ → ℂ := fun j ↦ r j + k j - degreeDeckCoeff d m k j - w j
  have hr := periodicLaurentCoeff_summable hR hRp
  have hk := periodicLaurentCoeff_summable hK hKp
  have hw := LaurentSummable.of_finiteSupport
    (wallPart_finiteSupport (d.n * m) (normalizingGaussian d m) cut a)
  have hsum (x : ℂ) (hx : x ≠ 0) : HasSum (fun j : ℤ ↦ a' j * x ^ (-j)) 0 := by
    obtain ⟨z, rfl⟩ := exp_kappa_surjective hx
    have hs := (((hr.summable_at hx).hasSum.add (hk.summable_at hx).hasSum).sub
      (hasSum_degreeDeck d m hk z)).sub (hw.summable_at hx).hasSum
    have hz : laurentSum r (Complex.exp (kappa * z)) +
          laurentSum k (Complex.exp (kappa * z)) -
          d.factor (0, 1) z ^ m * laurentSum k (Complex.exp (kappa * (z + d.τ))) -
          laurentSum w (Complex.exp (kappa * z)) = 0 := by
      simp only [r, k, w, periodicLaurentCoeff_sum hR hRp, periodicLaurentCoeff_sum hK hKp, heq,
        sub_self]
    rw [← hz]
    exact hs.congr_fun fun j ↦ by simp only [a', sub_mul, add_mul]; rfl
  have hLaurent : TauCeti.HasLaurentSeriesOnAnnulus (fun _ : ℂ ↦ (0 : ℂ))
      (fun j ↦ a' (-j)) 0 0 ⊤ := by
    apply TauCeti.hasLaurentSeriesOnAnnulus_of_hasSum
    intro x hx
    have hh := (Equiv.neg ℤ).hasSum_iff.mpr (hsum x hx)
    change HasSum (fun j : ℤ ↦ a' (-j) * x ^ (-(-j))) 0 at hh
    simpa only [sub_zero, smul_eq_mul, neg_neg, mul_comm] using hh
  have hZero : TauCeti.HasLaurentSeriesOnAnnulus (fun _ : ℂ ↦ (0 : ℂ)) 0 0 0 ⊤ := by
    apply TauCeti.hasLaurentSeriesOnAnnulus_of_hasSum
    intro x hx
    simp only [Pi.zero_apply, smul_zero]
    exact hasSum_zero
  have hcoeff (j : ℤ) : a' j = 0 := by
    have hh := congrFun (hLaurent.coeff_unique hZero) (-j)
    simpa only [neg_neg, Pi.zero_apply] using hh
  refine ⟨hk, fun i j ↦ ?_⟩
  let p := residueIndex (d.n * m) i j
  have hp : residueIndex (d.n * m) i (j - 1) = p - (d.n * m : ℕ) := by
    change (j - 1) * (d.n * m : ℕ) + i.val = (j * (d.n * m : ℕ) + i.val) - (d.n * m : ℕ)
    ring
  have hσ := normalizingGaussian_shift d hm (p - (d.n * m : ℕ))
  rw [sub_add_cancel] at hσ
  have hσ' : normalizingGaussian d m p *
      Complex.exp (-(kappa * d.τ) * ((p : ℂ) - (d.n * m : ℂ) / 2)) =
        normalizingGaussian d m (p - (d.n * m : ℕ)) := by
    convert hσ using 3
    push_cast
    ring
  have hW : normalizingGaussian d m p * w p = if j = cut i then a i else 0 := by
    change normalizingGaussian d m p * wallPart (d.n * m) (normalizingGaussian d m) cut a
      (residueIndex (d.n * m) i j) = _
    rw [wallPart_residueIndex]
    split_ifs
    · rw [← mul_div_assoc, mul_div_cancel_left₀ _ (normalizingGaussian_ne_zero _ _ _)]
    · rw [mul_zero]
  have hc : k p - degreeDeckCoeff d m k p = w p - r p := by
    have hh := hcoeff p
    dsimp only [a'] at hh
    linear_combination hh
  have hd := congrArg (fun x ↦ normalizingGaussian d m p * x) hc
  simp only [mul_sub] at hd
  rw [degreeDeckCoeff, ← mul_assoc, hσ', hW, ← hp] at hd
  exact hd

/-- The unique Laurent wall entries and entire periodic potential at a fixed degree,
with the wall term expressed in its Laurent basis. -/
theorem split_degree_periodic_laurent (d : Data) (m : ℕ) (hm : 0 < m) (cut : Fin (d.n * m) → ℤ)
    (R : ℂ → ℂ) (hR : Differentiable ℂ R) (hRp : Periodic R 1) :
    letI : NeZero (d.n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos d.hn hm)⟩
    ∃! aK : (Fin (d.n * m) → ℂ) × (ℂ → ℂ),
      Differentiable ℂ aK.2 ∧ Periodic aK.2 1 ∧
        ∀ z, R z + aK.2 z - d.factor (0, 1) z ^ m * aK.2 (z + d.τ) =
          laurentSum (wallPart (d.n * m) (normalizingGaussian d m) cut aK.1) (Complex.exp (kappa * z)) := by
  let _ : NeZero (d.n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos d.hn hm)⟩
  let r := periodicLaurentCoeff R
  have hr := periodicLaurentCoeff_summable hR hRp
  obtain ⟨⟨a, k⟩, hk, hu⟩ := split_degree_gaussian d m hm r cut hr
  let K : ℂ → ℂ := fun z ↦ laurentSum k (Complex.exp (kappa * z))
  have hK := hk.1.entire_periodic_sum
  refine ⟨⟨a, K⟩, ⟨hK.1, hK.2, ?_⟩, ?_⟩
  · intro z
    have h := hk.function_equation hm hr z
    rw [periodicLaurentCoeff_sum hR hRp] at h
    change _ = _ at h
    linear_combination h
  · rintro ⟨a', K'⟩ ⟨hK', hKp', hK_eq⟩
    have h := hu (a', periodicLaurentCoeff K')
      (periodic_coefficients_equation hm hR hRp hK' hKp' hK_eq)
    refine Prod.ext (congrArg (fun x : (Fin (d.n * m) → ℂ) × (ℤ → ℂ) ↦ x.1) h) (funext fun z ↦ ?_)
    rw [← periodicLaurentCoeff_sum hK' hKp' z]
    exact congrArg (fun v ↦ laurentSum v (Complex.exp (kappa * z))) (congrArg Prod.snd h)

theorem laurentSum_wallPart (n : ℕ) [NeZero n] (w : ℤ → ℂ) (cut : Fin n → ℤ) (a : Fin n → ℂ)
    (x : ℂ) :
    laurentSum (wallPart n w cut a) x =
      ∑ i : Fin n, (a i / w (residueIndex n i (cut i))) * x ^ (-residueIndex n i (cut i)) := by
  classical
  let e (i : Fin n) : ℤ := residueIndex n i (cut i)
  have he : Injective e := by
    intro i j h
    exact congrArg Prod.snd ((Int.divModEquiv n).symm.injective h)
  rw [laurentSum, tsum_eq_sum (s := Finset.univ.image e)]
  · rw [Finset.sum_image he.injOn]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e, wallPart_residueIndex]
  · intro j hj
    have hne : (Int.divModEquiv n j).1 ≠ cut (Int.divModEquiv n j).2 := by
      intro hq
      apply hj
      refine Finset.mem_image.mpr ⟨(Int.divModEquiv n j).2, Finset.mem_univ _, ?_⟩
      change (Int.divModEquiv n).symm (cut (Int.divModEquiv n j).2, (Int.divModEquiv n j).2) = j
      rw [← hq, Prod.mk.eta, Equiv.symm_apply_apply]
    simp only [wallPart, ite_eq_right hne, zero_mul]

private theorem wall_entry_residueIndex (d : Data) (m : ℕ) [NeZero (d.n * m)]
    (_hm : 0 < m) (h : Walls d) (i : Fin (d.n * m)) (p : ℤ) :
    h.entry m (residueIndex (d.n * m) i p) = h m i := by
  have hi₀ : (0 : ℤ) ≤ i.val := Int.natCast_nonneg _
  have hi₁ : (i.val : ℤ) < (d.n * m : ℕ) := by exact_mod_cast i.isLt
  have hmod : residueIndex (d.n * m) i p % (d.n * m : ℕ) = i.val := by
    change (p * (d.n * m : ℕ) + i.val) % (d.n * m : ℕ) = i.val
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hi₀ hi₁]
  rw [Walls.entry, hmod, Int.toNat_natCast, dite_eq_left i.isLt]

private theorem wall_term_at_residueIndex (d : Data) (m : ℕ) [NeZero (d.n * m)]
    (hm : 0 < m) (h : Walls d) (i : Fin (d.n * m)) (j : ℤ) (s : ℚ)
    (hs : s * m = (residueIndex (d.n * m) i j : ℚ)) (z : ℂ) (b : ℂ) :
    b * coeff m (wall h s) z =
      (b * h m i / normalizingGaussian d m (residueIndex (d.n * m) i j)) *
        Complex.exp (kappa * z) ^ (-residueIndex (d.n * m) i j) := by
  let p := residueIndex (d.n * m) i j
  have hp : (⌊s * m⌋ : ℤ) = p := by simp [p, hs]
  rw [wall, coeff_mk, hp, ite_eq_left ⟨hm, hs.symm⟩, wall_entry_residueIndex d m hm]
  conv_rhs =>
    rw [normalizingGaussian, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_mul_intCast,
      mul_assoc (b * h m i), ← Complex.exp_add]
  rw [← mul_assoc b]
  congr 2
  push_cast
  ring

/-- The finite ordered slope list gives each nonzero wall coefficient in the given
degree exactly once, with the lift of each residue prescribed by the cut. -/
theorem wallPart_eval_slopes (d : Data) (μ : ℝ) (M m : ℕ) [NeZero (d.n * m)]
    (hm : 0 < m) (hmM : m ≤ M) {ss : List ℚ} (hss : IsSlopeList d μ M ss)
    (h : Walls d) (z : ℂ) (b : ℂ) :
    laurentSum (wallPart (d.n * m) (normalizingGaussian d m) (slopeCut d m μ) (fun i ↦ b * h m i))
        (Complex.exp (kappa * z)) = ∑ s ∈ ss.toFinset, b * coeff m (wall h s) z := by
  classical
  let slope (i : Fin (d.n * m)) : ℚ := (residueIndex (d.n * m) i (slopeCut d m μ i) : ℚ) / m
  have hm₀ : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmul (i : Fin (d.n * m)) :
      slope i * m = (residueIndex (d.n * m) i (slopeCut d m μ i) : ℚ) :=
    div_mul_cancel₀ _ hm₀
  have hcast (i : Fin (d.n * m)) :
      (slope i : ℝ) = (residueIndex (d.n * m) i (slopeCut d m μ i) : ℝ) / m := by
    simp only [slope, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  have hsI (i : Fin (d.n * m)) : slope i ∈ ss := by
    have ht := (slopeCut_spec d m hm μ i _).mp rfl
    exact (hss.2 (slope i)).mpr ⟨hcast i ▸ ht.1, hcast i ▸ ht.2,
      m, hm, hmM, _, hmul i⟩
  have hinj : Injective slope := by
    intro i k hh
    have hq := (hmul i).symm.trans ((congrArg (fun t : ℚ ↦ t * m) hh).trans (hmul k))
    have hp : residueIndex (d.n * m) i (slopeCut d m μ i) =
        residueIndex (d.n * m) k (slopeCut d m μ k) := by exact_mod_cast hq
    exact congrArg Prod.snd ((Int.divModEquiv (d.n * m)).symm.injective hp)
  have hmem {s : ℚ} (hs : s ∈ ss) {p : ℤ} (hp : s * m = (p : ℚ)) :
      ∃ i, slope i = s := by
    let e := Int.divModEquiv (d.n * m)
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective p
    have hq : s = (residueIndex (d.n * m) i j : ℚ) / m := (eq_div_iff hm₀).2 hp
    have hq' : (s : ℝ) = (residueIndex (d.n * m) i j : ℝ) / m := by exact_mod_cast hq
    have hs' := (hss.2 s).mp hs
    rw [hq'] at hs'
    have hj := (slopeCut_spec d m hm μ i j).mpr ⟨hs'.1, hs'.2.1⟩
    exact ⟨i, by rw [hq, hj]⟩
  have hsum : ∑ s ∈ Finset.univ.image slope, b * coeff m (wall h s) z =
      ∑ i : Fin (d.n * m), b * coeff m (wall h (slope i)) z :=
    Finset.sum_image hinj.injOn
  calc
    _ = ∑ i : Fin (d.n * m), b * coeff m (wall h (slope i)) z := by
      rw [laurentSum_wallPart]
      apply Finset.sum_congr rfl
      intro i _
      exact (wall_term_at_residueIndex d m hm h i (slopeCut d m μ i) (slope i) (hmul i) z b).symm
    _ = ∑ s ∈ Finset.univ.image slope, b * coeff m (wall h s) z := hsum.symm
    _ = _ := by
      refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hs' ↦ ?_)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
        exact List.mem_toFinset.mpr (hsI i)
      · have hnot : ¬ ∃ p : ℤ, s * m = (p : ℚ) := by
          rintro ⟨p, hp⟩
          obtain ⟨i, hsi⟩ := hmem (List.mem_toFinset.mp hs) hp
          exact hs' (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hsi⟩)
        simp only [wall, coeff_mk]
        split_ifs with htest
        · exact (hnot ⟨_, htest.2.symm⟩).elim
        · rw [mul_zero]

/-- Extend a single height of wall data by zero in the other degrees. -/
@[expose] def degreeWalls (d : Data) (m : ℕ) (u : Fin (d.n * m) → ℂ) : Walls d :=
  fun j i ↦ if h : j = m then u (Fin.cast (congrArg (d.n * ·) h) i) else 0

@[simp] theorem degreeWalls_self (d : Data) (m : ℕ) (u : Fin (d.n * m) → ℂ) :
    degreeWalls d m u m = u := by
  funext i
  simp [degreeWalls]

/-- Split a periodic entire function in degree `m` into the unique wall entries and
the unique periodic entire correction. The wall is read in the actual slope list,
with the factor coming from the displacement of the additive base coordinate. -/
theorem split_degree_periodic (d : Data) (μ : ℝ) (M m : ℕ) (hm : 0 < m) (hmM : m ≤ M)
    {ss : List ℚ} (hss : IsSlopeList d μ M ss)
    (R : ℂ → ℂ) (hR : Differentiable ℂ R) (hRp : Periodic R 1) :
    ∃! uK : (Fin (d.n * m) → ℂ) × (ℂ → ℂ),
      Differentiable ℂ uK.2 ∧ Periodic uK.2 1 ∧
        ∀ z, R z + uK.2 z - d.factor (0, 1) z ^ m * uK.2 (z + d.τ) =
          ∑ s ∈ ss.toFinset, kappa⁻¹ * m * coeff m (wall (degreeWalls d m uK.1) s) z := by
  let _ : NeZero (d.n * m) := ⟨Nat.ne_of_gt (Nat.mul_pos d.hn hm)⟩
  let b : ℂ := kappa⁻¹ * m
  have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero kappa_ne_zero) (by exact_mod_cast hm.ne')
  obtain ⟨⟨a, K⟩, ⟨hK, hKp, hKeq⟩, hu⟩ :=
    split_degree_periodic_laurent d m hm (slopeCut d m μ) R hR hRp
  have hsum (u : Fin (d.n * m) → ℂ) (z : ℂ) :
      laurentSum (wallPart (d.n * m) (normalizingGaussian d m) (slopeCut d m μ) (fun i ↦ b * u i))
          (Complex.exp (kappa * z)) =
        ∑ s ∈ ss.toFinset, b * coeff m (wall (degreeWalls d m u) s) z := by
    simpa only [degreeWalls_self] using wallPart_eval_slopes d μ M m hm hmM hss (degreeWalls d m u) z b
  let u (i : Fin (d.n * m)) : ℂ := a i / b
  have hau : (fun i ↦ b * u i) = a := by
    funext i
    change b * (a i / b) = a i
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hb]
  refine ⟨⟨u, K⟩, ⟨hK, hKp, ?_⟩, ?_⟩
  · intro z
    exact (hKeq z).trans (hau ▸ hsum u z)
  · rintro ⟨u', K'⟩ ⟨hK', hKp', hK'eq⟩
    have h := hu ⟨(fun i ↦ b * u' i), K'⟩
      ⟨hK', hKp', fun z ↦ (hK'eq z).trans (hsum u' z).symm⟩
    apply Prod.ext
    · funext i
      change u' i = a i / b
      have h' := congrFun (congrArg Prod.fst h) i
      exact (eq_div_iff hb).2 (by simpa only [mul_comm] using h')
    · have h2 := congrArg (fun x : (Fin (d.n * m) → ℂ) × (ℂ → ℂ) ↦ x.2) h
      exact h2

end EllipticNeighborhoods
