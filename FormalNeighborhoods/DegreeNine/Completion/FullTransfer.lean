module

public import FormalNeighborhoods.DegreeNine.Modular.FullTransform
public import FormalNeighborhoods.DegreeNine.Theta.Unary
public import FormalNeighborhoods.DegreeNine.Shadow.Inversion
public import FormalNeighborhoods.DegreeNine.Completion.Construction
public import FormalNeighborhoods.DegreeNine.Wall.Reduction
import TauCeti.Analysis.Complex.Sqrt

/-! # Reduction of the degree-nine completion to the contracted theta kernel -/
@[expose] public section
noncomputable section

namespace DegreeNine

open FormalNeighborhoods
open scoped ComplexConjugate BigOperators
local notation "e" => Function.Periodic.qParam 1

/-- Inflate a reduced row by zero outside the multiples of three and period three times its length. -/
def inflateRow {m : ℕ} (x : Vec m) (i : Fin (9*m)) : ℂ :=
  if (3 : ℤ) ∣ (i.val : ℤ) then atIndex x ((i.val : ℤ)/3) else 0

/-- The full theta row associated to a reduced row, supported at the indices divisible by three. -/
def inflate (x : Levels) : Walls := fun m ↦ inflateRow (x m)

private def residueFin (n : ℕ) (hn : 0 < n) (p : ℤ) : Fin n :=
  ⟨(p % (n : ℤ)).toNat, by
    have hp := Int.emod_lt_of_pos p (show (0 : ℤ) < n by exact_mod_cast hn)
    omega⟩

private theorem residueFin_val (n : ℕ) (hn : 0 < n) (p : ℤ) :
    ((residueFin n hn p).val : ℤ) = p % (n : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn.ne'))

private theorem atIndex_eq_residueFin {n : ℕ} (hn : 0 < n) (x : Vec n) (p : ℤ) :
    atIndex x p = x (residueFin n hn p) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [atIndex, dite_eq_right hn.ne']
  congr 1
  apply Fin.ext
  rw [ZMod.finEquiv_symm_val]
  have h := ZMod.val_intCast (n := n) p
  exact_mod_cast h.trans (residueFin_val n hn p).symm

private theorem atIndex_emod {n : ℕ} {x : Vec n} {q : ℤ} (hn : 0 < n) {p : ℤ}
    (h : p % (n : ℤ) = q % (n : ℤ)) : atIndex x p = atIndex x q := by
  rw [atIndex_eq_residueFin hn, atIndex_eq_residueFin hn]
  congr 1
  apply Fin.ext
  exact_mod_cast (residueFin_val n hn p).trans (h.trans (residueFin_val n hn q).symm)

theorem atIndex_inflateRow {m : ℕ} (x : Vec m) (p : ℤ) :
    atIndex (inflateRow x) p = if (3 : ℤ) ∣ p then atIndex x (p/3) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [atIndex]
  · have hm9 : 0 < 9*m := by omega
    rw [atIndex_eq_residueFin hm9, inflateRow, residueFin_val]
    have hD : ((9*m : ℕ) : ℤ) = 3 * (3*(m : ℤ)) := by push_cast; ring
    rw [hD]
    have hdiv : (3 : ℤ) ∣ p % (3*(3*(m : ℤ))) ↔ 3 ∣ p := by
      have hp := Int.emod_add_ediv_mul p (3*(3*(m : ℤ)))
      have hh : (3 : ℤ) ∣ p / (3*(3*(m : ℤ))) * (3*(3*(m : ℤ))) :=
        ⟨p / (3*(3*(m : ℤ))) * (3*(m : ℤ)), by ring⟩
      constructor
      · intro h
        exact hp ▸ dvd_add h hh
      · intro h
        have hsub := dvd_sub h hh
        rwa [show p - p / (3*(3*(m : ℤ))) * (3*(3*(m : ℤ))) = p % (3*(3*(m : ℤ))) by omega] at hsub
    simp only [hdiv]
    by_cases h : (3 : ℤ) ∣ p
    · rw [ite_eq_left h, ite_eq_left h]
      let q := p / 3
      have hq : p = 3*q := (Int.mul_ediv_cancel' h).symm
      change atIndex x (p % (3*(3*(m : ℤ))) / 3) = atIndex x q
      rw [hq, Int.mul_emod_mul_of_pos _ _ (by decide : (0 : ℤ) < 3)]
      have hh : 3*(q % (3*(m : ℤ))) / 3 = q % (3*(m : ℤ)) := by omega
      rw [hh]
      exact atIndex_emod hm (Int.emod_emod_of_dvd _ ⟨3, by ring⟩)
    · simp [h]

private theorem atIndex_shift_mod {n : ℕ} (hn : 0 < n) (x : Vec n) (p l : ℤ) :
    atIndex x (p+l*n) = atIndex x p := by
  apply atIndex_emod hn
  exact Int.add_mul_emod_self_right p l n

private def starAmplitude (d : Data) (u : ℂ) (a b : ℕ) (k p : ℤ) : ℂ :=
  Complex.exp (-kappa * u * (((a : ℂ) + b) * p - a * (k : ℂ))^2 /
    (2 * d.n * a * b * ((a : ℂ) + b)))

private theorem hasSum_fin {ι : Type*} [Fintype ι] {f : ι → ℤ → ℂ} {g : ι → ℂ}
    (h : ∀ i, HasSum (f i) (g i)) : HasSum (fun p ↦ ∑ i, f i p) (∑ i, g i) := by
  classical
  exact hasSum_sum (s := Finset.univ) (fun i _ ↦ h i)

private abbrev reflected (d : Data) (u : ℂ) (hu : u.im < 0) : Data :=
  ⟨d.n, d.hn, conj u, by rw [Complex.conj_im]; exact neg_pos.mpr hu⟩

private theorem weighted_product_hasSum_fin (d : Data) (u : ℂ) (hu : u.im < 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Vec (d.n*a)) (y : Vec (d.n*b))
    (k : Fin (d.n*(a+b))) :
    HasSum (fun p : ℤ ↦ starAmplitude d u a b k.val p * atIndex x p * atIndex y ((k.val : ℤ)-p))
      (∑ i : Fin (d.n*a), ∑ j : Fin (d.n*b), conj (productCoeff (reflected d u hu) a b i j k) * x i * y j) := by
  classical
  have hs (i : Fin (d.n*a)) (j : Fin (d.n*b)) :=
    ((productFormula d u hu a b i j k).mul_right (x i)).mul_right (y j)
  refine (hasSum_fin (fun i ↦ hasSum_fin (hs i))).congr_fun fun p ↦ ?_
  let i₀ := residueFin (d.n*a) (Nat.mul_pos d.hn ha) p
  let j₀ := residueFin (d.n*b) (Nat.mul_pos d.hn hb) ((k.val : ℤ)-p)
  rw [atIndex_eq_residueFin (Nat.mul_pos d.hn ha), atIndex_eq_residueFin (Nat.mul_pos d.hn hb)]
  symm
  change (∑ i : Fin (d.n*a), ∑ j : Fin (d.n*b),
    starTerm d u a b i j k.val p * x i * y j) =
      starAmplitude d u a b k.val p * x i₀ * y j₀
  have hI (i : Fin (d.n*a)) : p % (↑(d.n*a) : ℤ) = i.val ↔ i = i₀ := by
    rw [← residueFin_val (d.n*a) (Nat.mul_pos d.hn ha) p, Int.natCast_inj, Fin.val_inj, eq_comm]
  have hJ (j : Fin (d.n*b)) : ((k.val : ℤ)-p) % (↑(d.n*b) : ℤ) = j.val ↔ j = j₀ := by
    rw [← residueFin_val (d.n*b) (Nat.mul_pos d.hn hb) ((k.val : ℤ)-p), Int.natCast_inj, Fin.val_inj, eq_comm]
  simp only [starTerm, hI, hJ, ite_mul, zero_mul]
  simp only [ite_and]
  simp [starAmplitude]

private theorem weighted_product_hasSum (d : Data) (u : ℂ) (hu : u.im < 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Vec (d.n*a)) (y : Vec (d.n*b)) (k : ℤ) :
    HasSum (fun p : ℤ ↦ starAmplitude d u a b k p * atIndex x p * atIndex y (k-p))
      (∑ i : Fin (d.n*a), ∑ j : Fin (d.n*b),
        conj (productCoeff (reflected d u hu) a b i j
          (residueFin _ (Nat.mul_pos d.hn (by omega)) k)) * x i * y j) := by
  let K := residueFin (d.n*(a+b)) (Nat.mul_pos d.hn (by omega)) k
  let l := k / (↑(d.n*(a+b)) : ℤ)
  have hk : (K.val : ℤ) + l * (↑(d.n*(a+b)) : ℤ) = k := by
    rw [residueFin_val, Int.emod_add_ediv_mul]
  apply (Equiv.addRight (l * (↑(d.n*a) : ℤ))).hasSum_iff.mp
  refine (weighted_product_hasSum_fin d u hu a b ha hb x y K).congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight]
  have hx : atIndex x (p + l * ↑(d.n*a)) = atIndex x p := atIndex_shift_mod (Nat.mul_pos d.hn ha) x p l
  have hy : atIndex y (k - (p + l * ↑(d.n*a))) = atIndex y ((K.val : ℤ)-p) := by
    have he : k - (p + l * ↑(d.n*a)) = ((K.val : ℤ)-p) + l * ↑(d.n*b) := by
      rw [← hk]
      push_cast
      ring
    rw [he, atIndex_shift_mod (Nat.mul_pos d.hn hb)]
  rw [hx, hy]
  congr 2
  unfold starAmplitude
  congr 1
  rw [← hk]
  push_cast
  ring


private abbrev levelOne (d : Data) : Data := ⟨1, Nat.one_pos, d.τ, d.hτ⟩

private abbrev indexOne {m : ℕ} (i : Fin m) : Fin (1*m) := i.cast (Nat.one_mul m).symm

private theorem residueFin_one {m : ℕ} (hm : 0 < m) (p : ℤ) :
    residueFin (1*m) (Nat.mul_pos Nat.one_pos hm) p = indexOne (residueFin m hm p) := by
  apply Fin.ext
  simp [residueFin]

private theorem atIndex_levelOne {m : ℕ} (hm : 0 < m) (x : Vec m) (p : ℤ) :
    atIndex (fun i : Fin (1*m) ↦ x (i.cast (Nat.one_mul m))) p = atIndex x p := by
  rw [atIndex_eq_residueFin (Nat.mul_pos Nat.one_pos hm), atIndex_eq_residueFin hm, residueFin_one hm]
  simp

private theorem productCoeff_one (d : Data) (a b : ℕ) (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    productCoeff (levelOne d) a b (indexOne i) (indexOne j) (indexOne k) = kernel d.τ i j k := by
  rw [kernel, dite_eq_left d.hτ]
  have hσ {m : ℕ} (l : Fin m) : (sigma (levelOne d) m (indexOne l)).val = (theta d.τ d.hτ l).val := by
    simp only [sigma, theta, SetLike.val_smul, TauCeti.thetaSectionsBasis_apply, levelOne, Fin.val_cast]
    simp [gaussian, Function.Periodic.qParam, kappa, mul_assoc, mul_div_assoc]
  dsimp only [productCoeff]
  rw [TauCeti.thetaSectionsBasis_repr_apply, TauCeti.thetaSectionsBasis_repr_apply]
  simp only [Fin.val_cast, hσ]
  simp [gaussian, Function.Periodic.qParam, kappa, mul_assoc, mul_div_assoc]

private theorem starAmplitude_triple (τ : ℂ) (hτ : 0 < τ.im) (u : ℂ) (a b : ℕ) (k p : ℤ) :
    starAmplitude (data τ hτ) u a b (3*k) (3*p) = starAmplitude (levelOne (data τ hτ)) u a b k p := by
  unfold starAmplitude
  congr 1
  push_cast
  norm_num
  have he : (((a : ℂ)+b) * (3*(p : ℂ)) - a*(3*(k : ℂ))) ^ 2 =
      9 * (((a : ℂ)+b)*p-a*k)^2 := by ring
  rw [he]
  have hden : 18 * (a : ℂ) * b * (a+b) = 9*(2*a*b*(a+b)) := by ring
  rw [hden]
  have hmul (z : ℂ) : -(kappa * u * (9*z)) = 9 * (-(kappa * u * z)) := by ring
  rw [hmul, mul_div_mul_left _ _ (by norm_num : (9:ℂ) ≠ 0)]

private theorem inflated_pair (τ : ℂ) (hτ : 0 < τ.im) (u : ℂ) (hu : u.im < 0)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (x : Vec a) (y : Vec b) (k : Fin (9*(a+b))) :
    (∑ i : Fin (9*a), ∑ j : Fin (9*b), conj (productCoeff (reflected (data τ hτ) u hu) a b i j k) *
        inflateRow x i * inflateRow y j) =
      if (3 : ℤ) ∣ (k.val : ℤ) then
        pair (conj u) x y (residueFin (a+b) (by omega) ((k.val : ℤ)/3)) else 0 := by
  classical
  let d := data τ hτ
  let K := (k.val : ℤ)
  let F (p : ℤ) := starAmplitude d u a b K p * atIndex (inflateRow x) p * atIndex (inflateRow y) (K-p)
  have hF := weighted_product_hasSum_fin d u hu a b ha hb (inflateRow x) (inflateRow y) k
  by_cases hk : (3 : ℤ) ∣ K
  · rw [ite_eq_left hk]
    let r := K / 3
    have hr : K = 3*r := (Int.mul_ediv_cancel' hk).symm
    let E := Equiv.ofInjective (fun p : ℤ ↦ 3*p) (fun p q h ↦ by
      change (3 : ℤ)*p = 3*q at h
      omega)
    have hSupp : Function.support F ⊆ Set.range (fun p : ℤ ↦ 3*p) := by
      intro p hp
      by_contra h
      have hnd : ¬ (3 : ℤ) ∣ p := fun ⟨q,hq⟩ ↦ h ⟨q,hq.symm⟩
      exact hp (by simp [F, atIndex_inflateRow, hnd])
    have hSum := E.hasSum_iff.mpr ((hasSum_subtype_iff_of_support_subset hSupp).mpr hF)
    let X := fun i : Fin (1*a) ↦ x (i.cast (Nat.one_mul a))
    let Y := fun j : Fin (1*b) ↦ y (j.cast (Nat.one_mul b))
    have hR := weighted_product_hasSum (levelOne d) u hu a b ha hb X Y r
    have hSame := hSum.congr_fun (g := fun p : ℤ ↦ starAmplitude (levelOne d) u a b r p *
        atIndex X p * atIndex Y (r-p)) (fun p ↦ by
      change _ = F (3*p)
      simp only [F, hr, show ∀ p : ℤ, (3 : ℤ) ∣ 3*p from fun p ↦ ⟨p,rfl⟩,
        show 3*r-3*p = 3*(r-p) by ring, atIndex_inflateRow, ↓reduceIte,
        show ∀ p : ℤ, 3*p/3 = p from fun p ↦ by omega, starAmplitude_triple,
        atIndex_levelOne ha, atIndex_levelOne hb, X, Y, d])
    rw [hSame.unique hR]
    rw [← (finCongr (Nat.one_mul a).symm).sum_comp]
    simp only [← (finCongr (Nat.one_mul b).symm).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change conj (productCoeff (levelOne (reflected d u hu)) a b (indexOne i) (indexOne j)
      (residueFin (1*(a+b)) (by omega) r)) * x i * y j = _
    rw [residueFin_one (by omega : 0 < a+b), productCoeff_one]
  · rw [ite_eq_right hk]
    have h0 : HasSum F 0 := by
      refine hasSum_zero.congr_fun fun p ↦ ?_
      by_cases hp : (3 : ℤ) ∣ p
      · have hq : ¬ (3 : ℤ) ∣ (K-p) := fun h ↦ hk (by simpa using dvd_add h hp)
        simp [F, atIndex_inflateRow, hq]
      · simp [F, atIndex_inflateRow, hp]
    exact hF.unique h0

theorem inflate_g_eq_walls (τ : ℂ) (hτ : 0 < τ.im) : inflate (g τ) = walls τ := by
  funext m j
  have h := (reduction τ hτ m (j.val : ℤ)).1
  rwa [atIndex_nat_lt (walls τ m) j.isLt, eq_comm] at h

theorem anomaly_inflate (τ : ℂ) (hτ : 0 < τ.im) (u : ℂ) (hu : u.im < 0) (x : Levels) (m : ℕ) :
    FormalNeighborhoods.anomaly (data τ hτ) u (inflate x) m = inflateRow (anomaly τ u x m) := by
  funext k
  have hm : 0 < m := by have h : k.val < 9*m := k.isLt; omega
  have hy : (τ-u)/(2*Complex.I) ≠ 0 := FormalNeighborhoods.halfPeriod_ne_zero (data τ hτ) hu
  have hrt : (Real.sqrt (2*(9:ℝ)) : ℂ) = 3 * (Real.sqrt 2 : ℂ) := by
    rw [show (2*(9:ℝ)) = 3^2*2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Complex.ofReal_mul]
    norm_num
  simp only [FormalNeighborhoods.anomaly, hu, ↓reduceDIte, inflate]
  change ((Real.sqrt (2*(9:ℝ)) : ℂ) / _) * _ =
    if (3 : ℤ) ∣ (k.val : ℤ) then atIndex (anomaly τ u x m) ((k.val : ℤ)/3) else 0
  rw [hrt, ← sqrt_eq_exp hy]
  by_cases hk : (3 : ℤ) ∣ (k.val : ℤ)
  · rw [ite_eq_left hk, atIndex_eq_residueFin hm]
    unfold anomaly
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val = 0
    · simp [ha]
    · have ha' : 0 < a.val := Nat.pos_of_ne_zero ha
      have hb : 0 < m-a.val := Nat.sub_pos_of_lt a.isLt
      let k' := k.cast (congrArg (9*·) (Nat.add_sub_of_le a.isLt.le).symm)
      have hk' : (3 : ℤ) ∣ (k'.val : ℤ) := hk
      change (Real.sqrt ((m : ℝ) * a.val * (m-a.val : ℕ)) : ℂ) * (∑ i, ∑ j,
        conj (productCoeff (reflected (data τ hτ) u hu) a.val (m-a.val) i j k') *
          inflateRow (x a.val) i * inflateRow (x (m-a.val)) j) = _
      rw [inflated_pair τ hτ u hu _ _ ha' hb (x a.val) (x (m-a.val)) k', ite_eq_left hk']
      congr 2
      apply Fin.ext
      simp [k', residueFin, Nat.add_sub_of_le a.isLt.le]
  · rw [ite_eq_right hk]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a.val = 0
    · simp [ha]
    · have ha' : 0 < a.val := Nat.pos_of_ne_zero ha
      have hb : 0 < m-a.val := Nat.sub_pos_of_lt a.isLt
      let k' := k.cast (congrArg (9*·) (Nat.add_sub_of_le a.isLt.le).symm)
      have hk' : ¬ (3 : ℤ) ∣ (k'.val : ℤ) := hk
      change (Real.sqrt ((m : ℝ) * a.val * (m-a.val : ℕ)) : ℂ) * (∑ i, ∑ j,
        conj (productCoeff (reflected (data τ hτ) u hu) a.val (m-a.val) i j k') *
          inflateRow (x a.val) i * inflateRow (x (m-a.val)) j) = 0
      rw [inflated_pair τ hτ u hu _ _ ha' hb (x a.val) (x (m-a.val)) k', ite_eq_right hk', mul_zero]

/-- The full completion is the inflation of the contracted system. -/
theorem full_completion_eq_inflate (τ : ℂ) (hτ : 0 < τ.im) :
    completion (d := data τ hτ) (walls τ) = fun u ↦ inflate (completed τ u) := by
  refine (FormalNeighborhoods.completion_spec (d := data τ hτ) (walls τ)).unique ?_
  constructor
  · intro u hu
    have h := completed_spec.outside τ u (fun h ↦ (not_lt_of_ge hu) h.2)
    rw [h]
    funext m k
    simp [inflate, inflateRow, atIndex]
  · intro m k u hu
    rw [anomaly_inflate τ hτ u hu]
    change HasDerivAt (fun v ↦ inflateRow (completed τ v m) k)
      (inflateRow (anomaly τ u (completed τ u) m) k) u
    by_cases hk : (3 : ℤ) ∣ (k.val : ℤ)
    · have hm : 0 < m := by have h : k.val < 9*m := k.isLt; omega
      simp only [inflateRow, hk, ↓reduceIte, atIndex_eq_residueFin hm]
      exact completed_spec.equation m τ u hτ hu _
    · simp only [inflateRow, hk, ↓reduceIte]
      exact hasDerivAt_const _ _
  · intro m k
    rw [← inflate_g_eq_walls τ hτ]
    change Filter.Tendsto (fun u ↦ inflateRow (completed τ u m) k)
      (Filter.comap Complex.im Filter.atBot) (nhds (inflateRow (g τ m) k))
    by_cases hk : (3 : ℤ) ∣ (k.val : ℤ)
    · have hm : 0 < m := by have h : k.val < 9*m := k.isLt; omega
      simp only [inflateRow, hk, ↓reduceIte, atIndex_eq_residueFin hm]
      exact completed_spec.pointwise_limit hτ m _
    · simp only [inflateRow, hk, ↓reduceIte]
      exact tendsto_const_nhds

theorem full_diagonal_eq_inflate (τ : ℂ) (hτ : 0 < τ.im) : fullDiagonal τ hτ = inflate (diagonal τ) :=
  congrFun (full_completion_eq_inflate τ hτ) (conj τ)


/-- The full index corresponding to a reduced coordinate. -/
def tripleIndex {m : ℕ} (k : Fin m) : Fin (9*m) := ⟨3*k.val, by have := k.isLt; omega⟩

theorem inflateRow_tripleIndex {m : ℕ} (x : Vec m) (k : Fin m) :
    inflateRow x (tripleIndex k) = x k := by
  have he : (((tripleIndex k).val : ℕ) : ℤ) = 3*(k.val : ℤ) := by simp [tripleIndex]
  have hdiv : 3*(k.val : ℤ)/3 = k.val := by omega
  rw [inflateRow, he, ite_eq_left ⟨k.val,rfl⟩, hdiv, atIndex_nat_lt x k.isLt]

private def tripleEmbed (m : ℕ) : Fin (3*m) ↪ Fin (9*m) where
  toFun j := ⟨3*j.val, by have := j.isLt; omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 3*i.val = 3*j.val at hh
    omega

private theorem phase_triple_period {m : ℕ} (k j : Fin m) (r : Fin 3) :
    e (-(k.val : ℂ) * (j.val + m*r.val) / m) =
      e (-(k.val : ℂ) * j.val / m) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(k.val : ℤ)*r.val, ?_⟩
  push_cast
  field_simp
  ring

theorem inflated_fourier_sum {m : ℕ} (x : Vec m) (k : Fin m) :
    (∑ j : Fin (9*m), e (-((tripleIndex k).val : ℂ)*j.val/(9*m)) * inflateRow x j) =
      3 * ∑ j : Fin m, e (-(k.val : ℂ)*j.val/m) * x j := by
  classical
  let f (j : Fin (9*m)) := e (-((tripleIndex k).val : ℂ)*j.val/(9*m)) * inflateRow x j
  let T := (Finset.univ : Finset (Fin (9*m))).filter (fun j ↦ (3 : ℕ) ∣ j.val)
  have he : Finset.univ.map (tripleEmbed m) = T := by
    ext j
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,rfl⟩
    · intro h
      let i : Fin (3*m) := ⟨j.val/3, by have := j.isLt; omega⟩
      refine ⟨i, Fin.ext ?_⟩
      exact Nat.mul_div_cancel' h
  have hsum : (∑ j : Fin (9*m), f j) = ∑ p : Fin (3*m), f (tripleEmbed m p) := by
    rw [← Finset.sum_map, he]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have h : ¬ (3 : ℤ) ∣ (j.val : ℤ) := fun h ↦ hj (by simpa [T] using (show (3:ℕ) ∣ j.val by exact_mod_cast h))
    simp [f, inflateRow, h]
  change (∑ j : Fin (9*m), f j) = _
  rw [hsum, ← (finProdFinEquiv (m := 3) (n := m)).sum_comp, Fintype.sum_prod_type]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  have hf (r : Fin 3) (j : Fin m) :
      f (tripleEmbed m (finProdFinEquiv (r,j))) = e (-(k.val : ℂ)*j.val/m) * x j := by
    have hpos : 0 < m := k.pos
    have hval : (tripleEmbed m (finProdFinEquiv (r,j))).val = 3 * (j.val + m*r.val) := rfl
    have hk : (tripleIndex k).val = 3 * k.val := rfl
    simp only [f, inflateRow, hval, hk, Nat.cast_mul, Nat.cast_ofNat]
    have hdiv : (3 : ℤ) ∣ 3 * ((j.val + m*r.val : ℕ) : ℤ) := ⟨_,rfl⟩
    have hq : (3 * ((j.val + m*r.val : ℕ) : ℤ)) / 3 = ((j.val + m*r.val : ℕ) : ℤ) := by omega
    rw [ite_eq_left hdiv, hq]
    have hX : atIndex x ((j.val + m*r.val : ℕ) : ℤ) = x j := by
      push_cast
      rw [mul_comm (m : ℤ), atIndex_shift_mod hpos, atIndex_nat_lt x j.isLt]
    rw [hX]
    congr 1
    rw [← phase_triple_period k j r]
    congr 1
    push_cast
    field_simp
    ring
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- The reduced harmonic diagonal transforms by the discrete Fourier matrix. -/
theorem diagonal_invert (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) (hm : 0 < m) :
    diagonal (-1/τ) m = J τ^(3*(m-1)) • S (diagonal τ m) := by
  funext k
  have h := full_diagonal_invert τ hτ m hm (tripleIndex k)
  rw [full_diagonal_eq_inflate (-1/τ), full_diagonal_eq_inflate τ] at h
  change inflateRow (diagonal (-1/τ) m) (tripleIndex k) = _ at h
  rw [inflateRow_tripleIndex] at h
  simp only [inflate] at h
  rw [inflated_fourier_sum] at h
  rw [Pi.smul_apply, smul_eq_mul, S_apply_exponential]
  have hrt : (Real.sqrt (9*m : ℕ) : ℂ) = 3 * (Real.sqrt m : ℂ) := by
    rw [Nat.cast_mul, show ((9 : ℕ) : ℝ) = 3^2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Complex.ofReal_mul]
    norm_num
  rw [hrt] at h
  rw [h]
  field_simp

end DegreeNine
