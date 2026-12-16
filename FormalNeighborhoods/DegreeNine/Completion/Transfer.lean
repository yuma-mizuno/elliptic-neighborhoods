module

public import FormalNeighborhoods.DegreeNine.Completion.Basic
public import FormalNeighborhoods.Completion.Family

/-!
# Transfer from the general completion at level one

The reduced theta kernel is the general multiplication matrix at degree one.
Multiplying the reduced initial data by three accounts for the factor three in
the degree-nine equation, since the anomaly is quadratic in the completed data.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open Filter
open scoped Topology ComplexConjugate

private abbrev oneData (τ : ℂ) (hτ : 0 < τ.im) : FormalNeighborhoods.Data :=
  ⟨1, Nat.one_pos, τ, hτ⟩

private abbrev fullIndex {m : ℕ} (k : Fin m) : Fin (1*m) := k.cast (Nat.one_mul m).symm

private abbrev reducedIndex {m : ℕ} (k : Fin (1*m)) : Fin m := k.cast (Nat.one_mul m)

private def toGeneral (x : Levels) (m : ℕ) (k : Fin (1*m)) : ℂ := 3 * x m (reducedIndex k)

private def toReduced (x : (m : ℕ) → Fin (1*m) → ℂ) (m : ℕ) (k : Fin m) : ℂ :=
  (3 : ℂ)⁻¹ * x m (fullIndex k)

private theorem toGeneral_toReduced (x : (m : ℕ) → Fin (1*m) → ℂ) :
    toGeneral (toReduced x) = x := by
  funext m k
  simp [toGeneral, toReduced]

private theorem sigma_one_val (τ : ℂ) (hτ : 0 < τ.im) {a : ℕ} (i : Fin a) :
    (FormalNeighborhoods.sigma (oneData τ hτ) a (fullIndex i)).val = (theta τ hτ i).val := by
  simp only [FormalNeighborhoods.sigma, theta, SetLike.val_smul,
    TauCeti.thetaSectionsBasis_apply, oneData, Fin.val_cast]
  simp [gaussian, Function.Periodic.qParam, FormalNeighborhoods.kappa, mul_assoc, mul_div_assoc]

private theorem kernel_eq_productCoeff (τ : ℂ) (hτ : 0 < τ.im) {a b : ℕ}
    (i : Fin a) (j : Fin b) (k : Fin (a+b)) :
    FormalNeighborhoods.productCoeff (oneData τ hτ) a b (fullIndex i) (fullIndex j) (fullIndex k) =
      kernel τ i j k := by
  rw [kernel, dite_eq_left hτ]
  dsimp only [FormalNeighborhoods.productCoeff]
  rw [TauCeti.thetaSectionsBasis_repr_apply, TauCeti.thetaSectionsBasis_repr_apply]
  simp only [Fin.val_cast, sigma_one_val]
  simp [gaussian, Function.Periodic.qParam, FormalNeighborhoods.kappa, mul_assoc,
    mul_div_assoc]

private theorem pair_toGeneral (τ : ℂ) (hτ : 0 < τ.im) {m a b : ℕ} (x : Levels)
    {k : Fin m} (hab : m = a+b) :
    (∑ i : Fin (1*a), ∑ j : Fin (1*b),
      conj (FormalNeighborhoods.productCoeff (oneData τ hτ) a b i j
        ((fullIndex k).cast (congrArg (1 * ·) hab))) * toGeneral x a i * toGeneral x b j)
      = 9 * pair τ (x a) (x b) (k.cast hab) := by
  let e (d : ℕ) : Fin d ≃ Fin (1*d) := finCongr (Nat.one_mul d).symm
  rw [← (e a).sum_comp]
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (e b).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hr : (fullIndex k).cast (congrArg (1 * ·) hab) = fullIndex (k.cast hab) :=
    Fin.ext rfl
  change conj (FormalNeighborhoods.productCoeff (oneData τ hτ) a b (fullIndex i) (fullIndex j)
    ((fullIndex k).cast _)) * toGeneral x a (fullIndex i) * toGeneral x b (fullIndex j) = _
  rw [hr, kernel_eq_productCoeff]
  simp only [toGeneral, Fin.cast_cast, Fin.cast_eq_self]
  ring

private theorem anomaly_toGeneral (τ : ℂ) (hτ : 0 < τ.im) (u : ℂ) (hu : u.im < 0)
    (x : Levels) (m : ℕ) (k : Fin m) :
    FormalNeighborhoods.anomaly (oneData τ hτ) u (toGeneral x) m (fullIndex k) =
      3 * anomaly τ u x m k := by
  have hτ' : 0 < (conj u).im := by simpa using hu
  have hy : (τ - u) / (2 * Complex.I) ≠ 0 :=
    FormalNeighborhoods.halfPeriod_ne_zero (oneData τ hτ) hu
  dsimp only [FormalNeighborhoods.anomaly, anomaly]
  rw [dite_eq_left hu]
  simp only [Nat.cast_one, mul_one]
  rw [← sqrt_eq_exp hy]
  have hsum : ∀ a : Fin m, m = a.val + (m - a.val) :=
    fun a ↦ (Nat.add_sub_of_le a.isLt.le).symm
  simp_rw [pair_toGeneral (conj u) hτ' x (hsum _)]
  simp_rw [show ∀ z w : ℂ, z * (9 * w) = 9 * (z * w) from fun z w ↦ by ring, ← Finset.mul_sum]
  ring

private theorem anomaly_toReduced (τ : ℂ) (hτ : 0 < τ.im) (u : ℂ) (hu : u.im < 0)
    (x : (m : ℕ) → Fin (1*m) → ℂ) (m : ℕ) (k : Fin m) :
    (3 : ℂ)⁻¹ * FormalNeighborhoods.anomaly (oneData τ hτ) u x m (fullIndex k) =
      anomaly τ u (toReduced x) m k := by
  nth_rw 1 [← toGeneral_toReduced x]
  rw [anomaly_toGeneral τ hτ u hu, ← mul_assoc]
  norm_num

/-- Fixed-period existence for the reduced equation and its prescribed boundary value. -/
theorem fixed_completion_exists (τ : ℂ) (hτ : 0 < τ.im) :
    ∃ H : ℂ → Levels, (∀ u, 0 ≤ u.im → H u = 0) ∧
      (∀ m k u, u.im < 0 → HasDerivAt (fun v ↦ H v m k) (anomaly τ u (H u) m k) u) ∧
      ∀ m k, Tendsto (fun u ↦ H u m k) (comap Complex.im atBot) (𝓝 (g τ m k)) := by
  obtain ⟨H, hH⟩ := (FormalNeighborhoods.existsUnique_completion (d := oneData τ hτ)
    (toGeneral (g τ))).exists
  refine ⟨fun u ↦ toReduced (H u), ?_, ?_, ?_⟩
  · intro u hu
    change toReduced (H u) = _
    rw [hH.outside u hu]
    funext m k
    simp [toReduced]
  · intro m k u hu
    have hd := (hH.equation m (fullIndex k) u hu).const_mul ((3 : ℂ)⁻¹)
    rw [anomaly_toReduced τ hτ u hu] at hd
    exact hd
  · intro m k
    have ht := (hH.initial m (fullIndex k)).const_mul ((3 : ℂ)⁻¹)
    simpa [toReduced, toGeneral, ← mul_assoc] using ht

local notation "ℍₒ" => UpperHalfPlane.upperHalfPlaneSet

private def reducedWallFamily
    (hol : ∀ m k, AnalyticOnNhd ℂ (fun τ ↦ g τ m k) ℍₒ) :
    FormalNeighborhoods.WallFamily 1 0 where
  positive := Nat.one_pos
  domain := Prod.fst ⁻¹' ℍₒ
  isOpen := UpperHalfPlane.isOpen_upperHalfPlaneSet.preimage continuous_fst
  upper := fun _ h ↦ h
  walls := fun p ↦ toGeneral (g p.1)
  holomorphic := by
    intro m k p hp
    exact analyticAt_const.mul ((hol m (reducedIndex k) p.1 hp).comp analyticAt_fst)

/-- The general family completion, restricted to the reduced degree-one data, gives the
unique completion of the holomorphic reduced walls. -/
theorem unique_completion_of_holomorphic
    (hol : ∀ m k, AnalyticOnNhd ℂ (fun τ ↦ g τ m k) ℍₒ) :
    ∃! H, IsCompletion H := by
  let F := reducedWallFamily hol
  obtain ⟨H, houtside, hfiber, hanalytic, hlimit⟩ := (FormalNeighborhoods.existsUnique_familyCompletion F).exists
  let p₀ (τ : ℂ) : FormalNeighborhoods.Parameters 0 := (τ, 0)
  let Q : Family := fun τ u ↦ toReduced (H (p₀ τ) u)
  refine unique_completion_of_exists ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro τ u hn
    by_cases hτ : 0 < τ.im
    · have hu : 0 ≤ u.im := le_of_not_gt fun hu ↦ hn ⟨hτ, hu⟩
      have he := (hfiber (p₀ τ) hτ).outside u hu
      change toReduced (H (p₀ τ) u) = _
      rw [he]
      funext m k
      exact mul_zero _
    · have he := houtside (p₀ τ) hτ
      change toReduced (H (p₀ τ) u) = _
      rw [he]
      funext m k
      simp [toReduced]
  · intro m k q hq
    let e : ℂ × ℂ → FormalNeighborhoods.Parameters 0 × ℂ := fun z ↦ (p₀ z.1, z.2)
    have he : AnalyticAt ℂ e q := (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    have ha := hanalytic m (fullIndex k) (e q) hq
    exact analyticAt_const.mul (ha.comp he)
  · intro m τ u hτ hu k
    have hd := ((hfiber (p₀ τ) hτ).equation m (fullIndex k) u hu).const_mul ((3 : ℂ)⁻¹)
    change HasDerivAt _ ((3 : ℂ)⁻¹ *
      FormalNeighborhoods.anomaly (oneData τ hτ) u (H (p₀ τ) u) m (fullIndex k)) u at hd
    rw [anomaly_toReduced τ hτ u hu] at hd
    exact hd
  · intro m k K hK hcompact
    have hp : Continuous p₀ := continuous_id.prodMk continuous_const
    have hsub : p₀ '' K ⊆ F.domain := by
      rintro _ ⟨τ, hτ, rfl⟩
      exact hK hτ
    have hlim := hlimit m (fullIndex k) _ hsub (hcompact.image hp)
    have hlim' := (hlim.comp p₀).mono (by
      intro τ hτ
      exact ⟨τ, hτ, rfl⟩ : K ⊆ p₀ ⁻¹' (p₀ '' K))
    have hc : UniformContinuous (fun z : ℂ ↦ (3 : ℂ)⁻¹ * z) := by
      exact (((3 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ ℂ).uniformContinuous
    simpa [Function.comp_def, Q, toReduced, F, reducedWallFamily, p₀, toGeneral, ← mul_assoc] using
      hc.comp_tendstoUniformlyOn hlim'

end DegreeNine
