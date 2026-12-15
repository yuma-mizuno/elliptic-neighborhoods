module

public import EllipticNeighborhoods.Projection
public import Mathlib.LinearAlgebra.DFinsupp

/-! Transposing the derivative of the completion on the direct sum of theta coefficients. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open scoped BigOperators

private abbrev PositiveSections (d : Data) := Π₀ m : ℕ, Fin (d.n * m) → ℂ

variable {d : Data}

private def wallAtom (m : ℕ) (j : Fin (d.n * m)) : Walls d := Pi.single m (Pi.single j 1)

private def dot (m : ℕ) (w : Fin (d.n * m) → ℂ) : (Fin (d.n * m) → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ j, w j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_eq_mul, Finset.mul_sum, mul_left_comm]

private def pairing (ξ : Walls d) : PositiveSections d →ₗ[ℂ] ℂ :=
  DFinsupp.lsum ℂ fun m ↦ dot m (ξ m)

private theorem pairing_apply (ξ : Walls d) (s : Sections d) :
    pairing ξ s.2 = pair ξ s := by
  classical
  rw [pairing, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  rfl

private def BoundedHeight (m : ℕ) (s : PositiveSections d) : Prop := ∀ k > m, s k = 0

private theorem pairing_sum (ξ : Walls d) {m : ℕ} {s : PositiveSections d}
    (hs : BoundedHeight m s) : pairing ξ s = ∑ a ∈ Finset.range (m + 1), ∑ j, ξ a j * s a j := by
  classical
  rw [pairing, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]
  exact DFinsupp.sum_of_support_subset (fun a ha ↦ Finset.mem_range.mpr (by
    by_contra! h
    exact DFinsupp.mem_support_iff.mp ha (hs a (by omega)))) (by intro a _; simp [dot])

private theorem pairing_atom (s : PositiveSections d) (m : ℕ) (j : Fin (d.n * m)) :
    pairing (wallAtom m j) s = s m j := by
  have hl : pairing (wallAtom m j) =
      (LinearMap.proj j : (Fin (d.n * m) → ℂ) →ₗ[ℂ] ℂ).comp (DFinsupp.lapply m) := by
    apply DFinsupp.lhom_ext
    intro a x
    rw [pairing, DFinsupp.lsum_single]
    simp only [LinearMap.comp_apply, DFinsupp.lapply_apply, LinearMap.proj_apply]
    by_cases h : a = m
    · subst a
      simp [wallAtom, dot, Pi.single_apply]
    · simp [wallAtom, dot, h]
  exact LinearMap.congr_fun hl s

private theorem wallCombination_apply (ξ : Walls d) (m a : ℕ) (ha : a ≤ m) :
    (∑ b ∈ Finset.range (m + 1), ∑ j, ξ b j • wallAtom b j) a = ξ a := by
  classical
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · funext j
    simp [wallAtom, Pi.single_apply, Finset.sum_apply]
  · intro b hb hne
    simp [wallAtom, Pi.single_eq_of_ne (Ne.symm hne)]
  · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim

variable (J : Walls d →ₗ[ℂ] Walls d)

private def transposePiece (m : ℕ) : (Fin (d.n * m) → ℂ) →ₗ[ℂ] PositiveSections d :=
  (DFinsupp.lmk (Finset.range (m + 1))).comp
    (LinearMap.pi fun a ↦ LinearMap.pi fun j ↦ dot m (J (wallAtom a.val j) m))

private theorem transposePiece_apply {m a : ℕ} (ha : a ≤ m) (x : Fin (d.n * m) → ℂ)
    (j : Fin (d.n * a)) :
    transposePiece J m x a j = ∑ k, J (wallAtom a j) m k * x k := by
  simp only [transposePiece, LinearMap.comp_apply, DFinsupp.lmk_apply,
    DFinsupp.mk_of_mem (Finset.mem_range.mpr (by omega : a < m + 1)), LinearMap.pi_apply]
  rfl

private theorem transposePiece_height (m : ℕ) (x : Fin (d.n * m) → ℂ) :
    BoundedHeight m (transposePiece J m x) := by
  intro a ha
  simp only [transposePiece, LinearMap.comp_apply, DFinsupp.lmk_apply,
    DFinsupp.mk_of_notMem (show a ∉ Finset.range (m + 1) by
      rw [Finset.mem_range]
      omega)]

private def transpose : PositiveSections d →ₗ[ℂ] PositiveSections d :=
  DFinsupp.lsum ℂ (transposePiece J)

variable (hJ : ∀ (ξ : Walls d) (m : ℕ), (∀ a < m, ξ a = 0) → J ξ m = ξ m)

include hJ in
private theorem pairing_transpose (ξ : Walls d) (s : PositiveSections d) :
    pairing ξ (transpose J s) = pairing (J ξ) s := by
  classical
  have hl : (pairing ξ).comp (transpose J) = pairing (J ξ) := by
    apply DFinsupp.lhom_ext
    intro m x
    rw [LinearMap.comp_apply, transpose, DFinsupp.lsum_single, pairing_sum _ (transposePiece_height J m x)]
    rw [pairing, DFinsupp.lsum_single]
    let ξ' : Walls d := ∑ a ∈ Finset.range (m + 1), ∑ j, ξ a j • wallAtom a j
    have hcut : ∀ a ≤ m, ξ' a = ξ a := wallCombination_apply ξ m
    have hrow : J ξ' m = J ξ m := by
      have he := hJ (ξ' - ξ) m (fun a ha ↦ by
        change ξ' a - ξ a = 0
        rw [hcut a ha.le, sub_self])
      rwa [map_sub, Pi.sub_apply, Pi.sub_apply, hcut m le_rfl, sub_self, sub_eq_zero] at he
    calc
      _ = ∑ a ∈ Finset.range (m + 1), ∑ j,
          ∑ k, (ξ a j * J (wallAtom a j) m k) * x k := by
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [transposePiece_apply J (by simpa using ha)]
        simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ a ∈ Finset.range (m + 1), ∑ k,
          ∑ j, (ξ a j * J (wallAtom a j) m k) * x k := by
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = dot m (J ξ' m) x := by
        simp only [dot, LinearMap.coe_mk, AddHom.coe_mk, ξ', map_sum, map_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_comm
      _ = dot m (J ξ m) x := by rw [hrow]
  exact LinearMap.congr_fun hl s

include hJ in
private theorem transpose_top {m : ℕ} {s : PositiveSections d} (hs : BoundedHeight m s)
    {k : ℕ} (hk : m ≤ k) : transpose J s k = s k := by
  funext j
  rw [← pairing_atom (transpose J s) k j, ← pairing_atom s k j, pairing_transpose J hJ,
    pairing_sum _ hs, pairing_sum _ hs]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hak : a ≤ k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hk
  rw [hJ (wallAtom k j) a fun b hb ↦ by
    simp only [wallAtom, Pi.single_eq_of_ne (show b ≠ k by omega)]]

private theorem boundedHeight_exists (s : PositiveSections d) : ∃ m, BoundedHeight m s := by
  classical
  refine ⟨s.support.sup id, fun k hk ↦ DFinsupp.notMem_support_iff.mp fun ha ↦ ?_⟩
  exact (not_lt_of_ge (Finset.le_sup (f := id) ha)) hk

include hJ in
private theorem transpose_injective : Function.Injective (transpose J) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s h
  obtain ⟨m, hm⟩ := boundedHeight_exists s
  induction m with
  | zero =>
    ext k
    rw [← transpose_top J hJ hm (Nat.zero_le k), h]
  | succ m ih =>
    apply ih
    intro k hk
    rw [← transpose_top J hJ hm (by omega), h]
    rfl

/-- Variation pairings against a unitriangular derivative determine the positive
coordinates of a finitely supported theta vector. -/
theorem positive_eq_of_variation_pair (J : Walls d →ₗ[ℂ] Walls d)
    (hJ : ∀ (ξ : Walls d) (m : ℕ), (∀ a < m, ξ a = 0) → J ξ m = ξ m)
    {s t : Sections d} (he : ∀ ξ, pair (J ξ) s = pair (J ξ) t) : s.2 = t.2 := by
  apply transpose_injective J hJ
  ext m j
  rw [← pairing_atom (transpose J s.2) m j, ← pairing_atom (transpose J t.2) m j,
    pairing_transpose J hJ, pairing_transpose J hJ, pairing_apply, pairing_apply, he]

include hJ in
private theorem transpose_surjective_height (m : ℕ) (s : PositiveSections d)
    (hs : BoundedHeight m s) : ∃ t, BoundedHeight m t ∧ transpose J t = s := by
  induction m generalizing s with
  | zero =>
    refine ⟨s, hs, ?_⟩
    apply DFinsupp.ext
    intro k
    exact transpose_top J hJ hs (Nat.zero_le k)
  | succ m ih =>
    have hsub : BoundedHeight m (s - transpose J s) := by
      intro k hk
      rw [DFinsupp.sub_apply, transpose_top J hJ hs (by omega), sub_self]
    obtain ⟨t, ht, he⟩ := ih _ hsub
    refine ⟨s + t, fun k hk ↦ ?_, ?_⟩
    · rw [DFinsupp.add_apply, hs k hk, ht k (by omega), add_zero]
    · rw [map_add, he]
      abel

private def transposeEquiv : PositiveSections d ≃ₗ[ℂ] PositiveSections d :=
  LinearEquiv.ofBijective (transpose J) ⟨transpose_injective J hJ, fun s ↦ by
    obtain ⟨m, hm⟩ := boundedHeight_exists s
    obtain ⟨t, _, he⟩ := transpose_surjective_height J hJ m s hm
    exact ⟨t, he⟩⟩

private def shearSection (L : PositiveSections d →ₗ[ℂ] ℂ) : Sections d ≃ₗ[ℂ] Sections d where
  toFun s := (s.1 + L s.2, s.2)
  invFun s := (s.1 - L s.2, s.2)
  left_inv s := by simp
  right_inv s := by simp
  map_add' s t := by simp; abel
  map_smul' c s := by simp [mul_add]

/-- A derivative which is unitriangular in height determines the unique change of basis
on the direct sum of theta sections, including its constant coordinate. -/
theorem existsUnique_changeOfBasis_of_derivative (h : Walls d) (H : Walls d → ℂ → Walls d)
    (u : ℂ) (J : Walls d →ₗ[ℂ] Walls d)
    (hJ : ∀ (ξ : Walls d) (m : ℕ), (∀ a < m, ξ a = 0) → J ξ m = ξ m)
    (hd : ∀ ξ : Walls d, ∀ m k, HasDerivAt (fun t : ℂ ↦ H (h + t • ξ) u m k) (J ξ m k) 0) :
    ∃! B, ChangeOfBasis h H u B := by
  let T := transposeEquiv J hJ
  let L : PositiveSections d →ₗ[ℂ] ℂ :=
    (kappa * (d.τ - u))⁻¹ • pairing (fun m j ↦ (m : ℂ) * h m j)
  let B : Sections d ≃ₗ[ℂ] Sections d :=
    (shearSection L).trans ((LinearEquiv.refl ℂ ℂ).prodCongr T.symm)
  have hB (s : Sections d) : B s = (s.1 + L s.2, T.symm s.2) := rfl
  have hBT (s : Sections d) : transpose J (B s).2 = s.2 := T.apply_symm_apply _
  have hheight (m : ℕ) (s : Sections d) : B s ∈ Height d m ↔ s ∈ Height d m := by
    change BoundedHeight m (B s).2 ↔ BoundedHeight m s.2
    constructor
    · intro hs k hk
      rw [← hBT s, transpose_top J hJ hs hk.le, hs k hk]
    · intro hs
      obtain ⟨t, ht, he⟩ := transpose_surjective_height J hJ m s.2 hs
      rwa [transpose_injective J hJ ((hBT s).trans he.symm)]
  have hfirst (s : Sections d) :
      (B s).1 = s.1 + pair (fun m j ↦ (m : ℂ) * h m j) s / (kappa * (d.τ - u)) := by
    rw [hB]
    simp only [L, LinearMap.smul_apply, smul_eq_mul, pairing_apply, div_eq_mul_inv, mul_comm]
  refine ⟨B, ⟨fun m ↦ ?_, J, hd, fun s ↦ ⟨hfirst s, fun ξ ↦ ?_⟩⟩, ?_⟩
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hheight m s).mpr hs
    · intro ht
      exact ⟨B.symm t, (hheight m (B.symm t)).mp (by simpa using ht), B.apply_symm_apply t⟩
  · rw [← pairing_apply, ← pairing_apply, ← pairing_transpose J hJ, hBT]
  · intro B' hB'
    obtain ⟨_, J', hd', hrows⟩ := hB'
    have hJJ : J' = J := by
      ext ξ m k
      exact (hd' ξ m k).unique (hd ξ m k)
    subst J'
    apply LinearEquiv.ext
    intro s
    apply Prod.ext
    · exact (hrows s).1.trans (hfirst s).symm
    · have hpos : transpose J (B' s).2 = s.2 := by
        ext m j
        rw [← pairing_atom (transpose J (B' s).2) m j, pairing_transpose J hJ,
          pairing_apply, (hrows s).2, ← pairing_apply, pairing_atom]
      exact transpose_injective J hJ (hpos.trans (hBT s).symm)

end EllipticNeighborhoods
