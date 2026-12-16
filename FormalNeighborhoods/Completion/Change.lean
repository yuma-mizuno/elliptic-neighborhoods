module

public import FormalNeighborhoods.Completion.Parameters
public import FormalNeighborhoods.Completion.Weight
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The inverse transpose on a finite set of heights and the constant coordinate. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

variable {d : Data} {j : ℕ}

private def restrictRows (j : ℕ) (ξ : Walls d) : ThetaIndex d.n j → ℂ :=
  fun i ↦ ξ i.1.val i.2

private theorem restrict_extend (x : ThetaIndex d.n j → ℂ) :
    restrictRows (d := d) j (ThetaVector.extend x) = x := by
  funext i
  simp [restrictRows, ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt]

private theorem pair_dual (ξ : Walls d) (x : ThetaVector d.n j) :
    pair ξ x = (Pi.basisFun ℂ (ThetaIndex d.n j)).toDualEquiv x.2 (restrictRows j ξ) := by
  let b := Pi.basisFun ℂ (ThetaIndex d.n j)
  have he (v : ThetaIndex d.n j → ℂ) : b.toDualEquiv x.2 v = ∑ i, v i * x.2 i := by
    calc
      _ = b.toDual x.2 (∑ i, b.repr v i • b i) := by rw [b.sum_repr]; rfl
      _ = _ := by simp only [map_sum, map_smul, b.toDual_apply_left]; simp [b]
  exact (he _).symm

private theorem finiteVariation (J : Walls d →ₗ[ℂ] Walls d)
    (hJ : ∀ (ξ : Walls d) (m : ℕ), (∀ a < m, ξ a = 0) → J ξ m = ξ m) (j : ℕ) :
    ∃ T : (ThetaIndex d.n j → ℂ) ≃ₗ[ℂ] (ThetaIndex d.n j → ℂ),
      ∀ ξ, T (restrictRows j ξ) = restrictRows j (J ξ) := by
  let E : (ThetaIndex d.n j → ℂ) →ₗ[ℂ] Walls d := {
    toFun := ThetaVector.extend
    map_add' := by
      intro x y
      funext m k
      simp [ThetaVector.extend]
      split <;> simp
    map_smul' := by
      intro c x
      funext m k
      simp [ThetaVector.extend]
      }
  let T : (ThetaIndex d.n j → ℂ) →ₗ[ℂ] (ThetaIndex d.n j → ℂ) := {
    toFun := fun x ↦ restrictRows j (J (E x))
    map_add' := by intro x y; rw [map_add, map_add]; rfl
    map_smul' := by intro c x; rw [map_smul, map_smul]; rfl }
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have low (m : ℕ) (hm : m ≤ j) : E x m = 0 := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rw [← hJ (E x) m fun a ha ↦ ih a ha (ha.le.trans hm)]
        funext k
        exact congrFun hx ⟨⟨m, Nat.lt_succ_of_le hm⟩, k⟩
    funext i
    rw [← restrict_extend (d := d) x]
    exact congrFun (low i.1.val (Nat.le_of_lt_succ i.1.isLt)) i.2
  refine ⟨LinearEquiv.ofBijective T ⟨inj, (LinearMap.injective_iff_surjective).mp inj⟩, ?_⟩
  intro ξ
  let δ := E (restrictRows j ξ) - ξ
  have vanish (a : ℕ) (ha : a ≤ j) : δ a = 0 := by
    funext k
    simp [δ, E, ThetaVector.extend, ha, restrictRows]
  funext i
  have hi := Nat.le_of_lt_succ i.1.isLt
  have he := (hJ δ i.1.val (fun a ha ↦ vanish a (ha.le.trans hi))).trans (vanish _ hi)
  unfold δ at he
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at he
  exact congrFun he i.2

private def shear {I : Type} (L : (I → ℂ) →ₗ[ℂ] ℂ) :
    (ℂ × (I → ℂ)) ≃ₗ[ℂ] (ℂ × (I → ℂ)) where
  toFun x := (x.1 + L x.2, x.2)
  invFun x := (x.1 - L x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp; abel
  map_smul' c x := by simp [mul_add]

/-- The wall-to-completion derivative and the weighted scalar correction determine a unique change
of basis on finite theta vectors. -/
theorem existsUnique_changeOfBasis (h : Walls d) (j : ℕ) {u : ℂ} (hu : u.im < 0) :
    ∃! B, ChangeOfBasis h (fun k ↦ completion k u) u j B := by
  obtain ⟨J, hd, hJ⟩ := completion_variation h u hu
  obtain ⟨T, ht⟩ := finiteVariation J hJ j
  let D := (Pi.basisFun ℂ (ThetaIndex d.n j)).toDualEquiv
  let L : (ThetaIndex d.n j → ℂ) →ₗ[ℂ] ℂ :=
    (kappa * (d.τ - u))⁻¹ • (D.toLinearMap.flip (restrictRows j (Walls.weight h)))
  let B := (shear L).trans ((LinearEquiv.refl ℂ ℂ).prodCongr
    (D.trans (T.symm.dualMap.trans D.symm)))
  have scalar (x : ThetaVector d.n j) :
      (B x).1 = x.1 + pair (Walls.weight h) x / (kappa * (d.τ - u)) := by
    rw [pair_dual, div_eq_inv_mul]
    rfl
  have pos (x : ThetaVector d.n j) (ξ : Walls d) : pair (J ξ) (B x) = pair ξ x := by
    rw [pair_dual, pair_dual, ← ht]
    change D (D.symm (T.symm.dualMap (D x.2))) (T _) = D x.2 _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
  refine ⟨B, ⟨J, hd, fun x ↦ ⟨scalar x, pos x⟩⟩, ?_⟩
  rintro B' ⟨J', hd', hB'⟩
  have eq : J' = J := by
    ext ξ m k
    exact (hd' ξ m k).unique (hd ξ m k)
  subst J'
  apply LinearEquiv.ext
  intro x
  refine Prod.ext ((hB' x).1.trans (scalar x).symm) (D.injective ?_)
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := T.surjective v
  have he := ((hB' x).2 (ThetaVector.extend w)).trans (pos x _).symm
  rw [pair_dual, pair_dual, ← ht, restrict_extend] at he
  exact he

/-- The completed wall family determines a unique change of basis at each finite height. -/
theorem WallFamily.existsUnique_change {n r : ℕ} (F : WallFamily n r)
    (j : ℕ) (p : Parameters r) (hp : p ∈ F.domain)
    {u : ℂ} (hu : u.im < 0) : ∃! B, F.IsChange j p hp u B :=
  existsUnique_changeOfBasis (d := F.data p hp) (F.walls p) j hu

end FormalNeighborhoods
