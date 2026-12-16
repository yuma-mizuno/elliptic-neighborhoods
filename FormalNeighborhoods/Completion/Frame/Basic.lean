module

public import FormalNeighborhoods.Naturality.Marking.Defs
public import FormalNeighborhoods.Completion.Jacobian

/-! Pairing formulas for the inverse change of coordinates and the connection. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open Completion
variable {n r j : ℕ} {d : Data} {u : ℂ}

/-- The wall vector with one specified coefficient equal to one and all other coefficients zero. -/
def unitWall (i : ThetaIndex d.n j) : Walls d := ThetaVector.extend (Pi.single i 1)

theorem unitWall_eval (k i : ThetaIndex d.n j) :
    unitWall k i.1.val i.2 = if k = i then 1 else 0 := by
  simp [unitWall, ThetaVector.extend, Nat.le_of_lt_succ i.1.isLt, Pi.single_apply, eq_comm]

theorem pair_unitWall (i : ThetaIndex d.n j) (x : ThetaVector d.n j) :
    pair (d := d) (unitWall i) x = x.2 i := by
  simp only [pair, unitWall_eval (d := d), ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

theorem sum_unitWalls (ξ : Walls d) (j : ℕ) {m : ℕ} (hm : m ≤ j) :
    (∑ i : ThetaIndex d.n j, ξ i.1.val i.2 • (unitWall i : Walls d)) m = ξ m := by
  funext k
  let l : ThetaIndex d.n j := ⟨⟨m, Nat.lt_succ_of_le hm⟩,k⟩
  have he (i : ThetaIndex d.n j) : (unitWall i : Walls d) m k = if i = l then 1 else 0 :=
    unitWall_eval (d := d) i l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

theorem pair_linearized (c ξ : Walls d) (u : ℂ) (x : ThetaVector d.n j) :
    pair (linearized c u ξ) x =
      ∑ i : ThetaIndex d.n j, ξ i.1.val i.2 * pair (linearized c u (unitWall i)) x := by
  let η := ∑ i : ThetaIndex d.n j, ξ i.1.val i.2 • (unitWall i : Walls d)
  have he : pair (linearized c u ξ) x = pair (linearized c u η) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e : linearized c u ξ i.1.val = linearized c u η i.1.val :=
      linearized_congr c u (fun a ha ↦ (sum_unitWalls ξ j
        (ha.le.trans (Nat.le_of_lt_succ i.1.isLt))).symm)
    rw [e]
  rw [he]
  simp only [η, map_sum, map_smul, pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

namespace WallFamily
variable (F : WallFamily n r) {p : Parameters r}

theorem change_spec (j : ℕ) (hp : p ∈ F.domain) (hu : u.im < 0) :
    F.IsChange j p hp u (F.change j p u) := by
  rw [change, dite_eq_left hp]
  exact Classical.epsilon_spec (F.existsUnique_change j p hp hu).exists

theorem inverse_pair (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j)
    (ξ : Walls (F.data p hp)) :
    pair ξ ((F.change j p u).symm x) = pair (jac (F.walls p) u ξ) x := by
  obtain ⟨J,hJ,hB⟩ := F.change_spec j hp hu
  have e : J = jac (d := F.data p hp) (F.walls p) u := by
    ext v m k
    exact (hJ v m k).unique (jac_spec _ _ _ _ _)
  have he := (hB ((F.change j p u).symm x)).2 ξ
  erw [LinearEquiv.apply_symm_apply, e] at he
  exact he.symm

theorem inverse_scalar (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j) :
    ((F.change j p u).symm x).1 = x.1 -
      pair (d := F.data p hp) (Walls.weight (completion (F.walls p) u)) x / (kappa * (p.1-u)) := by
  obtain ⟨_,_,hB⟩ := F.change_spec j hp hu
  have e := (hB ((F.change j p u).symm x)).1
  erw [LinearEquiv.apply_symm_apply] at e
  erw [eq_sub_iff_add_eq, ← completion_variation_weight (d := F.data p hp) (F.walls p) u (jac (F.walls p) u) (fun ξ ↦ jac_spec _ ξ u),
    ← F.inverse_pair hp hu]
  exact e.symm

theorem inverse_row (hp : p ∈ F.domain) (hu : u.im < 0) (x : ThetaVector n j)
    (i : ThetaIndex n j) :
    ((F.change j p u).symm x).2 i = pair (d := F.data p hp)
      (jac (F.walls p) u (unitWall i)) x := by
  erw [← F.inverse_pair hp hu, pair_unitWall]

theorem connection_scalar (hp : p ∈ F.domain) (x : ThetaVector n j) (u : ℂ) :
    (F.connection j p u x).1 = pair (d := F.data p hp)
      (Walls.weight (completion (F.walls p) u)) x /
        (8 * Real.pi * Complex.I * ((p.1-u)/(2*Complex.I))^2) := by
  simp only [connection, dite_eq_left hp, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply, Prod.fst_sum, Prod.smul_fst,
    smul_eq_mul, pair, Walls.weight, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem connection_row (hp : p ∈ F.domain) (x : ThetaVector n j) (u : ℂ) (i : ThetaIndex n j) :
    (F.connection j p u x).2 i = pair (d := F.data p hp)
      (linearized (completion (F.walls p) u) u (unitWall i)) x := by
  simp only [connection, dite_eq_left hp, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.snd_apply, Prod.snd_sum, Prod.smul_snd,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pair]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]
  exact congrArg (· * x.2 k)
    (linearized_spec (d := F.data p hp) _ (unitWall i) u k.1.val k.2).deriv

theorem connection_pair (hp : p ∈ F.domain) (x : ThetaVector n j) (u : ℂ)
    (ξ : Walls (F.data p hp)) :
    pair ξ (F.connection j p u x) = pair (linearized (completion (F.walls p) u) u ξ) x := by
  erw [pair_linearized]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) (F.connection_row hp x u i)

end WallFamily
end FormalNeighborhoods
