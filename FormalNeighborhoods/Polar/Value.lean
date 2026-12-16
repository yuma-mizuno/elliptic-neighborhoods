module

public import FormalNeighborhoods.Polar.Linear

/-! The finite list of unit variations represents the standard projection. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods
open PowerSeries WallConstantTerm
variable {d : Data} {h : Walls d} {F G : Series} {M : ℕ} {ss : List ℚ}
    {x y : ThetaVector d.n M}

theorem Entire.wallPrefix (h : Walls d) (ss : List ℚ) (eF : Entire F) :
    Entire (wallPrefix h ss F) := by
  induction ss with
  | nil => exact eF
  | cons s ss ih => exact (entire_wall h s).poleFlow ih 0

theorem entire_variation (h ξ : Walls d) (ss : List ℚ) : Entire (wallVariation h ξ ss) :=
  Entire.sum ss.toFinset (fun s ↦ (entire_wall ξ s).wallPrefix h _)

private theorem wallPrefix_lin {ι : Type} [Fintype ι] (h : Walls d) (ss : List ℚ)
    (U : ι → Series) (eU : ∀ i, Entire (U i)) (c : ι → ℂ) :
    wallPrefix h ss (∑ i, c i • U i) = ∑ i, c i • wallPrefix h ss (U i) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change poleFlow 0 (wall h s) (wallPrefix h ss _) = _
    rw [ih, poleFlow_sum _ (entire_wall h s) _ _ (fun i ↦ ((eU i).wallPrefix h ss).smul (c i))]
    exact Finset.sum_congr rfl fun i _ ↦ poleFlow_smul 0 (entire_wall h s)
      ((eU i).wallPrefix h ss) (c i)

/-- The single-coefficient wall sequence corresponding to a theta coordinate index. -/
def coordinateWall (i : ThetaIndex d.n M) : Walls d := atom i.1.val i.2

private theorem wall_atoms (M : ℕ) (ξ : Walls d) (s : ℚ) :
    AgreeBelow (M+1) (wall ξ s)
      (∑ i : ThetaIndex d.n M, ξ i.1.val i.2 • wall (coordinateWall i) s) := by
  intro j hj
  rw [Fintype.sum_sigma, map_sum, Finset.sum_eq_single (⟨j,hj⟩ : Fin (M+1))]
  · funext z
    simp only [map_sum, Finset.sum_apply, coeff_smul, wall, coeff_mk, Walls.entry, coordinateWall,
      atom, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [Pi.single_apply, Finset.sum_ite_eq]
  · intro a _ ha
    have hn : j ≠ a.val := fun e ↦ ha (Fin.ext e.symm)
    funext z
    simp [map_sum, Finset.sum_apply, wall, Walls.entry, coordinateWall, atom, Pi.single_eq_of_ne hn]
  · simp

theorem variation_atoms (M : ℕ) (h ξ : Walls d) (ss : List ℚ) :
    AgreeBelow (M+1) (wallVariation h ξ ss)
      (∑ i : ThetaIndex d.n M, ξ i.1.val i.2 • wallVariation h (coordinateWall i) ss) := by
  intro j hj
  simp only [wallVariation, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let ts := ss.filter fun t ↦ decide (t < s)
  have he (ts : List ℚ) : AgreeBelow (M+1) (wallPrefix h ts (wall ξ s))
      (wallPrefix h ts (∑ i : ThetaIndex d.n M, ξ i.1.val i.2 • wall (coordinateWall i) s)) := by
    induction ts with
    | nil => exact wall_atoms M ξ s
    | cons t ts ih =>
      exact AgreeBelow.flow (D := poleDerivative) (a := 0)
        (show AgreeBelow (M+1) (wall h t) (wall h t) from fun _ _ ↦ rfl) ih
  have e := he ts j hj
  rw [wallPrefix_lin h ts (fun i ↦ wall (coordinateWall i) s)
      (fun i ↦ entire_wall _ _) (fun i : ThetaIndex d.n M ↦ ξ i.1.val i.2), map_sum] at e
  exact e

/-- The scalar and theta coordinates obtained by evaluating the constant-term formula on the
coordinate walls. -/
def standardValue (h : Walls d) (M : ℕ) (ss : List ℚ) (F : Series) : ThetaVector d.n M :=
  (transverseCT M F, fun i ↦ transverseCT M (wallVariation h (coordinateWall i) ss * F))

theorem standardValue_spec (h : Walls d) (M : ℕ) (ss : List ℚ) (eF : Entire F) :
    IsStandardValue h M ss F (standardValue h M ss F) := by
  refine ⟨rfl, fun ξ ↦ ?_⟩
  let U (i : ThetaIndex d.n M) := wallVariation h (coordinateWall i) ss
  have e := (variation_atoms M h ξ ss).mul
    (show AgreeBelow (M+1) F F from fun _ _ ↦ rfl) M (Nat.lt_succ_self _)
  have he (i : ThetaIndex d.n M) : Entire ((ξ i.1.val i.2 • U i)*F) :=
    ((entire_variation _ _ _).smul _).mul eF
  rw [transverseCT, e, Finset.sum_mul]
  change _ = transverseCT M (∑ i, (ξ i.1.val i.2 • U i)*F)
  rw [transverseCT_sum _ _ _ he, pair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_mul_assoc, transverseCT_smul]
  rfl

theorem IsStandardValue.eq (hx : IsStandardValue h M ss F x) : x = standardValue h M ss F := by
  refine Prod.ext hx.1 (funext fun i ↦ ?_)
  rw [← pair_atom (d := d) (Nat.le_of_lt_succ i.1.isLt) i.2 x, hx.2]
  rfl

theorem standardValue_sub (h : Walls d) (M : ℕ) (ss : List ℚ) (eF : Entire F) (eG : Entire G) :
    standardValue h M ss (F-G) = standardValue h M ss F - standardValue h M ss G := by
  refine Prod.ext (transverseCT_sub M eF eG) (funext fun i ↦ ?_)
  simp only [standardValue, Prod.snd_sub, Pi.sub_apply, mul_sub]
  exact transverseCT_sub M ((entire_variation _ _ _).mul eF) ((entire_variation _ _ _).mul eG)

theorem standardValue_smul (h : Walls d) (M : ℕ) (ss : List ℚ) (c : ℂ) (F : Series) :
    standardValue h M ss (c • F) = c • standardValue h M ss F := by
  exact Prod.ext (transverseCT_smul M c F) (funext fun i ↦ by
    simp only [standardValue, mul_smul_comm, transverseCT_smul, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul])

theorem standardValue_agree (h : Walls d) (ss : List ℚ) (he : AgreeBelow (M+1) F G) :
    standardValue h M ss F = standardValue h M ss G := by
  have e (U : Series) := (show AgreeBelow (M+1) U U from fun _ _ ↦ rfl).mul he M (Nat.lt_succ_self M)
  exact Prod.ext (by simp only [standardValue, transverseCT, he M (Nat.lt_succ_self M)])
    (funext fun i ↦ by simp only [standardValue, transverseCT, e])

end FormalNeighborhoods
