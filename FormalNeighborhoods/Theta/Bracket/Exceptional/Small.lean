module

public import FormalNeighborhoods.Theta.Bracket.Exceptional.Rows

/-!
# Exceptional bracket quotients for the smaller theta pieces

The bracket spans for height three in degrees one and two, and height four in degree one, give the corresponding quotient dimensions.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis Filter ExceptionalBracket
open scoped Topology

private theorem row_one_three_zero (τ : UpperHalfPlane) :
    row (oneDegree τ) 1 2 (by decide) (by decide) 0 0 = 0 := by
  apply thetaPiece_eq_off
  intro z hz
  rw [row_apply _ _ _ _ _ _ _ hz]
  norm_num [oneDegree, poleIndex, poleExponentX, poleExponentY, monomial]

private theorem row_one_three_nonzero (τ : UpperHalfPlane) :
    row (oneDegree τ) 1 2 (by decide) (by decide) 0 1 ≠ 0 := by
  let d := oneDegree τ
  let f := thetaBasisByOrder d 1 (by decide) 0
  let g := thetaBasisByOrder d 2 (by decide) 1
  have hF : meromorphicOrderAt f.val (pole τ) = ↑(1 : ℤ) := by
    rw [thetaBasisByOrder_order]
    rfl
  have hG : meromorphicOrderAt g.val (pole τ) = ↑(0 : ℤ) := by
    rw [thetaBasisByOrder_order]
    rfl
  have ho : meromorphicOrderAt (row d 1 2 (by decide) (by decide) 0 1).val (pole τ) = 0 := by
    change meromorphicOrderAt (thetaBracket 1 2 f.val g.val) (pole τ) = _
    rw [thetaBracket_order 1 2
      ((TauCeti.mem_thetaSections_iff.mp f.property).1.analyticAt _).meromorphicAt
      ((TauCeti.mem_thetaSections_iff.mp g.property).1.analyticAt _).meromorphicAt hF hG (by decide)]
    decide
  intro he
  change row d 1 2 (by decide) (by decide) 0 1 = 0 at he
  rw [he] at ho
  simp at ho

private theorem span_one_three (τ : UpperHalfPlane) :
    thetaBracketSpan (oneDegree τ) 3 =
      ℂ ∙ row (oneDegree τ) 1 2 (by decide) (by decide) 0 1 := by
  let d := oneDegree τ
  let R := row d 1 2 (by decide) (by decide) 0 1
  apply le_antisymm
  · apply thetaBracketSpan_le_of_basis_mem
    intro a b ha hb hab i j
    have h : (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · fin_cases i
      fin_cases j
      · exact ⟨0, Submodule.zero_mem _, by
          change (0 : ThetaPiece d 3).val = (row d 1 2 (by decide) (by decide) 0 0).val
          exact (congrArg Subtype.val (row_one_three_zero τ)).symm⟩
      · exact ⟨R, Submodule.mem_span_singleton_self _, rfl⟩
    · fin_cases j
      fin_cases i
      · exact ⟨0, Submodule.zero_mem _, by
          change (0 : ThetaPiece d 3).val = (row d 2 1 (by decide) (by decide) 0 0).val
          rw [row_swap, row_one_three_zero]
          simp⟩
      · exact ⟨-R, Submodule.neg_mem _ (Submodule.mem_span_singleton_self _), by
          change (-R).val = (row d 2 1 (by decide) (by decide) 1 0).val
          exact (row_swap d (a := 2) (b := 1) (by decide) (by decide) 1 0).symm⟩
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (row_mem_span d 1 2 (by decide) (by decide) 0 1))

theorem finrank_poissonQuotient_three_degree_one (d : Data) (hn : d.n = 1) :
    Module.finrank ℂ (PoissonQuotient d 3) = 2 := by
  cases d with | mk n hpos τ ht =>
    change n = 1 at hn
    subst n
    let d := oneDegree ⟨τ,ht⟩
    change Module.finrank ℂ (PoissonQuotient d 3) = 2
    have hd : 0 < d.n*3 := by change 0 < 1 * 3; decide
    have : FiniteDimensional ℂ (ThetaPiece d 3) :=
      Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd ht 0 0)
    have hq := (thetaBracketSpan d 3).finrank_quotient_add_finrank
    have hspan : Module.finrank ℂ (thetaBracketSpan d 3) = 1 := by
      rw [span_one_three, finrank_span_singleton (row_one_three_nonzero _)]
    rw [hspan, TauCeti.finrank_thetaSections hd ht] at hq
    exact Nat.add_right_cancel hq

private def rowsOneFour (τ : UpperHalfPlane) (i : Fin 2) : ThetaPiece (oneDegree τ) 4 :=
  row (oneDegree τ) 1 3 (by decide) (by decide) 0 ⟨i.val + 1, by change i.val + 1 < 3; omega⟩

private theorem row_one_four_cross (τ : UpperHalfPlane) :
    row (oneDegree τ) 2 2 (by decide) (by decide) 0 1 = (2 : ℂ) • rowsOneFour τ 0 := by
  apply thetaPiece_eq_off
  intro z hz
  rw [rowsOneFour, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, row_apply _ _ _ _ _ _ _ hz,
    row_apply _ _ _ _ _ _ _ hz]
  simp only [deriv_monomial _ _ _ hz]
  norm_num [oneDegree, poleIndex, poleExponentX, poleExponentY, monomial]
  ring

private theorem span_one_four (τ : UpperHalfPlane) :
    thetaBracketSpan (oneDegree τ) 4 = Submodule.span ℂ (Set.range (rowsOneFour τ)) := by
  let d := oneDegree τ
  let S := Submodule.span ℂ (Set.range (rowsOneFour τ))
  have h0 : (0 : ThetaPiece d 4) ∈ S := S.zero_mem
  have hR (k : Fin 2) : rowsOneFour τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have h : (a=1 ∧ b=3) ∨ (a=2 ∧ b=2) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · fin_cases i
      fin_cases j
      · refine ⟨0, h0, ?_⟩
        change (0 : ThetaPiece d 4).val = (row d 1 3 (by decide) (by decide) 0 0).val
        have he : row d 1 3 (by decide) (by decide) 0 0 = 0 := row_zero_zero d 1 3 (by decide) (by decide)
        rw [he]
      · exact ⟨rowsOneFour τ 0, hR 0, rfl⟩
      · exact ⟨rowsOneFour τ 1, hR 1, rfl⟩
    · fin_cases i <;> fin_cases j
      · refine ⟨0, h0, ?_⟩
        change (0 : ThetaPiece d 4).val = (row d 2 2 (by decide) (by decide) 0 0).val
        have he : row d 2 2 (by decide) (by decide) 0 0 = 0 := row_zero_zero d 2 2 (by decide) (by decide)
        rw [he]
      · refine ⟨(2 : ℂ) • rowsOneFour τ 0, S.smul_mem _ (hR 0), ?_⟩
        change ((2 : ℂ) • rowsOneFour τ 0).val = (row d 2 2 (by decide) (by decide) 0 1).val
        rw [row_one_four_cross]
      · refine ⟨-(2 : ℂ) • rowsOneFour τ 0, S.smul_mem _ (hR 0), ?_⟩
        change (-(2 : ℂ) • rowsOneFour τ 0).val = (row d 2 2 (by decide) (by decide) 1 0).val
        rw [row_swap, row_one_four_cross]
        simp only [SetLike.val_smul, neg_smul]
      · refine ⟨0, h0, ?_⟩
        change (0 : ThetaPiece d 4).val =
          (thetaBracketLinear 2 2 (thetaBasisByOrder d 2 (by decide) 1)
            (thetaBasisByOrder d 2 (by decide) 1)).val
        funext z
        let u := thetaBasisByOrder d 2 (by decide) 1
        change (0 : ℂ) = (2 * u.val z * deriv u.val z - 2 * u.val z * deriv u.val z) / kappa
        simp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact row_mem_span d 1 3 (by decide) (by decide) 0 ⟨k.val+1, by change k.val+1<3; omega⟩

theorem finrank_poissonQuotient_four_degree_one (d : Data) (hn : d.n = 1) :
    Module.finrank ℂ (PoissonQuotient d 4) = 2 := by
  cases d with | mk n hpos τ ht =>
    change n = 1 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ,ht⟩
    let d := oneDegree t
    change Module.finrank ℂ (PoissonQuotient d 4) = 2
    have hord (i : Fin 2) : meromorphicOrderAt (rowsOneFour t i).val (pole t) = ↑(1-(i.val : ℤ)) := by
      fin_cases i
      · exact row_order d 1 3 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
      · exact row_order d 1 3 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
    have hl := theta_linearIndependent_of_order (rowsOneFour t) (pole t)
      (fun i ↦ by rw [hord]; exact WithTop.coe_ne_top)
      (fun i j he ↦ by
        change meromorphicOrderAt (rowsOneFour t i).val (pole t) =
          meromorphicOrderAt (rowsOneFour t j).val (pole t) at he
        rw [hord, hord, WithTop.coe_inj] at he
        exact Fin.ext (by omega))
    have hd : 0 < d.n*4 := by change 0 < 1 * 4; decide
    have : FiniteDimensional ℂ (ThetaPiece d 4) :=
      Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd ht 0 0)
    have hq := (thetaBracketSpan d 4).finrank_quotient_add_finrank
    have hspan : Module.finrank ℂ (thetaBracketSpan d 4) = 2 := by
      rw [span_one_four, finrank_span_eq_card hl, Fintype.card_fin]
    rw [hspan, TauCeti.finrank_thetaSections hd ht] at hq
    exact Nat.add_right_cancel hq

private def rowsTwoThree (τ : UpperHalfPlane) (i : Fin 4) : ThetaPiece (twoDegree τ) 3 :=
  match i.val with
  | 0 => row (twoDegree τ) 1 2 (by decide) (by decide) 0 1
  | 1 => row (twoDegree τ) 1 2 (by decide) (by decide) 0 2
  | 2 => row (twoDegree τ) 1 2 (by decide) (by decide) 0 3
  | _ => row (twoDegree τ) 1 2 (by decide) (by decide) 1 2

private theorem rowsTwoThree_relations (τ : UpperHalfPlane) :
    row (twoDegree τ) 1 2 (by decide) (by decide) 1 0 = (-2 : ℂ) • rowsTwoThree τ 0 ∧
    row (twoDegree τ) 1 2 (by decide) (by decide) 1 1 = (-(1/2) : ℂ) • rowsTwoThree τ 2 ∧
    row (twoDegree τ) 1 2 (by decide) (by decide) 1 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply thetaPiece_eq_off
    intro z hz
    simp only [rowsTwoThree, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
      Pi.zero_apply, row_apply _ _ _ _ _ _ _ hz, deriv_monomial _ _ _ hz]
    norm_num [twoDegree, poleIndex, poleExponentX, poleExponentY, monomial]
    try
      rw [row_apply _ _ _ _ _ _ _ hz]
      simp only [deriv_monomial _ _ _ hz]
      norm_num [twoDegree, poleIndex, poleExponentX, poleExponentY, monomial]
  · ring
  · ring
  · exact Or.inl (Or.inr (by ring))

private theorem span_two_three (τ : UpperHalfPlane) :
    thetaBracketSpan (twoDegree τ) 3 = Submodule.span ℂ (Set.range (rowsTwoThree τ)) := by
  let d := twoDegree τ
  let S := Submodule.span ℂ (Set.range (rowsTwoThree τ))
  have h0 : (0 : ThetaPiece d 3) ∈ S := S.zero_mem
  have hR (k : Fin 4) : rowsTwoThree τ k ∈ S := Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨h10, h11, h13⟩ := rowsTwoThree_relations τ
  apply le_antisymm
  · apply thetaBracketSpan_le_of_ordered_basis_mem
    intro a b ha hb hab hle i j
    have h₁ : a = 1 := by omega
    have h₂ : b = 2 := by omega
    subst a
    subst b
    fin_cases i <;> fin_cases j
    · refine ⟨0, h0, ?_⟩
      change (0 : ThetaPiece d 3).val = (row d 1 2 (by decide) (by decide) 0 0).val
      have he : row d 1 2 (by decide) (by decide) 0 0 = 0 := row_zero_zero d 1 2 (by decide) (by decide)
      rw [he]
    · exact ⟨rowsTwoThree τ 0, hR 0, rfl⟩
    · exact ⟨rowsTwoThree τ 1, hR 1, rfl⟩
    · exact ⟨rowsTwoThree τ 2, hR 2, rfl⟩
    · exact ⟨(-2 : ℂ) • rowsTwoThree τ 0, S.smul_mem _ (hR 0), congrArg Subtype.val h10.symm⟩
    · exact ⟨(-(1/2) : ℂ) • rowsTwoThree τ 2, S.smul_mem _ (hR 2), congrArg Subtype.val h11.symm⟩
    · exact ⟨rowsTwoThree τ 3, hR 3, rfl⟩
    · exact ⟨0, h0, congrArg Subtype.val h13.symm⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> exact row_mem_span d 1 2 (by decide) (by decide) _ _

theorem finrank_poissonQuotient_three_degree_two (d : Data) (hn : d.n = 2) :
    Module.finrank ℂ (PoissonQuotient d 3) = 2 := by
  cases d with | mk n hpos τ ht =>
    change n = 2 at hn
    subst n
    let t : UpperHalfPlane := ⟨τ,ht⟩
    let d := twoDegree t
    change Module.finrank ℂ (PoissonQuotient d 3) = 2
    have hord (i : Fin 4) : meromorphicOrderAt (rowsTwoThree t i).val (pole t) = ↑(3-(i.val : ℤ)) := by
      fin_cases i
      · exact row_order d 1 2 (by decide) (by decide) 0 1 (by change (0 : ℤ) ≠ 2; decide)
      · exact row_order d 1 2 (by decide) (by decide) 0 2 (by change (0 : ℤ) ≠ 3; decide)
      · exact row_order d 1 2 (by decide) (by decide) 0 3 (by change (0 : ℤ) ≠ 4; decide)
      · exact row_order d 1 2 (by decide) (by decide) 1 2 (by change (4 : ℤ) ≠ 3; decide)
    have hl := theta_linearIndependent_of_order (rowsTwoThree t) (pole t)
      (fun i ↦ by rw [hord]; exact WithTop.coe_ne_top)
      (fun i j he ↦ by
        change meromorphicOrderAt (rowsTwoThree t i).val (pole t) =
          meromorphicOrderAt (rowsTwoThree t j).val (pole t) at he
        rw [hord, hord, WithTop.coe_inj] at he
        exact Fin.ext (by omega))
    have hd : 0 < d.n*3 := by change 0 < 2 * 3; decide
    have : FiniteDimensional ℂ (ThetaPiece d 3) :=
      Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd ht 0 0)
    have hq := (thetaBracketSpan d 3).finrank_quotient_add_finrank
    have hspan : Module.finrank ℂ (thetaBracketSpan d 3) = 4 := by
      rw [span_two_three, finrank_span_eq_card hl, Fintype.card_fin]
    rw [hspan, TauCeti.finrank_thetaSections hd ht] at hq
    exact Nat.add_right_cancel hq

end FormalNeighborhoods
