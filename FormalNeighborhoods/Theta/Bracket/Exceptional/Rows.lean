module

public import FormalNeighborhoods.Theta.Bracket.SmallHeights

/-!
# Bracket rows in the theta basis

Bracket values and orders in the Weierstrass basis give a dimension criterion for the exceptional Poisson quotients.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis Filter
open scoped Topology

/-- It suffices to check a proposed span on the brackets of basis vectors. -/
theorem thetaBracketSpan_le_of_basis_mem (d : Data) {m : ℕ} (S : Submodule ℂ (ThetaPiece d m))
    (h : ∀ a b (ha : 0 < a) (hb : 0 < b), a+b=m → ∀ i j,
      ∃ U ∈ S, U.val = thetaBracket a b (thetaBasisByOrder d a ha i).val
        (thetaBasisByOrder d b hb j).val) : thetaBracketSpan d m ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro U ⟨a, b, f, g, ha, hb, hab, he⟩
  subst m
  let F := thetaBasisByOrder d a ha
  let G := thetaBasisByOrder d b hb
  have hU : U = thetaBracketLinear a b f g := Subtype.ext he
  rw [hU, ← F.sum_repr f, ← G.sum_repr g]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  obtain ⟨V, hV, hV'⟩ := h a b ha hb rfl i j
  have heV : V = thetaBracketLinear a b (F i) (G j) := Subtype.ext hV'
  exact heV ▸ hV

namespace ExceptionalBracket

theorem thetaPiece_eq_off (d : Data) (m : ℕ) {f g : ThetaPiece d m}
    (h : ∀ z, thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0 → f.val z = g.val z) : f = g := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  have hf : AnalyticOnNhd ℂ f.val Set.univ :=
    fun z _ ↦ (TauCeti.mem_thetaSections_iff.mp f.property).1.analyticAt z
  have hg : AnalyticOnNhd ℂ g.val Set.univ :=
    fun z _ ↦ (TauCeti.mem_thetaSections_iff.mp g.property).1.analyticAt z
  obtain ⟨w, hw⟩ := (thetaOne_eventually_ne_zero τ (pole τ)).exists
  have he : f.val =ᶠ[𝓝 w] g.val := by
    filter_upwards [(thetaOne_analytic τ w).continuousAt.eventually_ne hw] with z hz
    exact h z hz
  exact Subtype.ext (hf.eq_of_eventuallyEq hg he)

private theorem thetaBracket_swap (a b : ℕ) (f g : ℂ → ℂ) :
    thetaBracket a b f g = -thetaBracket b a g f := by
  funext z
  simp only [thetaBracket, Pi.neg_apply]
  ring

abbrev oneDegree (τ : UpperHalfPlane) : Data := ⟨1, Nat.one_pos, τ, τ.im_pos⟩

def row (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) : ThetaPiece d (a+b) :=
  thetaBracketLinear a b (thetaBasisByOrder d a ha i) (thetaBasisByOrder d b hb j)

theorem row_apply (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) {z : ℂ} (hz : thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) :
    (row d a b ha hb i j).val z =
      thetaOne ⟨d.τ,d.hτ⟩ z ^ (d.n*(a+b)) *
        (b * monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex j)) (poleExponentY (poleIndex j)) z *
            deriv (monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex i)) (poleExponentY (poleIndex i))) z -
          a * monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex i)) (poleExponentY (poleIndex i)) z *
            deriv (monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex j)) (poleExponentY (poleIndex j))) z) / kappa := by
  rw [row, thetaBracketLinear_apply_val, thetaBasisByOrder_apply, thetaBasisByOrder_apply]
  exact thetaBracket_monomial_apply d ha hb _ _ hz

theorem row_mem_span (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) :
    row d a b ha hb i j ∈ thetaBracketSpan d (a+b) :=
  Submodule.subset_span ⟨a, b, _, _, ha, hb, rfl, rfl⟩

theorem row_swap (d : Data) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) :
    (row d a b ha hb i j).val = -(row d b a hb ha j i).val :=
  thetaBracket_swap a b _ _

theorem thetaBracketSpan_le_of_ordered_basis_mem (d : Data) {m : ℕ}
    (S : Submodule ℂ (ThetaPiece d m))
    (h : ∀ a b (ha : 0 < a) (hb : 0 < b), a+b=m → a ≤ b → ∀ i j,
      ∃ U ∈ S, U.val = thetaBracket a b (thetaBasisByOrder d a ha i).val
        (thetaBasisByOrder d b hb j).val) : thetaBracketSpan d m ≤ S := by
  apply thetaBracketSpan_le_of_basis_mem
  intro a b ha hb hab i j
  rcases le_total a b with hle | hge
  · exact h a b ha hb hab hle i j
  · obtain ⟨U, hU, hval⟩ := h b a hb ha (by rw [add_comm, hab]) hge j i
    exact ⟨-U, S.neg_mem hU, by rw [Submodule.coe_neg, hval, ← thetaBracket_swap]⟩

theorem row_order (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (h : (b : ℤ) * poleIndex i ≠ (a : ℤ) * poleIndex j) :
    meromorphicOrderAt (row d a b ha hb i j).val (pole ⟨d.τ,d.hτ⟩) =
      ↑(((d.n*(a+b) : ℕ) : ℤ) - poleIndex i - poleIndex j - 1) := by
  let f := thetaBasisByOrder d a ha i
  let g := thetaBasisByOrder d b hb j
  have hf := ((TauCeti.mem_thetaSections_iff.mp f.property).1.analyticAt (pole ⟨d.τ,d.hτ⟩)).meromorphicAt
  have hg := ((TauCeti.mem_thetaSections_iff.mp g.property).1.analyticAt (pole ⟨d.τ,d.hτ⟩)).meromorphicAt
  have hF := thetaBasisByOrder_order d a ha i
  have hG := thetaBasisByOrder_order d b hb j
  have h' : (b : ℤ) * (((d.n*a : ℕ) : ℤ) - poleIndex i) ≠
      (a : ℤ) * (((d.n*b : ℕ) : ℤ) - poleIndex j) := by
    intro he
    apply h
    push_cast at he
    linear_combination -he
  change meromorphicOrderAt (thetaBracket a b f.val g.val) (pole ⟨d.τ,d.hτ⟩) = _
  rw [thetaBracket_order a b hf hg hF hG h']
  congr 1
  push_cast
  ring

theorem row_zero_zero (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    row d a b ha hb
      ⟨0, Nat.mul_pos d.hn ha⟩ ⟨0, Nat.mul_pos d.hn hb⟩ = 0 := by
  apply thetaPiece_eq_off
  intro z hz
  rw [row_apply _ _ _ _ _ _ _ hz]
  simp only [deriv_monomial _ _ _ hz]
  simp [poleIndex, poleExponentX, poleExponentY, monomial]

abbrev twoDegree (τ : UpperHalfPlane) : Data := ⟨2, by decide, τ, τ.im_pos⟩

private theorem kappa_nonzero : kappa ≠ 0 := by
  unfold kappa
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def weightedRow (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) : ThetaPiece d (a+b) :=
  kappa • row d a b ha hb i j

theorem weightedRow_apply (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) {z : ℂ} (hz : thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0) :
    (weightedRow d a b ha hb i j).val z =
      thetaOne ⟨d.τ,d.hτ⟩ z ^ (d.n*(a+b)) *
        (b * monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex j)) (poleExponentY (poleIndex j)) z *
            deriv (monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex i)) (poleExponentY (poleIndex i))) z -
          a * monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex i)) (poleExponentY (poleIndex i)) z *
            deriv (monomial ⟨d.τ,d.hτ⟩ (poleExponentX (poleIndex j)) (poleExponentY (poleIndex j))) z) := by
  simp only [weightedRow, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, row_apply _ _ _ _ _ _ _ hz]
  rw [mul_comm kappa, div_mul_cancel₀ _ kappa_nonzero]

theorem weightedRow_order (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b))
    (h : (b : ℤ) * poleIndex i ≠ (a : ℤ) * poleIndex j) :
    meromorphicOrderAt (weightedRow d a b ha hb i j).val (pole ⟨d.τ,d.hτ⟩) =
      ↑(((d.n*(a+b) : ℕ) : ℤ) - poleIndex i - poleIndex j - 1) := by
  rw [weightedRow, SetLike.val_smul, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt kappa_nonzero]
  exact row_order d a b ha hb i j h

theorem weightedRow_mem (d : Data) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) :
    weightedRow d a b ha hb i j ∈ thetaBracketSpan d (a+b) :=
  Submodule.smul_mem _ _ (row_mem_span d a b ha hb i j)

theorem row_mem_of_weightedRow_mem {d : Data} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin (d.n*a)) (j : Fin (d.n*b)) {S : Submodule ℂ (ThetaPiece d (a+b))}
    (h : weightedRow d a b ha hb i j ∈ S) : row d a b ha hb i j ∈ S := by
  simpa only [weightedRow, smul_smul, inv_mul_cancel₀ kappa_nonzero, one_smul] using S.smul_mem kappa⁻¹ h

abbrev threeDegree (τ : UpperHalfPlane) : Data := ⟨3, by decide, τ, τ.im_pos⟩

private theorem low_row_order (d : Data) (m : ℕ) (hN : 2 ≤ d.n*m) (L : ThetaPiece d m)
    (hL : ∀ {z : ℂ}, thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0 →
      L.val z = thetaOne ⟨d.τ,d.hτ⟩ z ^ (d.n*m) *
        (4 * cubicA ⟨d.τ,d.hτ⟩ * X ⟨d.τ,d.hτ⟩ z + 6 * cubicB ⟨d.τ,d.hτ⟩)) :
    meromorphicOrderAt L.val (pole ⟨d.τ,d.hτ⟩) =
      ↑(((d.n*m : ℕ) : ℤ) - if cubicA ⟨d.τ,d.hτ⟩ = 0 then 0 else 2) := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let F : ThetaPiece d m := monomialSection τ (d.n*m) 1 0 (by omega)
  let G : ThetaPiece d m := monomialSection τ (d.n*m) 0 0 (by omega)
  have he : L = (4 * cubicA τ) • F + (6 * cubicB τ) • G := by
    apply thetaPiece_eq_off
    intro z hz
    simp only [hL hz, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    dsimp only [F, G]
    rw [monomialSection_apply _ _ _ _ _ hz, monomialSection_apply _ _ _ _ _ hz]
    simp [monomial]
    ring
  have hF : meromorphicOrderAt F.val (pole τ) = ↑(((d.n*m : ℕ) : ℤ) - 2) := by
    dsimp only [F]
    rw [monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
    norm_num
  have hG : meromorphicOrderAt G.val (pole τ) = ↑((d.n*m : ℕ) : ℤ) := by
    dsimp only [G]
    rw [monomialSection_order _ _ _ _ _ (pole_is_zero τ)]
    norm_num
  change meromorphicOrderAt L.val (pole τ) = ↑(((d.n*m : ℕ) : ℤ) - if cubicA τ = 0 then 0 else 2)
  by_cases ha : cubicA τ = 0
  · have hb : cubicB τ ≠ 0 := by
      intro hb
      exact cubic_discriminant τ (by rw [ha, hb]; norm_num)
    rw [he, ite_eq_left ha, ha, mul_zero, zero_smul, zero_add, sub_zero, SetLike.val_smul,
      meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (mul_ne_zero (by norm_num) hb), hG]
  · have hα : (4 * cubicA τ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ha
    rw [he, ite_eq_right ha]
    by_cases hb : cubicB τ = 0
    · rw [hb, mul_zero, zero_smul, add_zero, SetLike.val_smul,
        meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hα, hF]
    · have hβ : (6 * cubicB τ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hb
      have hf := ((TauCeti.mem_thetaSections_iff.mp F.property).1.analyticAt (pole τ)).meromorphicAt
      have hg := ((TauCeti.mem_thetaSections_iff.mp G.property).1.analyticAt (pole τ)).meromorphicAt
      have hlt : meromorphicOrderAt ((4 * cubicA τ) • F.val) (pole τ) <
          meromorphicOrderAt ((6 * cubicB τ) • G.val) (pole τ) := by
        rw [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hα,
          meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hβ, hF, hG]
        norm_cast
        omega
      rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
        meromorphicOrderAt_add_eq_left_of_lt (hg.const_smul _) hlt,
        meromorphicOrderAt_const_smul_eq_meromorphicOrderAt hα, hF]

theorem finrank_poissonQuotient_of_exceptional_rows (d : Data) (m : ℕ) (hm : 0 < m)
    (N : ℕ) (hN : d.n*m = N) (hN' : 3 ≤ N) (W : Fin (N-1) → ThetaPiece d m)
    (hspan : thetaBracketSpan d m = Submodule.span ℂ (Set.range W))
    (hL : ∀ {z : ℂ}, thetaOne ⟨d.τ,d.hτ⟩ z ≠ 0 →
      (W ⟨0, by omega⟩).val z = thetaOne ⟨d.τ,d.hτ⟩ z ^ (d.n*m) *
        (4 * cubicA ⟨d.τ,d.hτ⟩ * X ⟨d.τ,d.hτ⟩ z + 6 * cubicB ⟨d.τ,d.hτ⟩))
    (ho : ∀ (i : Fin (N-1)), i.val ≠ 0 →
      meromorphicOrderAt (W i).val (pole ⟨d.τ,d.hτ⟩) = ↑((N : ℤ) - (i.val : ℤ) - 2)) :
    Module.finrank ℂ (PoissonQuotient d m) = 1 := by
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let ord : Fin (N-1) → ℤ := fun i ↦
    if i.val = 0 then (N : ℤ) - (if cubicA τ = 0 then 0 else 2)
    else (N : ℤ) - (i.val : ℤ) - 2
  have hord (i : Fin (N-1)) : meromorphicOrderAt (W i).val (pole τ) = ↑(ord i) := by
    by_cases hi : i.val = 0
    · have hzero : (⟨0, by omega⟩ : Fin (N-1)).val = 0 := rfl
      have hzi : i = ⟨0, by omega⟩ := Fin.ext (hi.trans hzero.symm)
      rw [hzi]
      simpa only [ord, Fin.val_mk, ite_eq_left rfl, hN] using low_row_order d m (by omega) (W ⟨0, by omega⟩) hL
    · simpa only [ord, ite_eq_right hi] using ho i hi
  have hord_inj : Function.Injective ord := by
    intro i j hij
    apply Fin.ext
    unfold ord at hij
    split at hij <;> split at hij
    all_goals omega
  have hl := theta_linearIndependent_of_order W (pole τ)
    (fun i ↦ by rw [hord]; exact WithTop.coe_ne_top)
    (fun i j he ↦ by
      change meromorphicOrderAt (W i).val (pole τ) = meromorphicOrderAt (W j).val (pole τ) at he
      rw [hord, hord, WithTop.coe_inj] at he
      exact hord_inj he)
  have hd : 0 < d.n*m := Nat.mul_pos d.hn hm
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd d.hτ 0 0)
  have hq := (thetaBracketSpan d m).finrank_quotient_add_finrank
  rw [hspan, finrank_span_eq_card hl, Fintype.card_fin, TauCeti.finrank_thetaSections hd d.hτ, hN] at hq
  unfold PoissonQuotient
  rw [hspan]
  omega

end ExceptionalBracket

end FormalNeighborhoods
