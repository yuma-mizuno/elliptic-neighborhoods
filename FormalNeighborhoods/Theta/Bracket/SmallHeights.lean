module

public import FormalNeighborhoods.Theta.Bracket.Products
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Dimensions of the bracket quotient at heights zero, one and two
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis

theorem thetaBracketSpan_eq_bot_of_height_lt_two (d : Data) {m : ℕ} (hm : m < 2) :
    thetaBracketSpan d m = ⊥ := by
  unfold thetaBracketSpan
  have he : {u : ThetaPiece d m |
      ∃ (a b : ℕ) (f : ThetaPiece d a) (g : ThetaPiece d b),
      0 < a ∧ 0 < b ∧ a+b = m ∧ u.val = thetaBracket a b f.val g.val} = ∅ := by
    ext u
    refine ⟨?_, fun h ↦ False.elim h⟩
    rintro ⟨a, b, _, _, ha, hb, hab, _⟩
    exact False.elim (by omega)
  rw [he, Submodule.span_empty]

theorem finrank_poissonQuotient_zero (d : Data) :
    Module.finrank ℂ (PoissonQuotient d 0) = 1 := by
  rw [LinearEquiv.finrank_eq ((thetaBracketSpan d 0).quotEquivOfEqBot
    (thetaBracketSpan_eq_bot_of_height_lt_two d (by decide)))]
  classical
  simpa [ThetaPiece, Nat.mul_zero] using (TauCeti.finrank_thetaSections_zero d.τ d.hτ.ne' 0 0)

theorem finrank_poissonQuotient_one (d : Data) :
    Module.finrank ℂ (PoissonQuotient d 1) = d.n := by
  rw [LinearEquiv.finrank_eq ((thetaBracketSpan d 1).quotEquivOfEqBot
    (thetaBracketSpan_eq_bot_of_height_lt_two d (by decide)))]
  change Module.finrank ℂ (TauCeti.thetaSections (d.n*1) d.τ 0 0) = d.n
  rw [Nat.mul_one, TauCeti.finrank_thetaSections d.hn d.hτ]

/-- The Poisson bracket as a complex bilinear map on two height pieces. -/
def thetaBracketLinear {d : Data} (a b : ℕ) :
    ThetaPiece d a →ₗ[ℂ] ThetaPiece d b →ₗ[ℂ] ThetaPiece d (a+b) := by
  refine LinearMap.mk₂ ℂ (fun f g ↦ ⟨thetaBracket a b f.val g.val, thetaBracket_mem f g⟩)
    ?_ ?_ ?_ ?_
  · intro f g v
    apply Subtype.ext
    funext z
    have hf := (TauCeti.mem_thetaSections_iff.mp f.property).1 z
    have hg := (TauCeti.mem_thetaSections_iff.mp g.property).1 z
    simp only [Submodule.coe_add, Pi.add_apply, thetaBracket]
    rw [deriv_add hf hg]
    ring
  · intro c f v
    apply Subtype.ext
    funext z
    simp only [SetLike.val_smul, Pi.smul_apply, thetaBracket, smul_eq_mul]
    rw [deriv_const_smul_field c f.val]
    simp only [smul_eq_mul]
    ring
  · intro f v w
    apply Subtype.ext
    funext z
    have hv := (TauCeti.mem_thetaSections_iff.mp v.property).1 z
    have hw := (TauCeti.mem_thetaSections_iff.mp w.property).1 z
    simp only [Submodule.coe_add, Pi.add_apply, thetaBracket]
    rw [deriv_add hv hw]
    ring
  · intro c f v
    apply Subtype.ext
    funext z
    simp only [SetLike.val_smul, Pi.smul_apply, thetaBracket, smul_eq_mul]
    rw [deriv_const_smul_field c v.val]
    simp only [smul_eq_mul]
    ring

@[simp] theorem thetaBracketLinear_apply_val {d : Data} (a b : ℕ)
    (f : ThetaPiece d a) (g : ThetaPiece d b) :
    (thetaBracketLinear a b f g).val = thetaBracket a b f.val g.val := rfl

/-- Index the poles by `0,2,3,…,N`. -/
def poleIndex {N : ℕ} (i : Fin N) : ℕ := if i.val = 0 then 0 else i.val+1

theorem poleIndex_le {N : ℕ} (i : Fin N) : poleIndex i ≤ N := by
  unfold poleIndex
  split_ifs <;> omega

theorem poleIndex_ne_one {N : ℕ} (i : Fin N) : poleIndex i ≠ 1 := by
  unfold poleIndex
  split_ifs <;> omega

theorem poleIndex_injective {N : ℕ} : Function.Injective (poleIndex (N := N)) := by
  intro i j h
  apply Fin.ext
  unfold poleIndex at h
  split_ifs at h <;> omega

private abbrev upper (d : Data) : UpperHalfPlane := ⟨d.τ,d.hτ⟩

/-- The Weierstrass `X` exponent of the canonical monomial of pole order `r`. -/
def poleExponentX (r : ℕ) : ℕ := if r % 2 = 0 then r/2 else (r-3)/2

/-- The Weierstrass `Y` exponent of the canonical monomial of pole order `r`. -/
def poleExponentY (r : ℕ) : ℕ := r % 2

theorem poleExponents_weight (r : ℕ) (hr : r ≠ 1) :
    2*poleExponentX r + 3*poleExponentY r = r := by
  unfold poleExponentX poleExponentY
  split_ifs <;> omega

/-- The degree-`m` theta section represented by the Weierstrass monomial of the indexed pole
order. -/
def poleVector (d : Data) (m : ℕ) (i : Fin (d.n*m)) : ThetaPiece d m :=
  monomialSection ⟨d.τ,d.hτ⟩ (d.n*m) (poleExponentX (poleIndex i)) (poleExponentY (poleIndex i))
    ((poleExponents_weight _ (poleIndex_ne_one i)).le.trans (poleIndex_le i))

theorem poleVector_order (d : Data) (m : ℕ) (i : Fin (d.n*m)) :
    meromorphicOrderAt (poleVector d m i).val (pole ⟨d.τ,d.hτ⟩) =
      ↑(((d.n*m : ℕ) : ℤ) - (poleIndex i : ℤ)) :=
  by
    rw [poleVector, monomialSection_order _ _ _ _ _ (pole_is_zero _)]
    congr 1
    have h := congrArg (fun n : ℕ ↦ (n : ℤ)) (poleExponents_weight (poleIndex i) (poleIndex_ne_one i))
    push_cast at h
    omega

/-- A basis of each positive-height space indexed by its distinct pole orders. -/
def thetaBasisByOrder (d : Data) (m : ℕ) (hm : 0 < m) :
    Module.Basis (Fin (d.n*m)) ℂ (ThetaPiece d m) := by
  have hp := Nat.mul_pos d.hn hm
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis hp d.hτ 0 0)
  refine basisOfLinearIndependentOfCardEqFinrank' (poleVector d m) ?_ (by
    simp [ThetaPiece, TauCeti.finrank_thetaSections hp d.hτ])
  refine theta_linearIndependent_of_order (poleVector d m) (pole ⟨d.τ,d.hτ⟩)
    (fun i ↦ by rw [poleVector_order]; exact WithTop.coe_ne_top) ?_
  intro i j he
  change meromorphicOrderAt (poleVector d m i).val (pole ⟨d.τ,d.hτ⟩) =
    meromorphicOrderAt (poleVector d m j).val (pole ⟨d.τ,d.hτ⟩) at he
  rw [poleVector_order, poleVector_order, WithTop.coe_inj] at he
  apply poleIndex_injective
  omega

theorem thetaBasisByOrder_order (d : Data) (m : ℕ) (hm : 0 < m) (i : Fin (d.n*m)) :
    meromorphicOrderAt (thetaBasisByOrder d m hm i).val (pole ⟨d.τ,d.hτ⟩) =
      ↑(((d.n*m : ℕ) : ℤ) - (poleIndex i : ℤ)) := by
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
  unfold thetaBasisByOrder
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact poleVector_order d m i

theorem thetaBasisByOrder_apply (d : Data) (m : ℕ) (hm : 0 < m) (i : Fin (d.n*m)) :
    thetaBasisByOrder d m hm i = poleVector d m i := by
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis (Nat.mul_pos d.hn hm) d.hτ 0 0)
  unfold thetaBasisByOrder
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

private abbrev orderedPairs (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

private abbrev indexedBracket (d : Data) (p : Fin (d.n*1) × Fin (d.n*1)) : ThetaPiece d 2 :=
  thetaBracketLinear 1 1 (thetaBasisByOrder d 1 (by decide) p.1)
    (thetaBasisByOrder d 1 (by decide) p.2)

private theorem bracketLinear_swap (d : Data) (f g : ThetaPiece d 1) :
    thetaBracketLinear 1 1 f g = -thetaBracketLinear 1 1 g f := by
  apply Subtype.ext
  funext z
  simp only [thetaBracketLinear_apply_val, Submodule.coe_neg, Pi.neg_apply, thetaBracket]
  ring

private theorem bracketLinear_self (d : Data) (f : ThetaPiece d 1) :
    thetaBracketLinear 1 1 f f = 0 := by
  apply Subtype.ext
  funext z
  simp only [thetaBracketLinear_apply_val, Submodule.coe_zero, Pi.zero_apply, thetaBracket]
  ring

private theorem thetaBracketSpan_two_eq (d : Data) :
    thetaBracketSpan d 2 =
      Submodule.span ℂ (Set.range (fun p : orderedPairs (d.n*1) ↦ indexedBracket d p.val)) := by
  let S := Submodule.span ℂ (Set.range (fun p : orderedPairs (d.n*1) ↦ indexedBracket d p.val))
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro u hu
    obtain ⟨a, b, f, g, ha, hb, hab, he⟩ := hu
    have h₁ : a = 1 := by omega
    have h₂ : b = 1 := by omega
    subst a
    subst b
    let B := thetaBasisByOrder d 1 (by decide)
    have heq : u = thetaBracketLinear 1 1 f g := Subtype.ext he
    rw [heq, ← B.sum_repr f, ← B.sum_repr g]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    change indexedBracket d (j,i) ∈ S
    rcases lt_trichotomy j i with hij | hij | hij
    · exact Submodule.subset_span ⟨⟨(j,i), hij⟩, rfl⟩
    · subst j
      rw [indexedBracket, bracketLinear_self]
      exact S.zero_mem
    · rw [indexedBracket, bracketLinear_swap]
      exact S.neg_mem (Submodule.subset_span ⟨⟨(i,j), hij⟩, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨1, 1, _, _, by decide, by decide, rfl, rfl⟩

private theorem pair_index_injective {N : ℕ} (hN : N ≤ 4) :
    Function.Injective (fun p : orderedPairs N ↦ poleIndex p.val.1 + poleIndex p.val.2) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ he
  have hij' : i.val < j.val := hij
  have hkl' : k.val < l.val := hkl
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  change poleIndex i + poleIndex j = poleIndex k + poleIndex l at he
  have h : i.val = k.val ∧ j.val = l.val := by
    simp only [poleIndex] at he
    split_ifs at he <;> omega
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

theorem finrank_poissonQuotient_two_of_le_four (d : Data) (hn : d.n ≤ 4) :
    Module.finrank ℂ (PoissonQuotient d 2) =
      if d.n = 1 then 2 else if d.n ≤ 3 then 3 else 2 := by
  classical
  let v (p : orderedPairs (d.n*1)) := indexedBracket d p.val
  have hord (p : orderedPairs (d.n*1)) :
      meromorphicOrderAt (v p).val (pole (upper d)) =
        ↑(2*(d.n : ℤ) - (poleIndex p.val.1 : ℤ) - (poleIndex p.val.2 : ℤ) - 1) := by
    let f := thetaBasisByOrder d 1 (by decide) p.val.1
    let g := thetaBasisByOrder d 1 (by decide) p.val.2
    have hf := ((TauCeti.mem_thetaSections_iff.mp f.property).1.analyticAt (pole (upper d))).meromorphicAt
    have hg := ((TauCeti.mem_thetaSections_iff.mp g.property).1.analyticAt (pole (upper d))).meromorphicAt
    have hF := thetaBasisByOrder_order d 1 (by decide) p.val.1
    have hG := thetaBasisByOrder_order d 1 (by decide) p.val.2
    have hp : poleIndex p.val.1 ≠ poleIndex p.val.2 := fun h ↦ p.property.ne (poleIndex_injective h)
    change meromorphicOrderAt (thetaBracket 1 1 f.val g.val) (pole (upper d)) = _
    rw [thetaBracket_order 1 1 hf hg hF hG (by
      push_cast
      simp only [one_mul]
      intro he
      apply hp
      omega)]
    congr 1
    push_cast
    ring
  have hind := theta_linearIndependent_of_order v _ (fun p ↦ by rw [hord]; exact WithTop.coe_ne_top)
    (fun p q h ↦ by
      change meromorphicOrderAt (v p).val (pole (upper d)) = meromorphicOrderAt (v q).val (pole (upper d)) at h
      rw [hord, hord, WithTop.coe_inj] at h
      apply pair_index_injective (by simpa using hn)
      change poleIndex p.val.1 + poleIndex p.val.2 = poleIndex q.val.1 + poleIndex q.val.2
      omega)
  have hspan : Module.finrank ℂ (thetaBracketSpan d 2) = Fintype.card (orderedPairs (d.n*1)) := by
    rw [thetaBracketSpan_two_eq]
    exact finrank_span_eq_card hind
  have hd : 0 < d.n*2 := Nat.mul_pos d.hn (by decide)
  have : FiniteDimensional ℂ (ThetaPiece d 2) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd d.hτ 0 0)
  have hquot := (thetaBracketSpan d 2).finrank_quotient_add_finrank
  rw [hspan, show Module.finrank ℂ (ThetaPiece d 2) = d.n*2 from TauCeti.finrank_thetaSections hd d.hτ 0 0] at hquot
  have hn' := d.hn
  generalize he : d.n = n at hquot hn hn' ⊢
  have hcard : Fintype.card (orderedPairs (n * 1)) = n*(n-1)/2 := by
    interval_cases n <;> decide
  rw [hcard] at hquot
  change Module.finrank ℂ (PoissonQuotient d 2) + _ = _ at hquot
  interval_cases n <;> norm_num at hquot ⊢ <;> omega

end FormalNeighborhoods
