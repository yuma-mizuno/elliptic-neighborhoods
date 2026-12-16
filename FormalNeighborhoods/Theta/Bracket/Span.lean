module

public import FormalNeighborhoods.Theta.EllipticPoleBasis
public import FormalNeighborhoods.Theta.Bracket.Order

/-!
# Spanning the high-degree pieces by theta brackets
-/

public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis

private theorem order_sum_gt {ι : Type} {z : ℂ} {f : ι → ℂ → ℂ}
    (hf : ∀ i, MeromorphicAt (f i) z) {w : WithTop ℤ} (hw : w ≠ ⊤)
    (s : Finset ι) (h : ∀ i ∈ s, w < meromorphicOrderAt (f i) z) :
    w < meromorphicOrderAt (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [meromorphicOrderAt_const] using lt_top_iff_ne_top.mpr hw
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (lt_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))).trans_le
        (meromorphicOrderAt_add (hf i) (MeromorphicAt.sum fun j _ ↦ hf j))

theorem theta_linearIndependent_of_order {d : Data} {m : ℕ} {ι : Type} [Fintype ι]
    (v : ι → ThetaPiece d m) (z : ℂ)
    (hn : ∀ i, meromorphicOrderAt (v i).val z ≠ ⊤)
    (hinj : Function.Injective (fun i ↦ meromorphicOrderAt (v i).val z)) :
    LinearIndependent ℂ v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter fun j ↦ c j ≠ 0
  let f (j : ι) : ℂ → ℂ := c j • (v j).val
  have hs : ∑ j ∈ s, c j • v j = 0 := by
    rw [← hc]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      have he : c j = 0 := by simpa [s] using hj
      simp [he]
  have hsf : ∑ j ∈ s, f j = 0 := by
    simpa [f, Submodule.coe_sum] using congrArg Subtype.val hs
  have hM (j) : MeromorphicAt (f j) z :=
    ((TauCeti.mem_thetaSections_iff.mp (v j).property).1.analyticAt z).meromorphicAt.const_smul _
  have hO (j) (hj : j ∈ s) : meromorphicOrderAt (f j) z = meromorphicOrderAt (v j).val z :=
    meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (by simpa [s] using hj)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image s (fun j ↦ meromorphicOrderAt (v j).val z)
    ⟨i, by simp [s, hi]⟩
  have hRest : meromorphicOrderAt (f j) z < meromorphicOrderAt (∑ k ∈ s.erase j, f k) z := by
    apply order_sum_gt hM (by simpa only [hO j hj] using hn j)
    intro k hk
    obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
    rw [hO j hj, hO k hks]
    exact (hjmin k hks).lt_of_ne (fun he ↦ hkj (hinj he).symm)
  have he := meromorphicOrderAt_add_eq_right_of_lt (MeromorphicAt.sum fun k _ ↦ hM k) hRest
  rw [Finset.sum_erase_add _ _ hj, hsf, hO j hj] at he
  exact hn j (by simpa [meromorphicOrderAt_const] using he.symm)

private theorem exists_bracket_split {n m r : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hgeneral : 3 ≤ m ∨ 5 ≤ n)
    (hlo : 3 ≤ r) (hhi : r ≤ n*m) :
    ∃ i j : ℕ, i ≤ n ∧ i ≠ 1 ∧ j ≤ n*(m-1) ∧ j ≠ 1 ∧ i+j+1 = r ∧ (m-1)*i ≠ j := by
  set b := m-1
  have hb : 0 < b := by omega
  have hmax : n*m = n + n*b := by
    rw [add_comm n, ← Nat.mul_succ]
    congr 1
    omega
  rw [hmax] at hhi
  by_cases hr : r-1 ≤ n*b
  · exact ⟨0, r-1, by omega, by omega, hr, by omega, by omega, by simp; omega⟩
  by_cases hnear : r-1 = n*b + 1
  · have hx : 2 ≤ n := by omega
    have hprod : 3 ≤ n*b := by
      rcases hgeneral with hm' | hn'
      · have hb' : 2 ≤ b := by omega
        exact (show 3 ≤ 2*2 by decide).trans (Nat.mul_le_mul hx hb')
      · exact (show 3 ≤ 5*1 by decide).trans (Nat.mul_le_mul hn' hb)
    refine ⟨2, n*b-1, hx, by omega, by omega, by omega, by omega, ?_⟩
    rw [mul_comm b 2]
    by_cases hn' : n = 2
    · subst n
      omega
    · have hge : 2*b + 2 ≤ n*b := by
        rcases hgeneral with hm' | hn'
        · have hb' : 2 ≤ b := by omega
          have h₁ := Nat.mul_le_mul_right b (show 3 ≤ n by omega)
          omega
        · have h₁ := Nat.mul_le_mul_right b hn'
          omega
      omega
  · let i := r-1 - n*b
    have hi : i < n := by omega
    have hlt : b*i < n*b := by rw [mul_comm b i]; exact Nat.mul_lt_mul_of_pos_right hi hb
    exact ⟨i, n*b, hi.le, by omega, le_rfl, by nlinarith, by omega, hlt.ne⟩

theorem exists_bracket_order_high (d : Data) {m r : ℕ} (hm : 2 ≤ m)
    (hgeneral : 3 ≤ m ∨ 5 ≤ d.n)
    (hlo : 3 ≤ r) (hhi : r ≤ d.n*m) :
    ∃ B ∈ thetaBracketSpan d m,
      meromorphicOrderAt B.val (pole ⟨d.τ, d.hτ⟩) = ↑((d.n*m : ℕ) - (r : ℤ)) := by
  let τ : UpperHalfPlane := ⟨d.τ, d.hτ⟩
  obtain ⟨i, j, hi, hi₁, hj, hj₁, hr, hne⟩ := exists_bracket_split d.hn hm hgeneral hlo hhi
  obtain ⟨f, hf⟩ := exists_monomialSection_of_pole_order τ d.n i hi hi₁
  obtain ⟨g, hg⟩ := exists_monomialSection_of_pole_order τ (d.n*(m-1)) j hj hj₁
  have ha : 1 + (m-1) = m := by omega
  let f₁ : ThetaPiece d 1 := ⟨f.val, by
    change f.val ∈ TauCeti.thetaSections (d.n*1) d.τ 0 0
    rw [Nat.mul_one]
    exact f.property⟩
  let g₁ : ThetaPiece d (m-1) := ⟨g.val, g.property⟩
  let B : ThetaPiece d m := ⟨thetaBracket 1 (m-1) f.val g.val, by
    simpa only [ha] using thetaBracket_mem f₁ g₁⟩
  refine ⟨B, Submodule.subset_span ⟨1, m-1, f₁, g₁, by omega, by omega, ha, rfl⟩, ?_⟩
  have hF := ((TauCeti.mem_thetaSections_iff.mp f.property).1.analyticAt (pole τ)).meromorphicAt
  have hG := ((TauCeti.mem_thetaSections_iff.mp g.property).1.analyticAt (pole τ)).meromorphicAt
  have hb : ((m-1 : ℕ) : ℤ) * ((d.n : ℤ) - i) ≠ (1 : ℕ) *
      (((d.n*(m-1) : ℕ) : ℤ) - j) := by
    intro he
    apply hne
    have hbal : (((m-1 : ℕ) : ℤ) * i) = j := by
      push_cast at he
      linear_combination -he
    exact_mod_cast hbal
  change meromorphicOrderAt (thetaBracket 1 (m-1) f.val g.val) (pole τ) = _
  rw [thetaBracket_order 1 (m-1) hF hG hf hg hb]
  congr 1
  have hsum : d.n*m = d.n + d.n*(m-1) := by
    rw [add_comm d.n, ← Nat.mul_succ]
    congr 1
    omega
  rw [hsum]
  push_cast
  omega

theorem thetaBracketSpan_eq_top_of_low_orders (d : Data) {m : ℕ} (hm : 2 ≤ m)
    (hgeneral : 3 ≤ m ∨ 5 ≤ d.n)
    (h0 : ∃ B ∈ thetaBracketSpan d m, meromorphicOrderAt B.val (pole ⟨d.τ, d.hτ⟩) =
      ((d.n*m : ℕ) : WithTop ℤ))
    (h2 : ∃ B ∈ thetaBracketSpan d m, meromorphicOrderAt B.val (pole ⟨d.τ, d.hτ⟩) =
      ↑(((d.n*m : ℕ) : ℤ)-2)) : thetaBracketSpan d m = ⊤ := by
  let p := pole ⟨d.τ, d.hτ⟩
  let r (k : Fin (d.n*m)) := if k.val = 0 then 0 else k.val + 1
  have hr (k : Fin (d.n*m)) : ∃ B ∈ thetaBracketSpan d m,
      meromorphicOrderAt B.val p = ↑(((d.n*m : ℕ) : ℤ) - (r k : ℤ)) := by
    by_cases h₀ : k.val = 0
    · simpa only [p, r, ite_eq_left h₀, Nat.cast_zero, sub_zero, WithTop.coe_natCast] using h0
    by_cases h₁ : k.val = 1
    · simpa [p, r, h₁] using h2
    rw [show r k = k.val + 1 by simp [r, h₀]]
    exact exists_bracket_order_high d hm hgeneral (by omega) k.isLt
  choose v hv ho using hr
  have hl := theta_linearIndependent_of_order v p (fun k ↦ by rw [ho]; exact WithTop.coe_ne_top) (fun i j he ↦ by
    change meromorphicOrderAt (v i).val p = meromorphicOrderAt (v j).val p at he
    rw [ho, ho, WithTop.coe_inj] at he
    apply Fin.ext
    dsimp [r] at he
    split_ifs at he <;> omega)
  have hd : 0 < d.n*m := Nat.mul_pos d.hn (by omega)
  have : FiniteDimensional ℂ (ThetaPiece d m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis hd d.hτ 0 0)
  have ht := hl.span_eq_top_of_card_eq_finrank' (by simp [ThetaPiece, TauCeti.finrank_thetaSections hd d.hτ])
  exact le_antisymm le_top (ht ▸ Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hv k))

end FormalNeighborhoods
