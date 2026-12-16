module

public import FormalNeighborhoods.Theta.Bracket.LowOrders
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Transfer of brackets between different base degrees
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods

open EllipticPoleBasis

private abbrev rescaleDegree (d : Data) (a : ℕ) (ha : 0 < a) : Data :=
  ⟨d.n * a, Nat.mul_pos d.hn ha, d.τ, d.hτ⟩

private def rescaleTheta (d : Data) (a : ℕ) (ha : 0 < a) (m : ℕ) :
    ThetaPiece (rescaleDegree d a ha) m →ₗ[ℂ] ThetaPiece d (a*m) where
  toFun f := ⟨f.val, by
    change f.val ∈ TauCeti.thetaSections (d.n*(a*m)) d.τ 0 0
    rw [← Nat.mul_assoc]
    exact f.property⟩
  map_add' f g := Subtype.ext rfl
  map_smul' c f := Subtype.ext rfl

/-- Multiply two theta sections into the piece of their total height. -/
def multiplyTheta {d : Data} {a b : ℕ} (u : ThetaPiece d b) :
    ThetaPiece d a →ₗ[ℂ] ThetaPiece d (a+b) where
  toFun f := ⟨(f.val * u.val), by
    simpa [ThetaPiece, Nat.mul_add, Pi.mul_def] using TauCeti.mul_mem_thetaSections f.property u.property⟩
  map_add' f g := Subtype.ext (by funext z; simp [add_mul])
  map_smul' c f := Subtype.ext (by funext z; simp [mul_assoc, smul_eq_mul])

private theorem multiply_rescaled_span (d : Data) (a c : ℕ) (ha : 0 < a) (u : ThetaPiece d c) :
    ∀ F ∈ thetaBracketSpan (rescaleDegree d a ha) 2,
      multiplyTheta u (rescaleTheta d a ha 2 F) ∈ thetaBracketSpan d (a*2+c) := by
  let L := (multiplyTheta u).comp (rescaleTheta d a ha 2)
  have hL : thetaBracketSpan (rescaleDegree d a ha) 2 ≤ (thetaBracketSpan d (a*2+c)).comap L := by
    refine Submodule.span_le.mpr ?_
    intro V hV
    obtain ⟨i, j, f, g, hi, hj, hij, he⟩ := hV
    have ei : i = 1 := by omega
    have ej : j = 1 := by omega
    subst i
    subst j
    let f₁ : ThetaPiece d a := ⟨f.val, by
      change f.val ∈ TauCeti.thetaSections (d.n*a) d.τ 0 0
      simpa only [rescaleDegree, ThetaPiece, Nat.mul_one] using f.property⟩
    let g₁ : ThetaPiece d a := ⟨g.val, by
      change g.val ∈ TauCeti.thetaSections (d.n*a) d.τ 0 0
      simpa only [rescaleDegree, ThetaPiece, Nat.mul_one] using g.property⟩
    let U₁ : ThetaPiece d (a*2+c) := ⟨thetaBracket a (a+c) f₁.val (multiplyTheta u g₁).val,
      by simpa only [Nat.mul_two, add_assoc] using thetaBracket_mem f₁ (multiplyTheta u g₁)⟩
    let U₂ : ThetaPiece d (a*2+c) := ⟨thetaBracket a (a+c) g₁.val (multiplyTheta u f₁).val,
      by simpa only [Nat.mul_two, add_assoc] using thetaBracket_mem g₁ (multiplyTheta u f₁)⟩
    have hm : a+(a+c) = a*2+c := by omega
    have hU₁ : U₁ ∈ thetaBracketSpan d (a*2+c) :=
      Submodule.subset_span ⟨a, a+c, f₁, multiplyTheta u g₁, ha, by omega, hm, rfl⟩
    have hU₂ : U₂ ∈ thetaBracketSpan d (a*2+c) :=
      Submodule.subset_span ⟨a, a+c, g₁, multiplyTheta u f₁, ha, by omega, hm, rfl⟩
    change L V ∈ thetaBracketSpan d (a*2+c)
    have heq : L V = ((a*2+c : ℕ) : ℂ)⁻¹ • (U₁-U₂) := by
      apply Subtype.ext
      funext z
      have hF := (TauCeti.mem_thetaSections_iff.mp f₁.property).1 z
      have hG := (TauCeti.mem_thetaSections_iff.mp g₁.property).1 z
      have hU := (TauCeti.mem_thetaSections_iff.mp u.property).1 z
      have h₀ : ((a*2+c : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [L, multiplyTheta, rescaleTheta, LinearMap.comp_apply, LinearMap.coe_mk,
        AddHom.coe_mk, U₁, U₂, f₁, g₁, he,
        Submodule.coe_sub, SetLike.val_smul, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
      change thetaBracket 1 1 f.val g.val z * u.val z =
        ((a*2+c : ℕ) : ℂ)⁻¹ * (thetaBracket a (a+c) f.val (g.val*u.val) z -
          thetaBracket a (a+c) g.val (f.val*u.val) z)
      have hdf : deriv (f.val*u.val) z = deriv f.val z * u.val z + f.val z * deriv u.val z :=
        (hF.hasDerivAt.mul hU.hasDerivAt).deriv
      have hdg : deriv (g.val*u.val) z = deriv g.val z * u.val z + g.val z * deriv u.val z :=
        (hG.hasDerivAt.mul hU.hasDerivAt).deriv
      simp only [thetaBracket, hdf, hdg, Nat.cast_one, one_mul, Pi.mul_apply]
      field_simp
      push_cast
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hU₁ hU₂)
  exact fun F hF ↦ hL hF

/-- High-degree vanishing after grouping sufficiently many heights into one. -/
theorem thetaBracketSpan_eq_top_of_exists_split (d : Data) {m : ℕ} (hm : 3 ≤ m)
    {a : ℕ} (hdegree : 5 ≤ d.n*a) (hsplit : a*2 ≤ m) : thetaBracketSpan d m = ⊤ := by
  have ha : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    simp [h0] at hdegree
  let c := m-a*2
  have heq : a*2+c = m := Nat.add_sub_of_le hsplit
  let τ : UpperHalfPlane := ⟨d.τ,d.hτ⟩
  let u : ThetaPiece d c := monomialSection τ (d.n*c) 0 0 (by omega)
  have hu : meromorphicOrderAt u.val (pole τ) = ((d.n*c : ℕ) : WithTop ℤ) := by
    simpa only [Nat.cast_zero, mul_zero, add_zero, sub_zero, WithTop.coe_natCast] using
      (monomialSection_order τ (d.n*c) 0 0 (by omega) (pole_is_zero τ))
  have hCast : (d.n*a : ℕ)*2 + d.n*c = d.n*m := by
    rw [Nat.mul_assoc, ← Nat.mul_add, heq]
  have low (r : ℕ) (hr : r = 0 ∨ r = 2) :
      ∃ V ∈ thetaBracketSpan d m, meromorphicOrderAt V.val (pole τ) = ↑(((d.n*m : ℕ) : ℤ) - r) := by
    have hle : r ≤ d.n*a*2 := by omega
    have hne : r ≠ 1 := by omega
    obtain ⟨F, hF⟩ := exists_monomialSection_of_pole_order τ (d.n*a*2) r hle hne
    let F₁ : ThetaPiece (rescaleDegree d a ha) 2 := F
    have hmF : F₁ ∈ thetaBracketSpan (rescaleDegree d a ha) 2 := by
      rw [thetaBracketSpan_eq_top_of_five_le (rescaleDegree d a ha) hdegree le_rfl]
      exact Submodule.mem_top
    have hW := multiply_rescaled_span d a c ha u F₁ hmF
    let W := multiplyTheta u (rescaleTheta d a ha 2 F₁)
    have hO : meromorphicOrderAt W.val (pole τ) = ↑(((d.n*m : ℕ) : ℤ) - r) := by
      change meromorphicOrderAt (F.val * u.val) (pole τ) = _
      rw [meromorphicOrderAt_mul ((TauCeti.mem_thetaSections_iff.mp F.property).1.analyticAt _).meromorphicAt
        ((TauCeti.mem_thetaSections_iff.mp u.property).1.analyticAt _).meromorphicAt, hF, hu]
      rw [← hCast, ← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_inj]
      push_cast
      ring
    rw [← heq]
    exact ⟨W, hW, hO.trans (by rw [heq])⟩
  apply thetaBracketSpan_eq_top_of_low_orders d (by omega) (Or.inl hm)
  · simpa only [Nat.cast_zero, sub_zero, WithTop.coe_natCast] using low 0 (Or.inl rfl)
  · exact low 2 (Or.inr rfl)

theorem finrank_poissonQuotient_eq_zero_of_exists_split (d : Data) {m : ℕ} (hm : 3 ≤ m)
    {a : ℕ} (hdegree : 5 ≤ d.n*a) (hsplit : a*2 ≤ m) :
    Module.finrank ℂ (PoissonQuotient d m) = 0 := by
  have : Subsingleton (PoissonQuotient d m) :=
    Submodule.Quotient.subsingleton_iff.mpr (thetaBracketSpan_eq_top_of_exists_split d hm hdegree hsplit)
  exact Module.finrank_zero_of_subsingleton

theorem finrank_poissonQuotient_eq_zero_in_stable_range (d : Data) {m : ℕ}
    (h : (d.n = 1 ∧ 10 ≤ m) ∨ (d.n = 2 ∧ 6 ≤ m) ∨ (3 ≤ d.n ∧ 4 ≤ m)) :
    Module.finrank ℂ (PoissonQuotient d m) = 0 := by
  rcases h with ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩
  · exact finrank_poissonQuotient_eq_zero_of_exists_split d (by omega) (a := 5) (by omega) (by omega)
  · exact finrank_poissonQuotient_eq_zero_of_exists_split d (by omega) (a := 3) (by omega) (by omega)
  · exact finrank_poissonQuotient_eq_zero_of_exists_split d (by omega) (a := 2) (by omega) (by omega)

end FormalNeighborhoods
