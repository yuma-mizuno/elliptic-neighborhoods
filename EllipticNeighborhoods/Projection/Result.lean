module

public import EllipticNeighborhoods.Projection.Leading

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Set
open scoped Topology Manifold

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {p : Candidate g}
  {h : Walls d} (hp : IsHarmonic g Ω p) (ha : HasFormula (readGlobal p.A) h)

def regularConstant (g : BoundaryGerm d) (c : ℂ) : Am g.S 0 :=
  ⟨((fun _ : g.S.M ↦ c) : Off g.S),
    ⟨fun _ ↦ c, rfl, fun _ ↦ ⟨fun _ ↦ c, analyticOnNhd_const,
      fun _ _ ↦ Eventually.of_forall fun _ _ ↦ by simp⟩⟩⟩

theorem regularConstant_numerator (i : g.Chart) (c : ℂ) :
    Numerator i (regularConstant g c) (fun _ ↦ c) :=
  ⟨fun _ ↦ c, rfl, analyticOnNhd_const, fun _ _ ↦ Eventually.of_forall fun _ _ ↦ by simp⟩

private theorem HarmonicExpansion.regular_boundary_const {a : Am g.S 0} {F : Series}
    (hF : HarmonicExpansion g p a F) (hp : IsHarmonic g Ω p) : coeff 0 F = fun _ ↦ coeff 0 F 0 := by
  have ht := hF.leading_mem_thetaSections hp
  have hd := (TauCeti.mem_thetaSections_iff.mp ht).1
  have hD : normalD d.τ (coeff 0 F) = 0 := funext fun z ↦
    (normalD_eq_zero_iff d.hτ ((hd z).restrictScalars ℝ)).mpr (hd z)
  have he : CoefficientLaw d 0 (coeff 0 F) := by
    intro l z
    have hh := TauCeti.add_eq_thetaFactor_mul_of_mem_thetaSections ht l.1 l.2 z
    simpa [Data.shift, TauCeti.thetaFactor_def] using hh
  exact funext (normalD_global_const (hd.restrictScalars ℝ) he hD)

include hp ha in
theorem regularPole_eq_constant (a : Am g.S 0) : ∃ c : ℂ, a = regularConstant g c := by
  let F := harmonicSeries hp ha 0 a
  have hF : HarmonicExpansion g p a F := harmonicSeries_spec hp ha a
  let c := coeff 0 F 0
  have hc : coeff 0 F = fun _ ↦ c := hF.regular_boundary_const hp
  refine ⟨c, sub_eq_zero.mp (regularPole_eq_zero_of_boundary (a - regularConstant g c) ?_)⟩
  intro i v hv z hz
  obtain ⟨f, hf, he⟩ := a.property
  obtain ⟨u, hu⟩ := he i
  have hnu : Numerator i a u := ⟨f, hf, hu⟩
  have hm := hF.leading_coeff hp i hnu hz
  have huc : u (z, 0) = c := by
    simpa only [hc, pow_zero, div_one] using hm.symm
  have hv' : Numerator i (a - regularConstant g c) (u - fun _ ↦ c) := by
    have hv' := hnu.add ((regularConstant_numerator i c).smul (-1))
    rw [neg_one_smul ℂ (regularConstant g c), neg_one_smul ℂ (fun _ : Plane ↦ c)] at hv'
    simpa only [sub_eq_add_neg] using hv'
  have heq := (numerator_unique hv hv' hz).eq_of_nhds
  simpa only [Pi.sub_apply, huc, sub_self] using heq

theorem harmonicProjection_regularConstant (c : ℂ) :
    harmonicProjection hp ha 0 (regularConstant g c) = (c, 0) := by
  have hF := harmonicSeries_spec hp ha (regularConstant g c)
  have h0 : coeff 0 (harmonicSeries hp ha 0 (regularConstant g c)) = fun _ ↦ c := by
    funext z
    obtain ⟨i, hz⟩ := patch_cover g.S z
    simpa using hF.leading_coeff hp i (regularConstant_numerator i c) hz
  apply Prod.ext
  · change (harmonicValue hp ha (regularConstant g c)).1 = c
    rw [harmonicValue_fst, h0]
    simp [torusMean]
  · ext k j
    have hk : 0 < k := by
      by_contra! h
      have hj := j.isLt
      have he : k = 0 := by omega
      simp [he] at hj
    exact congrFun ((harmonicProjection_spec hp ha (regularConstant g c)).1 k hk) j

theorem harmonicProjection_top (m : ℕ) (a : Am g.S m) (j : Fin (d.n * m)) :
    (harmonicProjection hp ha m a).2 m j =
      thetaPairing d m (coeff 0 (harmonicSeries hp ha m a)) j := by
  change (harmonicValue hp ha a).2 m j = _
  simpa only [Nat.sub_self] using harmonicValue_snd hp ha a le_rfl j

theorem harmonicProjection_top_zero_lower {m : ℕ} (a : Am g.S (m + 1))
    (hzero : (harmonicProjection hp ha (m + 1) a).2 (m + 1) = 0) :
    a.val ∈ poles g.S m := by
  let F := harmonicSeries hp ha (m + 1) a
  have hF := harmonicSeries_spec hp ha a
  let σ : TauCeti.thetaSections (d.n * (m + 1)) d.τ 0 0 :=
    ⟨coeff 0 F, hF.leading_mem_thetaSections hp⟩
  obtain ⟨b, hb⟩ := exists_sigma_expansion d (Nat.succ_pos m) σ
  have hcoef (j : Fin (d.n * (m + 1))) : b j = 0 := by
    have ht := harmonicProjection_top hp ha (m + 1) a j
    have hh : thetaPairing d (m + 1) σ.val j = b j := by
      rw [hb, thetaPairing_apply_expansion]
    rw [hzero, Pi.zero_apply] at ht
    exact hh.symm.trans ht.symm
  have hz (z : ℂ) : coeff 0 F z = 0 := by
    change σ.val z = 0
    simp [hb, hcoef]
  refine (leading_kernel a).2 fun i u hu z hzi ↦ ?_
  have he := hF.leading_coeff hp i hu hzi
  rw [hz z, eq_comm, div_eq_zero_iff] at he
  exact he.resolve_right (pow_ne_zero _ (conormal_ne_zero g i hzi))

theorem harmonicProjection_injective (m : ℕ) : Function.Injective (harmonicProjection hp ha m) := by
  induction m with
  | zero =>
      apply (injective_iff_map_eq_zero _).2
      intro a hz
      obtain ⟨c, rfl⟩ := regularPole_eq_constant hp ha a
      rw [harmonicProjection_regularConstant hp ha] at hz
      have hc : c = 0 := congrArg Prod.fst hz
      subst c
      exact Subtype.ext rfl
  | succ m ih =>
      apply (injective_iff_map_eq_zero _).2
      intro a hz
      have hzero : (harmonicProjection hp ha (m + 1) a).2 (m + 1) = 0 := by rw [hz]; rfl
      let b : Am g.S m := ⟨a.val, harmonicProjection_top_zero_lower hp ha a hzero⟩
      have he := harmonicProjection_coherent hp ha m (m + 1) b a rfl
      have hz' : harmonicProjection hp ha m b = 0 := he.trans hz
      have hb : b = 0 := ih (hz'.trans (map_zero _).symm)
      exact Subtype.ext (congrArg (fun x : Am g.S m ↦ x.val) hb)

theorem harmonicProjection_injective_across {m n : ℕ} (a : Am g.S m) (b : Am g.S n)
    (e : harmonicProjection hp ha m a = harmonicProjection hp ha n b) : a.val = b.val := by
  have e₁ := harmonicProjection_raise hp ha (le_max_left m n) a
  have e₂ := harmonicProjection_raise hp ha (le_max_right m n) b
  exact congrArg Subtype.val (harmonicProjection_injective hp ha (max m n)
    (e₁.trans (e.trans e₂.symm)))

private theorem harmonicProjection_lift_top {m : ℕ} (_hm : 0 < m)
    (hOnto : LeadingOnto g m) (v : Fin (d.n * m) → ℂ) :
    ∃ a : Am g.S m, (harmonicProjection hp ha m a).2 m = v := by
  let σ : TauCeti.thetaSections (d.n * m) d.τ 0 0 := ∑ j, v j • sigma d m j
  obtain ⟨a, hσ⟩ := hOnto σ
  refine ⟨a, funext fun j ↦ ?_⟩
  have hF := harmonicSeries_spec hp ha a
  have hh : coeff 0 (harmonicSeries hp ha m a) = σ.val := by
    funext z
    obtain ⟨i, hz⟩ := patch_cover g.S z
    obtain ⟨u, hu, he⟩ := hσ i
    rw [hF.leading_coeff hp i hu hz, he z hz, mul_div_cancel_left₀ _
      (pow_ne_zero _ (conormal_ne_zero g i hz))]
  rw [harmonicProjection_top hp ha _ _ j, hh]
  have hσval : σ.val = fun z ↦ ∑ i, v i * (sigma d m i).val z := by
    funext z
    simp [σ, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [hσval, thetaPairing_apply_expansion]

/-- Every height-bounded vector is obtained once the positive leading coefficients lift. -/
theorem harmonicProjection_range (m : ℕ)
    (hOnto : ∀ k, 1 ≤ k → k ≤ m → LeadingOnto g k) :
    range (harmonicProjection hp ha m) = Height d m := by
  refine subset_antisymm (fun _ ⟨a, he⟩ ↦ he ▸ (harmonicProjection_spec hp ha a).1) ?_
  induction m with
  | zero =>
      intro s hs
      refine ⟨regularConstant g s.1, ?_⟩
      rw [harmonicProjection_regularConstant hp ha]
      apply Prod.ext (x := (s.1, 0)) (y := s) rfl
      ext k j
      have hk : 0 < k := by
        by_contra! h
        have hj := j.isLt
        have he : k = 0 := by omega
        simp [he] at hj
      exact (congrFun (hs k hk) j).symm
  | succ m ih =>
      intro s hs
      obtain ⟨a, ha₀⟩ := harmonicProjection_lift_top hp ha (Nat.succ_pos m)
        (hOnto (m + 1) (by omega) le_rfl) (s.2 (m + 1))
      let t := s - harmonicProjection hp ha (m + 1) a
      have ht : t ∈ Height d m := by
        intro k hk
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hk' | rfl
        · have hz := (harmonicProjection_spec hp ha a).1 k hk'
          change s.2 k - (harmonicProjection hp ha (m + 1) a).2 k = _
          rw [hz, hs k hk', sub_zero]
        · change s.2 (m + 1) - (harmonicProjection hp ha (m + 1) a).2 (m + 1) = _
          rw [ha₀, sub_self]
      obtain ⟨b, hb⟩ := ih (fun k h1 h2 ↦ hOnto k h1 (by omega)) ht
      refine ⟨raisePole (Nat.le_succ m) b + a, ?_⟩
      rw [map_add, harmonicProjection_raise hp ha, hb]
      exact sub_add_cancel _ _

/-- The comparison of the two independently constructed projections is the remaining hypothesis
in the assembly of the projection result. -/
theorem projectionResult_of_comparison (hΩ : Normalized g Ω) (hh : NormalWalls g Ω h)
    (B : Sections d ≃ₗ[ℂ] Sections d)
    (hcompare : ∀ m a, harmonicProjection hp ha m a = B (standardProjection hΩ hh m a)) :
    ProjectionResult g Ω p h B := by
  refine ⟨standardProjection hΩ hh, harmonicProjection hp ha,
    standardProjection_coherent hΩ hh, harmonicProjection_coherent hp ha,
    fun _ a ↦ ⟨standardProjection_spec hΩ hh a, harmonicProjection_spec hp ha a⟩,
    hcompare, fun _ _ a b e ↦ harmonicProjection_injective_across hp ha a b e,
    fun m hOnto ↦ ⟨harmonicProjection_injective hp ha m, harmonicProjection_range hp ha m hOnto⟩⟩

end EllipticNeighborhoods
