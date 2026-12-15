module

public import EllipticNeighborhoods.Geometry.Harmonic

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries TopologicalSpace
open scoped ContDiff Manifold Topology

variable {d : Data} {W : Opens d.E}

theorem shift_mem_lifts (l : ℤ × ℤ) (z : lifts d W) : d.shift l z ∈ lifts d W := by
  change d.proj (d.shift l z) ∈ W
  rw [d.proj_shift]
  exact z.property

theorem coeff_readSection (a : SmoothSeries d W) (m : ℕ) (z : lifts d W) :
    coeff m (readSection a) z = (a m).val ⟨d.proj z, z.property⟩ z rfl := by
  simp only [readSection, coeff_mk]

theorem coeff_readLocal_of_mem (F : Local d W) {z : ℂ} (hz : z ∈ lifts d W) (m : ℕ) :
    coeff m (readLocal F) z = coeff m F ⟨z, hz⟩ := by
  simp only [readLocal, coeff_mk, dite_eq_left hz]

/-- Evaluate the coefficients of a series on the inverse image of the given open. -/
def Series.onLifts (d : Data) (W : Opens d.E) (F : Series) : Local d W :=
  PowerSeries.mk fun m z ↦ coeff m F z

@[simp] theorem Series.coeff_onLifts (F : Series) (m : ℕ) (z : lifts d W) :
    coeff m (F.onLifts d W) z = coeff m F z :=
  congrFun (coeff_mk m _) z

theorem Series.readLocal_onLifts (F : Series) :
    Series.sameOn (lifts d W) (readLocal (F.onLifts d W)) F := by
  intro z hz m
  rw [coeff_readLocal_of_mem _ hz, Series.coeff_onLifts]

theorem Series.eventuallyEq_coeff {U : Opens ℂ} {F G : Series}
    (h : Series.sameOn U F G) {z : ℂ} (hz : z ∈ U) (m : ℕ) :
    coeff m F =ᶠ[𝓝 z] coeff m G := by
  filter_upwards [U.isOpen.mem_nhds hz] with w hw using h w hw m

theorem readSection_injective : Function.Injective (readSection (d := d) (W := W)) := by
  intro A B h
  funext m
  apply Subtype.ext
  funext x z hz
  obtain ⟨x, hx⟩ := x
  change d.proj z = x at hz
  subst x
  simpa only [coeff_readSection] using
    (congrFun (congrArg (coeff m) h) ⟨z, hx⟩)

/-- Smoothness on the entire inverse image and the coefficient transformation law
characterize local sections, including on disconnected opens. -/
theorem mem_range_readSection_iff (F : Local d W) :
    F ∈ Set.range (readSection (d := d) (W := W)) ↔
      (∀ m, ContDiffOn ℝ ∞ (coeff m (readLocal F)) (lifts d W)) ∧
        ∀ m (l : ℤ × ℤ) (z : lifts d W),
          d.factor l z ^ m * coeff m F ⟨d.shift l z, shift_mem_lifts l z⟩ = coeff m F z := by
  constructor
  · rintro ⟨A, rfl⟩
    constructor
    · intro m z hz
      obtain ⟨U, hU, i, hf⟩ := (A m).property ⟨d.proj z, hz⟩
      let V := lifts d U
      obtain ⟨b, hb⟩ := hf.2 V (fun _ hw ↦ hw)
      let f := TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V b
      have hs := TauCeti.mem_smoothSections_iff.mp f.property
      have he : f.val = fun w : V ↦ coeff m (readLocal (readSection A)) w := by
        funext w
        rw [coeff_readLocal_of_mem _ (i.le w.property), coeff_readSection]
        exact hb w
      rw [he] at hs
      exact (contMDiffAt_iff_contDiffAt.mp
        (contMDiffAt_subtype_iff.mp (hs ⟨z, hU⟩))).contDiffWithinAt
    · intro m l z
      obtain ⟨U, hU, i, hf⟩ := (A m).property ⟨d.proj z, z.property⟩
      have atLift (w : lifts d W) (x : W) (h : d.proj w = x) :
          coeff m (readSection A) w = (A m).val x w h := by
        rw [coeff_readSection]
        have he : (⟨d.proj w, w.property⟩ : W) = x := Subtype.ext h
        subst x
        rfl
      rw [atLift _ ⟨d.proj z, z.property⟩ (d.proj_shift l z), coeff_readSection]
      exact hf.1 ⟨d.proj z, hU⟩ z l rfl (d.proj_shift l z)
  · rintro ⟨hs, hd⟩
    have memLifts (x : W) (z : ℂ) (hz : d.proj z = x) : z ∈ lifts d W := by
      change d.proj z ∈ W
      rw [hz]
      exact x.property
    let a (m : ℕ) (x : W) (z : ℂ) (hz : d.proj z = x) : ℂ :=
      coeff m F ⟨z, memLifts x z hz⟩
    have ha (m : ℕ) : (smoothLaw d m).sheafify.pred (U := W) (a m) := by
      apply TopCat.PrelocalPredicate.sheafifyOf
      constructor
      · intro x z l hz hw
        exact hd m l ⟨z, memLifts x z hz⟩
      · intro V hV
        let e := TauCeti.smoothSheafModule.sectionsEquiv 𝓘(ℝ, ℂ) ℂ ℂ V
        let f := coeff m (readLocal F)
        have hV' : (V : Set ℂ) ⊆ lifts d W := hV
        have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : V ↦ f z) := by
          intro z
          have hz := (hs m).contDiffAt ((lifts d W).isOpen.mem_nhds (hV' z.property))
          exact (contMDiffAt_subtype_iff).mpr (contMDiffAt_iff_contDiffAt.mpr hz)
        let b : ↥(TauCeti.smoothSections 𝓘(ℝ, ℂ) ℂ ℂ V) :=
          ⟨_, TauCeti.mem_smoothSections_iff.mpr hf⟩
        refine ⟨e.symm b, fun z ↦ ?_⟩
        change (e (e.symm b)).val z = a m ⟨d.proj z, hV z.property⟩ z rfl
        rw [e.apply_symm_apply]
        exact coeff_readLocal_of_mem _ (hV' z.property) _
    let b : SmoothSeries d W := fun m ↦ ⟨a m, ha m⟩
    refine ⟨b, ?_⟩
    ext m z
    rw [coeff_readSection]

theorem deck_mul (d : Data) (l : ℤ × ℤ) (F G : Series) :
    deckPull d l (F * G) = deckPull d l F * deckPull d l G := by
  ext m z
  simp only [deckPull, coeff_mk, coeff_mul, Finset.sum_apply, Pi.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

end EllipticNeighborhoods
