module

public import EllipticNeighborhoods.Geometry.Coordinates
public import EllipticNeighborhoods.Geometry.Adapted
public import EllipticNeighborhoods.Walls.NormalForm

/-! Descent of Taylor pullbacks in local harmonic coordinates. -/
public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter TopologicalSpace Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {A : Global d}

/-- Local coordinate solutions from transport. The transition equations compare the
images of the two analytic coordinates on overlaps, including the deck factor in the
transverse coordinate. -/
structure HarmonicChartData (g : BoundaryGerm d) (Ω : Volume g.S) (A : Global d) where
  Z : g.Chart → Series
  T : g.Chart → Series
  smoothZ : ∀ i j, ContDiffOn ℝ ∞ (coeff j (Z i)) i.U
  smoothT : ∀ i j, ContDiffOn ℝ ∞ (coeff j (T i)) i.U
  base : ∀ i (z : ℂ), z ∈ i.U → coeff 0 (Z i) z = z
  normal_zero : ∀ i (z : ℂ), z ∈ i.U → coeff 0 (T i) z = 0
  normal_one : ∀ i (z : ℂ), z ∈ i.U → coeff 1 (T i) z = conormal g i z
  kernelZ : ∀ i, sameOn i.U (kernelOp d (readGlobal A) (Z i)) 0
  kernelT : ∀ i, sameOn i.U (kernelOp d (readGlobal A) (T i)) 0
  form : ∀ i, PreservesForm d (readGlobal A) (Z i) (tail (T i))
    (pull (Z i) (T i) (density Ω i)) i.U
  transition : ∀ (i j : g.Chart) (l : ℤ × ℤ) (z : ℂ), z ∈ i.U → d.shift l z ∈ j.U →
    sameAt z (pull (Z i) (T i) (i.transZ j)) (deckPull d l (Z j)) ∧
      sameAt z (pull (Z i) (T i) (i.transT j)) (deckPull d l (T j))

namespace HarmonicChartData

variable (c : HarmonicChartData g Ω A) {W : Opens d.E}

/-- The source expression of a completed section above a patch and an arbitrary open.
The patch is restricted only in the open on the covering plane. -/
@[expose] def chartSource (i : g.Chart) (F : Formal g.S W) : Series :=
  (i.overOpen W).readChart (restrict (i.overOpen_le W) F)

theorem chartSource_analytic (i : g.Chart) (F : Formal g.S W) {z : ℂ}
    (hz : z ∈ (i.overOpen W).U) (j : ℕ) :
    AnalyticAt ℂ (coeff j (chartSource i F)) z := by
  rw [chartSource, Patch.readChart, coeff_mk]
  exact ((i.overOpen W).readChartSeries (restrict (i.overOpen_le W) F)).property j ⟨z, hz⟩

/-- Taylor pullback in a patch with specified smooth coordinate images. -/
@[expose] def chartImage (i : g.Chart) (F : Formal g.S W) : Series :=
  pull (c.Z i) (c.T i) (chartSource i F)

private theorem deckPull_pow (d : Data) (l : ℤ × ℤ) (F : Series) (n : ℕ) :
    deckPull d l (F ^ n) = deckPull d l F ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h : (C (fun _ : ℂ ↦ (1 : ℂ)) : Series) = 1 := map_one C
    rw [← h, deckPull_C_const]
  | succ n ih => rw [pow_succ, deck_mul, ih, pow_succ]

private theorem deckPull_C (d : Data) (l : ℤ × ℤ) (f : ℂ → ℂ) :
    deckPull d l (C f) = C (f ∘ d.shift l) := by
  ext m z
  cases m <;> simp [deckPull, coeff_C]

private theorem coeff_zero_deckPull (d : Data) (l : ℤ × ℤ) (F : Series) :
    coeff 0 (deckPull d l F) = coeff 0 F ∘ d.shift l := by
  funext z
  simp [deckPull]

private theorem coeff_deckPull_eval (d : Data) (l : ℤ × ℤ) (F : Series) (m : ℕ) (z : ℂ) :
    coeff m (deckPull d l F) z = d.factor l z ^ m * coeff m F (d.shift l z) := by
  rw [deckPull, coeff_mk]

/-- Deck reindexing after substitution is substitution of the reindexed coordinate
images. This only uses the ring structure on the target coefficient functions. -/
theorem deckPull_pull (d : Data) (l : ℤ × ℤ) (Z V F : Series) :
    deckPull d l (pull Z V F) = pull (deckPull d l Z) (deckPull d l V) F := by
  have hP : deckPull d l (Z - C (coeff 0 Z)) =
      deckPull d l Z - C (coeff 0 (deckPull d l Z)) := by
    rw [deckPull_sub, deckPull_C, coeff_zero_deckPull]
  ext m z
  rw [coeff_deckPull_eval]
  simp only [pull, coeff_mk, coeff_zero_deckPull, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have he := congrFun (congrArg (coeff m)
    (show deckPull d l ((Z - C (coeff 0 Z)) ^ k * V ^ j) = _
      by rw [deck_mul, deckPull_pow, deckPull_pow, hP])) z
  rw [coeff_deckPull_eval, coeff_zero_deckPull] at he
  rw [← he]
  ring

theorem chartImage_transition (i j : g.Chart) (F : Formal g.S W) (l : ℤ × ℤ) {z : ℂ}
    (hi : z ∈ i.U) (hj : d.shift l z ∈ j.U) (hz : z ∈ lifts d W) :
    sameAt z (c.chartImage i F) (deckPull d l (c.chartImage j F)) := by
  let i' := i.overOpen W
  let j' := j.overOpen W
  let U := i.transZ j
  let V := i.transT j
  let w := d.shift l z
  have hw : w ∈ lifts d W := shift_mem_lifts l ⟨z, hz⟩
  have hF (k : ℕ) : coeff k (chartSource i F) =ᶠ[𝓝 z] coeff k (pull U V (chartSource j F)) := by
    have h₁ : ∀ᶠ z' in 𝓝 z, z' ∈ i'.U := i'.U.isOpen.eventually_mem ⟨hi, hz⟩
    have hc : Continuous (d.shift l) := by unfold Data.shift; fun_prop
    have h₂ : ∀ᶠ z' in 𝓝 z, d.shift l z' ∈ j'.U :=
      hc.continuousAt.eventually (j'.U.isOpen.eventually_mem (show w ∈ j'.U from ⟨hj, hw⟩))
    filter_upwards [h₁, h₂] with z' hz' hw'
    exact chart_transition i' j' (i.overOpen_le W) (j.overOpen_le W) F l hz' hw' k
  have hUV : Overlap i j z w := ⟨hi, hj, d.proj_shift l z⟩
  have hU₀ : coeff 0 U z = w := hUV.Z0
  have hV₀ : coeff 0 V =ᶠ[𝓝 z] 0 := hUV.T0
  have hcomp : sameAt z (pull (c.Z i) (c.T i) (pull U V (chartSource j F)))
      (pull (pull (c.Z i) (c.T i) U) (pull (c.Z i) (c.T i) V) (chartSource j F)) := by
    apply pull_comp_at
    · rw [c.base i z hi]; exact hUV.Z
    · rw [c.base i z hi]; exact hUV.T
    · rw [c.base i z hi]; exact hV₀
    · exact c.normal_zero i z hi
    · rw [c.base i z hi, hU₀]
      exact chartSource_analytic j F ⟨hj, hw⟩
  intro m
  change coeff m (pull (c.Z i) (c.T i) (chartSource i F)) z =
    coeff m (deckPull d l (pull (c.Z j) (c.T j) (chartSource j F))) z
  rw [coeff_pull_congr (fun k _ ↦ c.base i z hi ▸ hF k), hcomp m, deckPull_pull]
  exact AgreeBelow.pull (m := m + 1) (by omega)
    (fun k _ ↦ (c.transition i j l z hi hj).1 k)
    (fun k _ ↦ (c.transition i j l z hi hj).2 k) (chartSource j F) m (Nat.lt_succ_self m)

private theorem deckPull_trivial (d : Data) (F : Series) : deckPull d (0, 0) F = F := by
  ext j z
  simp [deckPull, Data.factor, Data.shift]

private def liftChart (z : ℂ) : g.Chart := (patch_cover g.S z).choose

private theorem liftChart_mem (z : ℂ) : z ∈ (liftChart (g := g) z).U :=
  (patch_cover g.S z).choose_spec

/-- The pointwise lift is independent of the chosen patch by the transition identities. -/
def image (F : Formal g.S W) : Local d W :=
  PowerSeries.mk fun m z ↦ coeff m (c.chartImage (liftChart z) F) z

theorem coeff_image_chart (i : g.Chart) (F : Formal g.S W) (z : lifts d W) (hz : z.val ∈ i.U)
    (m : ℕ) : coeff m (c.image F) z = coeff m (c.chartImage i F) z := by
  rw [image, coeff_mk]
  have hr : d.shift (0, 0) z = z := by simp [Data.shift]
  have hr' : d.shift (0, 0) z ∈ i.U := by rwa [hr]
  have h := c.chartImage_transition (liftChart z) i F (0, 0)
    (liftChart_mem z) hr' z.property
  rw [deckPull_trivial] at h
  exact h m

theorem image_chart (i : g.Chart) (F : Formal g.S W) :
    sameOn (i.overOpen W).U (readLocal (c.image F)) (c.chartImage i F) := by
  intro z hz m
  rw [coeff_readLocal_of_mem _ hz.2, c.coeff_image_chart i F ⟨z, hz.2⟩ hz.1]

private def restrictAlgHom {S : Surface d} {U V : Opens d.E} (h : U ≤ V) :
    Formal S V →ₐ[ℂ] Formal S U where
  toFun := restrict h
  map_zero' := by apply Subtype.ext; rfl
  map_one' := by apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; rfl
  commutes' _ := by apply Subtype.ext; rfl

private def sourceAlgHom (i : g.Chart) (W : Opens d.E) :
    Formal g.S W →ₐ[ℂ] PowerSeries ((i.overOpen W).U → ℂ) :=
  (i.overOpen W).readChartAlgHom.comp (restrictAlgHom (i.overOpen_le W))

private theorem coeff_sourceAlgHom (i : g.Chart) (F : Formal g.S W) (z : (i.overOpen W).U) (j : ℕ) :
    coeff j (sourceAlgHom i W F) z = coeff j (chartSource i F) z := by
  rw [chartSource, Patch.readChart, coeff_mk, extendCoeff_on _ z.property]
  rfl

private theorem chartSource_add (i : g.Chart) (F G : Formal g.S W) :
    sameOn (i.overOpen W).U (chartSource i (F + G)) (chartSource i F + chartSource i G) := by
  intro z hz j
  let w : (i.overOpen W).U := ⟨z, hz⟩
  rw [map_add, Pi.add_apply, ← coeff_sourceAlgHom i (F + G) w j, map_add, map_add, Pi.add_apply,
    coeff_sourceAlgHom, coeff_sourceAlgHom]

private theorem chartSource_mul (i : g.Chart) (F G : Formal g.S W) :
    sameOn (i.overOpen W).U (chartSource i (F * G)) (chartSource i F * chartSource i G) := by
  intro z hz j
  let w : (i.overOpen W).U := ⟨z, hz⟩
  rw [← coeff_sourceAlgHom i (F * G) w j, map_mul, coeff_mul, coeff_mul, Finset.sum_apply,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, coeff_sourceAlgHom, coeff_sourceAlgHom]

private theorem chartSource_scalar (i : g.Chart) (a : ℂ) :
    sameOn (i.overOpen W).U (chartSource i (algebraMap ℂ (Formal g.S W) a)) (C (fun _ ↦ a)) := by
  intro z hz j
  let w : (i.overOpen W).U := ⟨z, hz⟩
  rw [← coeff_sourceAlgHom i _ w j, AlgHom.commutes, PowerSeries.algebraMap_apply, coeff_C, coeff_C]
  split_ifs <;> rfl

theorem image_add (F G : Formal g.S W) : c.image (F + G) = c.image F + c.image G := by
  ext m z
  let i := liftChart (g := g) z
  have hi : z.val ∈ i.U := liftChart_mem z
  have hz : z.val ∈ (i.overOpen W).U := ⟨hi, z.property⟩
  rw [map_add, Pi.add_apply, c.coeff_image_chart i _ z hi, c.coeff_image_chart i F z hi,
    c.coeff_image_chart i G z hi]
  change coeff m (pull (c.Z i) (c.T i) (chartSource i (F + G))) z =
    coeff m (pull (c.Z i) (c.T i) (chartSource i F)) z +
      coeff m (pull (c.Z i) (c.T i) (chartSource i G)) z
  rw [coeff_pull_congr (G := chartSource i F + chartSource i G) (fun k _ ↦ by
    rw [c.base i z hi]
    exact Series.eventuallyEq_coeff (U := (i.overOpen W).U) (chartSource_add i F G) hz k)]
  have hF (j : ℕ) : AnalyticAt ℂ (coeff j (chartSource i F)) (coeff 0 (c.Z i) z) := by
    rw [c.base i z hi]; exact chartSource_analytic i F hz j
  have hG (j : ℕ) : AnalyticAt ℂ (coeff j (chartSource i G)) (coeff 0 (c.Z i) z) := by
    rw [c.base i z hi]; exact chartSource_analytic i G hz j
  simpa only [map_add, Pi.add_apply] using pull_add_at (V := c.T i) hF hG m

theorem image_mul (F G : Formal g.S W) : c.image (F * G) = c.image F * c.image G := by
  ext m z
  let i := liftChart (g := g) z
  have hi : z.val ∈ i.U := liftChart_mem z
  have hz : z.val ∈ (i.overOpen W).U := ⟨hi, z.property⟩
  rw [c.coeff_image_chart i _ z hi]
  have hF (j : ℕ) : AnalyticAt ℂ (coeff j (chartSource i F)) (coeff 0 (c.Z i) z) := by
    rw [c.base i z hi]; exact chartSource_analytic i F hz j
  have hG (j : ℕ) : AnalyticAt ℂ (coeff j (chartSource i G)) (coeff 0 (c.Z i) z) := by
    rw [c.base i z hi]; exact chartSource_analytic i G hz j
  change coeff m (pull (c.Z i) (c.T i) (chartSource i (F * G))) z = _
  rw [coeff_pull_congr (G := chartSource i F * chartSource i G) (fun k _ ↦ by
      rw [c.base i z hi]
      exact Series.eventuallyEq_coeff (U := (i.overOpen W).U) (chartSource_mul i F G) hz k),
    pull_mul_at (c.normal_zero i z hi) hF hG m, coeff_mul, coeff_mul,
    Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.mul_apply, c.coeff_image_chart i F z hi, c.coeff_image_chart i G z hi]
  rfl

theorem image_scalar (a : ℂ) :
    c.image (algebraMap ℂ (Formal g.S W) a) = algebraMap ℂ (Local d W) a := by
  ext m z
  let i := liftChart (g := g) z
  have hi : z.val ∈ i.U := liftChart_mem z
  have hz : z.val ∈ (i.overOpen W).U := ⟨hi, z.property⟩
  rw [c.coeff_image_chart i _ z hi, chartImage,
    coeff_pull_congr (G := C (fun _ ↦ a)) (fun k _ ↦ by
      rw [c.base i z hi]
      exact Series.eventuallyEq_coeff (U := (i.overOpen W).U) (chartSource_scalar i a) hz k),
    pull_scalar, PowerSeries.algebraMap_apply,
    coeff_C, coeff_C]
  split_ifs <;> rfl

/-- The descended algebra homomorphisms on all open sets. -/
@[expose] def candidate : Candidate g where
  A := A
  φ W :=
    { toFun := c.image
      map_zero' := by simpa only [map_zero] using c.image_scalar (W := W) 0
      map_one' := by simpa only [map_one] using c.image_scalar (W := W) 1
      map_add' := c.image_add
      map_mul' := c.image_mul
      commutes' := c.image_scalar }

theorem candidate_read_chart (i : g.Chart) (F : Formal g.S W) :
    sameOn (i.overOpen W).U (readLocal (c.candidate.φ W F)) (c.chartImage i F) :=
  c.image_chart i F

private theorem chartSource_restrict (i : g.Chart) {U : Opens d.E} (h : U ≤ W)
    (F : Formal g.S W) {z : ℂ} (hz : z ∈ (i.overOpen U).U) (m : ℕ) :
    coeff m (chartSource i (restrict h F)) z = coeff m (chartSource i F) z := by
  have hw : z ∈ (i.overOpen W).U := ⟨hz.1, h hz.2⟩
  rw [chartSource, chartSource, Patch.coeff_readChart_at_cut _ _ (Nat.lt_succ_self m) hz,
    Patch.coeff_readChart_at_cut _ _ (Nat.lt_succ_self m) hw]
  unfold Patch.cutCoeff Patch.cutCoeffGerm
  rfl

theorem compatible : Compatible g c.candidate := by
  intro U V h F z hz m
  let i := liftChart (g := g) z
  have hi : z ∈ i.U := liftChart_mem z
  have hu : z ∈ (i.overOpen U).U := ⟨hi, hz⟩
  have hv : z ∈ (i.overOpen V).U := ⟨hi, h hz⟩
  rw [c.candidate_read_chart i (restrict h F) z hu m, c.candidate_read_chart i F z hv m]
  unfold chartImage
  apply coeff_pull_congr
  intro k _
  rw [c.base i z hi]
  filter_upwards [(i.overOpen U).U.isOpen.mem_nhds hu] with w hw
  exact chartSource_restrict i h F hw k

theorem image_deck (F : Formal g.S W) (m : ℕ) (l : ℤ × ℤ) (z : lifts d W) :
    d.factor l z ^ m * coeff m (c.image F) ⟨d.shift l z, shift_mem_lifts l z⟩ =
      coeff m (c.image F) z := by
  let i := liftChart (g := g) z
  let j := liftChart (g := g) (d.shift l z)
  have hi : z.val ∈ i.U := liftChart_mem z
  have hj : d.shift l z ∈ j.U := liftChart_mem _
  rw [c.coeff_image_chart j F _ hj, c.coeff_image_chart i F z hi]
  rw [← coeff_deckPull_eval]
  exact (c.chartImage_transition i j F l hi hj z.property m).symm

private theorem contDiffAt_coeff_mul {F G : Series} {z : ℂ}
    (hF : ∀ j, ContDiffAt ℝ ∞ (coeff j F) z) (hG : ∀ j, ContDiffAt ℝ ∞ (coeff j G) z)
    (j : ℕ) : ContDiffAt ℝ ∞ (coeff j (F * G)) z := by
  rw [coeff_mul]
  change ContDiffAt ℝ ∞ (fun w ↦ (∑ p ∈ Finset.antidiagonal j, coeff p.1 F * coeff p.2 G) w) z
  simp_rw [Finset.sum_apply, Pi.mul_apply]
  exact ContDiffAt.sum fun p _ ↦ (hF p.1).mul (hG p.2)

private theorem contDiffAt_coeff_pow {F : Series} {z : ℂ}
    (hF : ∀ j, ContDiffAt ℝ ∞ (coeff j F) z) (n j : ℕ) :
    ContDiffAt ℝ ∞ (coeff j (F ^ n)) z := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> exact contDiffAt_const
  | succ n ih =>
    rw [pow_succ]
    exact contDiffAt_coeff_mul ih hF j

private theorem analytic_iterated {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

theorem contDiffAt_coeff_pull {Z T F : Series} {z : ℂ}
    (hZ : ∀ k, ContDiffAt ℝ ∞ (coeff k Z) z) (hT : ∀ k, ContDiffAt ℝ ∞ (coeff k T) z)
    (hF : ∀ k, AnalyticAt ℂ (coeff k F) (coeff 0 Z z)) (m : ℕ) :
    ContDiffAt ℝ ∞ (coeff m (pull Z T F)) z := by
  have hP (k : ℕ) : ContDiffAt ℝ ∞ (coeff k (Z - C (coeff 0 Z))) z := by
    rw [map_sub, coeff_C]
    split_ifs
    · exact (hZ k).sub (hZ 0)
    · exact (hZ k).sub contDiffAt_const
  rw [pull, coeff_mk]
  refine ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦ ?_
  have hterm : ContDiffAt ℝ ∞ (iteratedDeriv k (coeff j F)) (coeff 0 Z z) :=
    (analytic_iterated (hF j) k).contDiffAt.restrict_scalars ℝ
  exact (((hterm.comp z (hZ 0)).div_const (k.factorial : ℂ)).mul
    (contDiffAt_coeff_mul (contDiffAt_coeff_pow hP k) (contDiffAt_coeff_pow hT j) m))

theorem chartImage_smooth (i : g.Chart) (F : Formal g.S W) (m : ℕ) :
    ContDiffOn ℝ ∞ (coeff m (c.chartImage i F)) (i.overOpen W).U := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_coeff_pull
  · intro j
    exact (c.smoothZ i j).contDiffAt (i.U.isOpen.mem_nhds hz.1)
  · intro j
    exact (c.smoothT i j).contDiffAt (i.U.isOpen.mem_nhds hz.1)
  · intro j
    rw [c.base i z hz.1]
    exact chartSource_analytic i F hz j

theorem image_smooth (F : Formal g.S W) (m : ℕ) :
    ContDiffOn ℝ ∞ (coeff m (readLocal (c.image F))) (lifts d W) := by
  intro z hz
  let i := liftChart (g := g) z
  have hi : z ∈ (i.overOpen W).U := ⟨liftChart_mem z, hz⟩
  apply ContDiffAt.contDiffWithinAt
  apply ((c.chartImage_smooth i F m).contDiffAt ((i.overOpen W).U.isOpen.mem_nhds hi)).congr_of_eventuallyEq
  exact Series.eventuallyEq_coeff (U := (i.overOpen W).U) (c.image_chart i F) hi m

theorem image_mem_range_readSection (F : Formal g.S W) : c.image F ∈ Set.range readSection :=
  (mem_range_readSection_iff _).mpr ⟨c.image_smooth F, c.image_deck F⟩

end HarmonicChartData

end EllipticNeighborhoods
