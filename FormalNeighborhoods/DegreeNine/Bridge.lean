module

public import FormalNeighborhoods.DegreeNine.Reconstruction
public import FormalNeighborhoods.Theta.Bracket.Basic
import TauCeti.Analysis.Complex.Theta.Vanishing

/-!
# Degree-nine wall coordinates and the general formal theory

The degree-nine wall product uses the slope window $(-9/2,9/2]$. These
identifications compare its wall Hamiltonians, polar numerators, and
obstruction pairing with the general constructions for a normal line of
degree nine.
-/

@[expose] public section
noncomputable section
namespace DegreeNine

open PowerSeries

/-- The marked degree-nine curve at the chosen period. -/
abbrev data (τ : ℂ) (hτ : 0 < τ.im) : FormalNeighborhoods.Data := ⟨9, by decide, τ, hτ⟩

/-- The left endpoint, excluded, of the chosen window of degree-nine wall slopes. -/
def slopeCut : ℝ := -9 / 2

/-- The explicit degree-nine slope list is the increasing list required by the general wall
construction. -/
theorem slopes_spec (τ : ℂ) (hτ : 0 < τ.im) (M : ℕ) :
    FormalNeighborhoods.IsSlopeList (data τ hτ) slopeCut M (slopes M) := by
  constructor
  · exact (Finset.sortedLT_sort _).pairwise
  · intro s
    have hcut : slopeCut < (s : ℝ) ∧ (s : ℝ) ≤ slopeCut + (data τ hτ).n ↔
        (-9/2 : ℚ) < s ∧ s ≤ 9/2 := by
      have hleft : ((-9/2 : ℚ) : ℝ) = slopeCut := by norm_num [slopeCut]
      have hright : ((9/2 : ℚ) : ℝ) = slopeCut + (data τ hτ).n := by
        norm_num [slopeCut, data]
      rw [← hright, ← hleft, Rat.cast_lt, Rat.cast_le]
    rw [← and_assoc, hcut]
    unfold slopes
    simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨m, ⟨hm, hM⟩, p, _, rfl⟩, hc⟩
      have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      exact ⟨hc, m, by omega, hM, p, div_mul_cancel₀ _ hm'⟩
    · rintro ⟨hc, m, hm, hM, p, hp⟩
      have hmq : (0 : ℚ) < m := by exact_mod_cast hm
      have hs : (p : ℚ) / m = s := (div_eq_iff hmq.ne').mpr hp.symm
      refine ⟨⟨m, ⟨by omega, hM⟩, p, ⟨?_, ?_⟩, hs⟩, hc⟩
      · have hb := mul_le_mul_of_nonneg_right hc.1.le hmq.le
        have hbound : -(9 * (m : ℚ)) ≤ (p : ℚ) := by linarith
        exact_mod_cast hbound
      · have hb := mul_le_mul_of_nonneg_right hc.2 hmq.le
        have hbound : (p : ℚ) ≤ 9 * (m : ℚ) := by linarith
        exact_mod_cast hbound

theorem eq_slopes_of_spec {τ : ℂ} {hτ : 0 < τ.im} {M : ℕ} {ss : List ℚ}
    (hs : FormalNeighborhoods.IsSlopeList (data τ hτ) slopeCut M ss) :
    ss = slopes M := by
  have ht := slopes_spec τ hτ M
  have hp := (List.perm_ext_iff_of_nodup hs.1.nodup ht.1.nodup).mpr
    (fun s ↦ (hs.2 s).trans (ht.2 s).symm)
  exact hp.eq_of_sortedLE hs.1.sortedLT.sortedLE ht.1.sortedLT.sortedLE

theorem finEquiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem atIndex_nat_lt {n p : ℕ} (x : Vec n) (hp : p < n) :
    atIndex x (p : ℤ) = x ⟨p, hp⟩ := by
  have hn : n ≠ 0 := (Nat.zero_lt_of_lt hp).ne'
  let : NeZero n := ⟨hn⟩
  rw [atIndex, dite_eq_right hn]
  apply congrArg x
  apply Fin.ext
  rw [finEquiv_symm_val, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp]

private theorem atIndex_eq_entry {τ : ℂ} {hτ : 0 < τ.im} (w : Walls) (m : ℕ) (p : ℤ)
    (hm : 0 < m) :
    atIndex (w m) p = FormalNeighborhoods.Walls.entry (d := data τ hτ) w m p := by
  have hn : 0 < 9 * m := by omega
  let : NeZero (9 * m) := ⟨hn.ne'⟩
  have he : (((ZMod.finEquiv (9 * m)).symm (p : ZMod (9 * m))).val : ℤ) =
      p % (↑(9 * m) : ℤ) := by
    rw [finEquiv_symm_val, ZMod.val_intCast]
  have hv : ((ZMod.finEquiv (9 * m)).symm (p : ZMod (9 * m))).val =
      (p % (↑(9 * m) : ℤ)).toNat := by rw [← he, Int.toNat_natCast]
  have hb : (p % (↑(9 * m) : ℤ)).toNat < 9 * m :=
    hv ▸ ((ZMod.finEquiv (9 * m)).symm (p : ZMod (9 * m))).isLt
  rw [atIndex, dite_eq_right hn.ne', FormalNeighborhoods.Walls.entry, dite_eq_left hb]
  exact congrArg (w m) (Fin.ext hv)

/-- The degree-nine wall Hamiltonian coincides with the general Hamiltonian specialized to the
degree-nine normal line. -/
theorem wall_eq (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (s : ℚ) :
    wall τ w s = FormalNeighborhoods.wall (d := data τ hτ) w s := by
  apply PowerSeries.ext
  intro m
  funext z
  simp only [wall, FormalNeighborhoods.wall, coeff_mk, data]
  split_ifs with h
  · rw [atIndex_eq_entry (hτ := hτ) w m _ h.1]
    simp only [Function.Periodic.qParam, FormalNeighborhoods.kappa, Complex.ofReal_one, div_one]
    congr 2
    ring
  · rfl

/-- The exponential action on a degree-nine pole numerator agrees with the general normalized
pole flow. -/
theorem flow_eq (a : ℕ) (H U : Series) :
    flow a H U = FormalNeighborhoods.poleFlow a H U := by
  unfold flow FormalNeighborhoods.poleFlow FormalNeighborhoods.flow
  simp only [D, E, FormalNeighborhoods.euler, κ, FormalNeighborhoods.kappa, coeff_exp,
    RingHom.id_apply, Algebra.algebraMap_self, one_div]

/-- The degree-nine ordered wall product is the general pole step in the chosen slope window. -/
theorem step_eq (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (a M : ℕ) (U : Series) :
    step τ w a M U =
      FormalNeighborhoods.poleStandardStep (d := data τ hτ) w (slopes M) a U := by
  have hflow : (fun s : ℚ ↦ flow a (wall τ w s)) =
      fun s ↦ FormalNeighborhoods.poleFlow a
        (FormalNeighborhoods.wall (d := data τ hτ) w s) := by
    funext s U
    rw [flow_eq, wall_eq τ hτ]
  rw [step, hflow, FormalNeighborhoods.poleStandardStep]
  rfl

theorem regular_iff (U : Series) :
    Regular U ↔ FormalNeighborhoods.Entire U ∧ FormalNeighborhoods.PeriodicSeries U := by
  constructor
  · intro h
    exact ⟨fun j z ↦ (h j).1.analyticAt z, fun j ↦ (h j).2⟩
  · intro h j
    exact ⟨fun z ↦ (h.1 j z).differentiableAt, h.2 j⟩

/-- The degree-nine numerator conditions are equivalent to the general all-order conditions on a
pole numerator. -/
theorem numerator_iff (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (a : ℕ) (U : Series) :
    Numerator τ w a U ↔
      FormalNeighborhoods.IsPoleNumerator (d := data τ hτ) w slopeCut a U := by
  rw [Numerator, regular_iff, FormalNeighborhoods.IsPoleNumerator, and_assoc]
  simp only [InvariantThrough, step_eq τ hτ]
  constructor
  · rintro ⟨he, hp, h⟩
    refine ⟨he, hp, fun M ss hs ↦ ?_⟩
    rw [eq_slopes_of_spec hs]
    exact h M
  · rintro ⟨he, hp, h⟩
    exact ⟨he, hp, fun M ↦ h M (slopes M) (slopes_spec τ hτ M)⟩

private theorem D_C_const (c : ℂ) : D (C (fun _ ↦ c)) = 0 := by
  apply PowerSeries.ext
  intro j
  funext z
  simp only [D, coeff_mk, coeff_C]
  split_ifs <;> simp

private theorem flow_zero_C_const (H : Series) (c : ℂ) :
    flow 0 H (C (fun _ ↦ c)) = C (fun _ ↦ c) := by
  let U : Series := C (fun _ ↦ c)
  let ad : Series → Series := fun P ↦ E H * D P - D H * (E P - 0 • P)
  have hC : ad U = 0 := by simp [ad, U, D_C_const, E]
  have hzero : ad 0 = 0 := by
    have hCZ : (C (fun _ : ℂ ↦ (0 : ℂ)) : Series) = 0 := map_zero C
    have hD : D 0 = 0 := by simpa only [hCZ] using D_C_const 0
    simp [ad, E, hD]
  have hpos (i : ℕ) : ad^[i+1] U = 0 := by
    induction i with
    | zero => simpa using hC
    | succ i hi => rw [Function.iterate_succ_apply', hi, hzero]
  apply PowerSeries.ext
  intro j
  change coeff j (PowerSeries.mk fun k ↦ ∑ i ∈ Finset.range (k+1),
    coeff i (PowerSeries.exp ℚ) • coeff k (ad^[i] U)) = coeff j U
  rw [coeff_mk, Finset.sum_eq_single 0]
  · simp [coeff_exp]
  · intro i _ hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hpos]
    simp
  · simp

private theorem step_zero_C_const (τ : ℂ) (w : Walls) (M : ℕ) (c : ℂ) :
    step τ w 0 M (C (fun _ ↦ c)) = C (fun _ ↦ c) := by
  unfold step
  have hdeck :
      (PowerSeries.mk fun j z ↦ TauCeti.thetaFactor 9 τ 0 0 0 1 z ^ j *
        (TauCeti.thetaFactor 9 τ 0 0 0 1 z)⁻¹ ^ 0 *
        coeff j (C (fun _ ↦ c) : Series) (z + τ)) = C (fun _ ↦ c) := by
    apply PowerSeries.ext
    intro j
    funext z
    by_cases hj : j = 0
    · subst j
      simp [coeff_C]
    · simp [coeff_C_of_ne_zero hj]
  rw [hdeck]
  generalize slopes M = ss
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.foldr_cons, ih, flow_zero_C_const]

private theorem numerator_zero_const (τ : ℂ) (w : Walls) (c : ℂ) :
    Numerator τ w 0 (C (fun _ ↦ c)) := by
  constructor
  · intro j
    rw [coeff_C]
    split_ifs <;> exact ⟨differentiable_const _, fun _ ↦ rfl⟩
  · intro M
    rw [InvariantThrough, step_zero_C_const]

theorem lifts_iff_liftsAll (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) :
    Lifts τ w ↔ FormalNeighborhoods.LiftsAll (d := data τ hτ) w slopeCut := by
  constructor
  · intro h a f
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hmem : f.val ∈ TauCeti.thetaSections 0 τ 0 0 := f.property
      obtain ⟨c, hc⟩ := (TauCeti.mem_thetaSections_zero_iff_const hτ.ne'
        ⟨0, Int.cast_zero⟩ ⟨0, Int.cast_zero⟩).mp hmem
      exact ⟨C (fun _ ↦ c), (numerator_iff τ hτ w 0 _).mp (numerator_zero_const τ w c),
        by simpa [coeff_C] using hc.symm⟩
    · obtain ⟨U, hU, hf⟩ := h a ha f
      exact ⟨U, (numerator_iff τ hτ w a U).mp hU, hf⟩
  · intro h a _ f
    obtain ⟨U, hU, hf⟩ := h a f
    exact ⟨U, (numerator_iff τ hτ w a U).mpr hU, hf⟩

theorem isPolarRepresentative_iff (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (a : ℕ) (f : Sections τ a) (U : Series) :
    IsPolarRepresentative τ w a f U ↔
      FormalNeighborhoods.IsPolarClass (d := data τ hτ) w slopeCut a U ∧ coeff 0 U = f.val := by
  constructor
  · intro h
    obtain ⟨he,hp⟩ := (regular_iff U).mp h.regular
    refine ⟨⟨he, hp, h.truncated, fun ss hs ↦ ?_⟩, h.leading⟩
    rw [eq_slopes_of_spec hs]
    simpa only [InvariantThrough, step_eq τ hτ, Nat.add_zero, FormalNeighborhoods.EqBelow] using h.invariant
  · rintro ⟨⟨he, hp, hz, hi⟩, hf⟩
    refine ⟨(regular_iff U).mpr ⟨he,hp⟩, hf, hz, ?_⟩
    simpa only [InvariantThrough, step_eq τ hτ] using hi (slopes a) (slopes_spec τ hτ a)

theorem gaussian_eq (τ : ℂ) (n j : ℕ) :
    gaussian τ n j = Complex.exp (FormalNeighborhoods.kappa * τ * (j : ℂ)^2 / (2 * n)) := by
  simp only [gaussian, Function.Periodic.qParam, FormalNeighborhoods.kappa, Complex.ofReal_one,
    div_one]
  congr 1
  ring

theorem value_eq (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (m : ℕ) :
    value τ hτ m (w m) = FormalNeighborhoods.wallValue (d := data τ hτ) w m := by
  simp only [value, FormalNeighborhoods.wallValue, gaussian_eq, data, Nat.cast_mul, mul_assoc]

theorem obstruction_eq (τ : ℂ) (hτ : 0 < τ.im) (w : Walls) (a b : ℕ) (U V : Series) :
    obstruction τ w a (a+b) U V =
      FormalNeighborhoods.polarPair (d := data τ hτ) w a b (slopes (a+b)) U V := by
  simp [obstruction, FormalNeighborhoods.polarPair, FormalNeighborhoods.transverseCT,
    step_eq τ hτ, TauCeti.twistedFourierCoeff_eq_integral]

/-- The degree-nine span of theta brackets is the general theta bracket subspace for the
degree-nine normal line. -/
theorem bracketSpan_eq (τ : ℂ) (hτ : 0 < τ.im) (m : ℕ) :
    Submodule.span ℂ (bracketSet τ m) = FormalNeighborhoods.thetaBracketSpan (data τ hτ) m :=
  rfl

theorem bracketsSpan_of_quotient_finrank (τ : ℂ) (hτ : 0 < τ.im)
    (hz : ∀ m, 2 ≤ m →
      Module.finrank ℂ (FormalNeighborhoods.PoissonQuotient (data τ hτ) m) = 0) :
    BracketsSpan τ := by
  intro m hm
  rw [bracketSpan_eq τ hτ]
  have hdim : 0 < 9 * m := by omega
  let : Module.Finite ℂ (Sections τ m) :=
    Module.Finite.of_basis (TauCeti.thetaSectionsBasis hdim hτ 0 0)
  have : Subsingleton (FormalNeighborhoods.PoissonQuotient (data τ hτ) m) :=
    Module.finrank_zero_iff.mp (hz m hm)
  exact Submodule.Quotient.subsingleton_iff.mp this

end DegreeNine
