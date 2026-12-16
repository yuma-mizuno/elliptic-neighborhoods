module

public import FormalNeighborhoods.Harmonic.Hamilton.PeriodLimit
public import FormalNeighborhoods.Harmonic.Hamilton.WallPath

/-!
# Approximation of Hamiltonian transports

Hamiltonian paths whose coefficients approach one another in integrated disc norms have nearby
transports on finite jets. The resulting convergence applies to families with bounded path mass.
-/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set
open scoped Topology ContDiff

variable {m : ℕ} {a b : ℝ} {F G : entireSeries} {A B : ℝ → HamiltonPath}

/-- Eventual uniform bounds, on each base disc, for the integrated coefficient size through the
given order. -/
def BoundedPaths (m : ℕ) (a b : ℝ) (A : ℝ → HamiltonPath) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, PathBound m a b R C (A t)

/-- The integrated disc bounds for the difference between the two path families tend to zero through
the given order. -/
def ClosePaths (m : ℕ) (a b : ℝ) (B A : ℝ → HamiltonPath) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ t in atTop, PathBound m a b R ε ((B t).diff (A t))

theorem closePaths_of_coeff
    (hc : ∀ j ≤ m, ∀ R : ℝ, 0 ≤ R → ∀ ε > 0, ∀ᶠ t in atTop,
      MassBound a b R ε (fun s z ↦ coeff j ((B t).field s) z - coeff j ((A t).field s) z)) :
    ClosePaths m a b B A := by
  intro R hR ε hε
  filter_upwards [eventually_all.mpr (fun j : Fin (m+1) ↦ hc j.val (by omega) R hR ε hε)]
    with t ht j hj
  simpa only [HamiltonPath.diff,map_sub,Pi.sub_apply] using! ht ⟨j,by omega⟩

theorem boundedPaths_of_coeff
    (hc : ∀ j ≤ m, ∀ R : ℝ, 0 ≤ R → ∃ C ≥ 0, ∀ t,
      MassBound a b R C (fun s ↦ coeff j ((A t).field s))) : BoundedPaths m a b A := by
  intro R hr
  choose c _ hc' using fun j : Fin (m+1) ↦ hc j.val (by omega) R hr
  obtain ⟨C,hC⟩ := Finite.exists_le c
  refine ⟨max C 0,le_max_right _ _,Eventually.of_forall fun t j hj ↦ ?_⟩
  let k : Fin (m+1) := ⟨j,by omega⟩
  exact (hc' k t).mono ((hC k).trans (le_max_left _ _))

theorem boundedPaths_const (m : ℕ) (a b : ℝ) (B : HamiltonPath) :
    BoundedPaths m a b (fun _ ↦ B) := by
  intro R _
  obtain ⟨C,hC,h⟩ := pathBound_exists m a b R B
  exact ⟨C,hC,Eventually.of_forall fun _ ↦ h⟩

theorem PathBound.of_diff {R C D : ℝ} {A B : HamiltonPath} (h : PathBound m a b R C A)
    (h' : PathBound m a b R D (B.diff A)) : PathBound m a b R (D+C) B := by
  intro j hj
  simpa only [HamiltonPath.diff,map_sub,Pi.sub_apply,sub_add_cancel] using (h' j hj).add (h j hj)

/-- Closeness of bounded Hamiltonian paths gives convergence of the corresponding transported
coefficients. -/
theorem transport_approximation {X : ℝ → entireSeries}
    (hA : BoundedPaths m a b A) (hBA : ClosePaths m a b B A)
    (hX : TendsThrough m X F) (hG : TendsThrough m (fun t ↦ transport (A t) a b F) G) :
    TendsThrough m (fun t ↦ transport (B t) a b (X t)) G := by
  intro R hr ε he
  have hr' : 0 ≤ R + ↑m := by positivity
  obtain ⟨C,hC,hc⟩ := hA _ hr'
  obtain ⟨D,hD,hd⟩ := discBound_exists m (R+m) F
  obtain ⟨K,hK,hs⟩ := transport_stability m (show 0 ≤ C+D+1 by positivity)
  let δ := min 1 (ε/2 / (K+1))
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hc,hBA _ hr' δ hδ,hX _ hr' δ hδ,hG _ hr (ε/2) (by positivity)]
    with t ht h1 h2 h3
  have hd' : δ ≤ 1 := min_le_left _ _
  have hh := (hs hδ.le ((ht.of_diff h1).mono le_rfl le_rfl (by linarith))
    (ht.mono le_rfl le_rfl (by linarith)) h1 (hd.mono le_rfl le_rfl (by linarith))
    h2 b right_mem_uIcc).2
  have he' := (le_div_iff₀ (by positivity : 0 < K + 1)).mp
    (show δ ≤ ε/2 / (K+1) from min_le_right _ _)
  exact (hh.trans h3).mono le_rfl le_rfl (by nlinarith)

end FormalNeighborhoods
