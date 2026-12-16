module

public import FormalNeighborhoods.Harmonic.Hamilton.Partition
import Mathlib.NumberTheory.Real.Irrational

/-! The limiting horizontal period as an ordered wall product. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

variable {d : Data} {m : ℕ} {a b : ℝ}

variable {h : Walls d} {H : ℂ → Walls d}

/-- Mode isolation, stated independently of the subdivision of the period. -/
def HorizontalApproximation (h : Walls d) (H : ℂ → Walls d) : Prop :=
  ∀ (j : ℕ), 0 < j → ∀ (o : Option ℤ) (a b R : ℝ),
    (∀ p : ℤ, -(p : ℝ) / (d.n * j) ∈ uIcc a b → o = some p) →
    ∀ ε > 0, ∀ᶠ t : ℝ in atTop, MassBound a b R ε
      (fun s z ↦ coeff j (gaussianHorizontal d H (s,t)) z - singleCenterProfile d h j o t s z)

theorem WallInterval.empty_close (hH : IsCompletion h H) (hA : HorizontalApproximation h H)
    (hi : WallInterval d m a b []) :
    ClosePaths m a b (gaussianRectangle d hH).horizontalPath (fun _ ↦ HamiltonPath.zero) := by
  apply closePaths_of_coeff
  intro j hj R _ ε hε
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp only [HamiltonPath.positive,Pi.zero_apply,sub_zero]
    exact Eventually.of_forall fun _ ↦ massBound_zero _ _ _ hε.le
  have he := hA j hj' none a b R (fun p hp ↦ by
    obtain ⟨q,hq,_⟩ := hi.mode_mem hj' hj hp
    simp at hq) ε hε
  simpa only [HamiltonRectangle.horizontalPath,gaussianRectangle,HamiltonPath.zero,map_zero,
    Pi.zero_apply,singleCenterProfile,sub_zero] using he

theorem WallInterval.single_close (hH : IsCompletion h H) (hA : HorizontalApproximation h H)
    {q : ℚ} (hi : WallInterval d m a b [q]) :
    ClosePaths m a b (gaussianRectangle d hH).horizontalPath (singleWall h q) := by
  apply closePaths_of_coeff
  intro j hj R _ ε hε
  rcases Nat.eq_zero_or_pos j with rfl | hj'
  · simp only [HamiltonPath.positive,Pi.zero_apply,sub_zero]
    exact Eventually.of_forall fun _ ↦ massBound_zero _ _ _ hε.le
  have he := hA j hj' (slopeIndex q j) a b R (fun p hp ↦ by
    obtain ⟨r,hr,e⟩ := hi.mode_mem hj' hj hp
    rwa [List.mem_singleton.mp hr] at e) ε hε
  simpa only [HamiltonRectangle.horizontalPath,gaussianRectangle,singleWall_coeff h q _ _ hj'] using he

theorem horizontal_limit_interval (hH : IsCompletion h H) (hA : HorizontalApproximation h H)
    {ss : List ℚ} (hi : WallInterval d m a b ss) (F : entireSeries) :
    TendsThrough m
      (fun t ↦ transport ((gaussianRectangle d hH).horizontalPath t) a b (deckStepAlgHom d F))
      (hamiltonStepAlgHom h ss F) := by
  induction ss generalizing b with
  | nil =>
    apply transport_approximation (boundedPaths_const _ _ _ _) (hi.empty_close hH hA) (.const _ _)
    simp only [transport_zero_path,hamiltonStepAlgHom]
    exact .const _ _
  | cons q qs ih =>
    obtain ⟨c,hl,hr⟩ := hi.split
    obtain ⟨hq,hq'⟩ := hr.interior List.mem_cons_self
    have Ht := transport_approximation (bounded_singleWall h q m c b) (hr.single_close hH hA)
      (ih hl) (singleWall_limit h q hq hq' m _)
    simp_rw [transport_trans] at Ht
    exact Ht

/-- As the vertical depth tends to infinity, the period operator converges through the stated degree
to the ordered wall step. -/
theorem horizontal_limit (hH : IsCompletion h H) (hA : HorizontalApproximation h H)
    (hs : Irrational b) {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss) (F : entireSeries) :
    TendsThrough m (fun t ↦ gaussianPeriod d hH (b-1) t F) (hamiltonStepAlgHom h ss F) := by
  simp only [gaussianPeriod,sub_add_cancel]
  exact horizontal_limit_interval hH hA (.of_slopes hs hss) F

/-- The horizontal Gaussian transport has the ordered wall action as its limiting conjugacy. -/
theorem gaussian_conjugacy (hH : IsCompletion h H) (hA : HorizontalApproximation h H)
    (hs : Irrational b) {ss : List ℚ} (hss : IsSlopeList d (-b*d.n) m ss)
    (y : ℝ) (F : entireSeries) :
    JetEq (m+1)
      (gaussianPeriod d hH (b-1) y (verticalLimit (gaussian_smallTail hH hs) y F)).val
      (verticalLimit (gaussian_smallTail hH hs) y (hamiltonStepAlgHom h ss F)).val := by
  have he := period_limit hH (s := b-1) (by rwa [sub_add_cancel]) y (horizontal_limit hH hA hs hss F)
  simpa only [sub_add_cancel] using he

end FormalNeighborhoods
