module

public import EllipticNeighborhoods.Walls.Stage
public import EllipticNeighborhoods.Geometry.Cylinder

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open PowerSeries Filter Series
open scoped Topology ContDiff

variable {d : Data} {g : BoundaryGerm d} {Ω : Volume g.S} {S : Surface d}
  {m : ℕ} {z : ℂ}


variable {B : g.Chart → ChartMap} {i j : g.Chart} {w : ℂ}

namespace Normalization

variable {h : Walls d} {ss : List ℚ} {a : ℤ}


variable {B' : g.Chart → ChartMap} {μ : ℝ} {M M' : ℕ} {h' : Walls d} {ss' : List ℚ}

theorem of_local (hΩ : Normalized g Ω) (b : LocalStandard g Ω h μ B) :
    (∀ m, PeriodicBelow B m) ∧
    ∀ {M ss}, IsSlopeList d μ M ss → DeckBelow B h ss (M+1) := by
  constructor
  · intro l
    obtain ⟨ss, _, he⟩ := b.2 l
    refine ⟨fun i _ ↦ b.1.analytic_Z i, fun i _ ↦ b.1.Z0 i, ?_⟩
    intro i j a w hi hj k hk
    have e := (he i j a 0 w hi (by simpa [Data.shift] using hj)).1 k hk.le
    rw [Function.iterate_zero_apply, ChartMap.act_base_add] at e
    exact e
  · intro N xs hx
    obtain ⟨ss, hs, he⟩ := b.2 N
    have h₁ : DeckBelow B h ss (N+1) := by
      intro i j a w hi hj k hk
      have e := (he i j a 1 w hi (by simpa using hj)).1 k (Nat.lt_succ_iff.mp hk)
      rw [Function.iterate_one, act_step_translate] at e
      exact e
    exact h₁.trunc hΩ b.1 (Nat.succ_pos _) hs hx le_rfl le_rfl (fun _ _ ↦ rfl)

theorem zero_wallSum (d : Data) (m : ℕ) (ss : List ℚ) (z : ℂ) :
    wallSum d m 0 ss z = 0 := by
  unfold wallSum
  apply Finset.sum_eq_zero
  intro s _
  simp [wall, Walls.entry, degreeWalls]

theorem unique_step (hΩ : Normalized g Ω)
    (b : LocalStandard g Ω h μ B) (b' : LocalStandard g Ω h' μ B')
    (hm : 0 < m) (e : SameBelow B B' m) (hh : ∀ l < m, h l = h' l) :
    SameBelow B B' (m+1) ∧ h m = h' m := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
  obtain ⟨p,hd⟩ := of_local hΩ b
  obtain ⟨p',hd'⟩ := of_local hΩ b'
  obtain ⟨K,hK,hper,he⟩ := periodic_delta b.1 b'.1 (p _) (p' _) e hm
  let u := h' m - h m
  have heq (k) (hk : k < m+1) : h' k = (h + degreeWalls d m u) k := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | rfl
    · exact (hh k hl).symm.trans (degree_below _ _ _ hl)
    · rw [Pi.add_apply, degreeWalls_self]
      exact (add_sub_cancel _ _).symm
  have h₁ := hd hs
  have h₂ := (hd' hs).trunc hΩ b'.1 (Nat.succ_pos m) hs hs le_rfl le_rfl heq
  have hm₁ : DeckBelow B h ss m := fun i j a w hi hj ↦ (h₁ i j a w hi hj).mono (Nat.le_succ m)
  have hm₂ : DeckBelow B' (h + degreeWalls d m u) ss m :=
    fun i j a w hi hj ↦ (h₂ i j a w hi hj).mono (Nat.le_succ m)
  have hel (w : ℂ) : (0 : ℂ) + K w - d.factor (0,1) w ^ m * K (w+d.τ) =
      wallSum d m u ss w := by
    obtain ⟨i,hi⟩ := patch_cover g.S w
    obtain ⟨j,hj⟩ := patch_cover g.S (d.shift (0,1) w)
    have ez := error_change hΩ b.1 b'.1 e hm h hs.1.nodup u hi hj
    rw [(error_zero_iff hm₁ hm).mp h₁ i j 0 w hi hj,
      (error_zero_iff hm₂ hm).mp h₂ i j 0 w hi hj, ← he _ _ hi, ← he _ _ hj,
      show d.shift (0,1) w = w + d.τ by simp [Data.shift]] at ez
    exact sub_eq_zero.mp ez.symm
  have hu : (u,K) = (0,0) :=
    (split_degree_periodic d μ m m hm le_rfl hs (fun _ ↦ 0) (by fun_prop)
      (fun _ ↦ rfl)).unique ⟨hK,hper,hel⟩
        ⟨differentiable_const _, fun _ ↦ rfl, fun w ↦ by
          change 0 + (0 : ℂ) - _ * 0 = wallSum d m 0 ss w
          rw [zero_wallSum]; ring⟩
  have hK0 : K = 0 := congrArg Prod.snd hu
  have hu0 : h' m - h m = 0 := congrArg Prod.fst hu
  refine ⟨?_,(sub_eq_zero.mp hu0).symm⟩
  intro i w hw k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hl | eq
  · exact e i w hw k hl
  subst k
  have h₀ := he i w hw
  rw [hK0, Pi.zero_apply, delta, eq_comm] at h₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (pow_ne_zero _ (conormal_ne g i hw)))

end Normalization

open Normalization in
theorem LocalStandard.unique {h h' : Walls d} {μ : ℝ} {B' : g.Chart → ChartMap}
    (b : LocalStandard g Ω h μ B) (hΩ : Normalized g Ω) (b' : LocalStandard g Ω h' μ B') :
    h = h' ∧ SameCharts g B B' := by
  have step (n : ℕ) : SameBelow B B' (n+1) ∧ ∀ l < n+1, h l = h' l := by
    induction n with
    | zero =>
      constructor
      · intro i w hw k hk
        obtain rfl : k = 0 := by omega
        rw [b.1.Z0 i hw, b'.1.Z0 i hw]
      · intro k hk
        obtain rfl : k = 0 := by omega
        funext x
        exact (Nat.not_lt_zero _ (by simpa using x.isLt : x.val < 0)).elim
    | succ n ih =>
      have e := unique_step hΩ b b' (Nat.succ_pos n) ih.1 ih.2
      refine ⟨e.1, fun l hl ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
      · exact ih.2 l lt
      · exact e.2
  refine ⟨funext fun l ↦ (step l).2 l (Nat.lt_succ_self _), fun i ↦ ⟨?_,?_⟩⟩
  · exact fun w hw l ↦ (step l).1 i w hw l (Nat.lt_succ_self _)
  · intro w hw l
    have e := (step l).1.fiber hΩ b.1 b'.1 i hw (l+1) (Nat.lt_succ_self _)
    simpa using e

theorem existsUnique_presents (hΩ : Normalized g Ω) (μ : ℝ) : ∃! h, Presents g Ω h μ := by
  obtain ⟨h,B,b⟩ := normalPresentation hΩ μ
  refine ⟨h,⟨B,b⟩,?_⟩
  rintro h' ⟨B',b'⟩
  exact (b'.unique hΩ b).1

theorem coverComparison (hΩ : Normalized g Ω) : CoverComparison g Ω :=
  ⟨cylinder_exists g.S, fun c _ _ ↦ ⟨fun _ ↦ ⟨local_to_global c, global_to_local⟩,
    fun _ _ h h' ↦ ((global_to_local h).unique hΩ (global_to_local h')).2⟩⟩

end EllipticNeighborhoods
