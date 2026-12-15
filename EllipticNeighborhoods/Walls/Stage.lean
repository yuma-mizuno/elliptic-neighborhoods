module

public import EllipticNeighborhoods.Walls.Correction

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

theorem degree_below (h : Walls d) (u : Fin (d.n * m) → ℂ) (l : ℕ) (hl : l < m) :
    h l = (h + degreeWalls d m u) l := by
  funext r
  simp [degreeWalls, hl.ne]

theorem correct (hΩ : Normalized g Ω) (b : Adapted g Ω B) (p : PeriodicBelow B (m+1))
    (hm : 0 < m) (hs : IsSlopeList d μ m ss) (hd : DeckBelow B h ss m) :
    ∃ (B' : g.Chart → ChartMap) (h' : Walls d),
      Adapted g Ω B' ∧ PeriodicBelow B' (m+1) ∧ DeckBelow B' h' ss (m+1) ∧
      (∀ i, EqBelow m (B' i).Z (B i).Z) ∧ ∀ l < m, h l = h' l := by
  obtain ⟨R,hr,hper,he⟩ := periodic_error hΩ b p hm hd
  obtain ⟨⟨u,K⟩,⟨hK,hKp,hsol⟩,_⟩ := split_degree_periodic d μ m m hm le_rfl hs R hr hper
  let Z := fun i ↦ (B i).Z
  let Z' := BaseLift.adjust g Z m (fun _ ↦ K)
  let B' := adapt g Ω Z'
  have p' : PeriodicBelow B' (m+1) := BaseLift.correct_periodic p hm hK hKp
  have b' : Adapted g Ω B' := BaseLift.adapted hΩ (Z := Z') p'
  have hbelow (i) : EqBelow m (B' i).Z (B i).Z := BaseLift.adjust_below g Z m (fun _ ↦ K) i
  have heq : SameBelow B B' m := fun i w _ l hl ↦ congrFun (hbelow i l hl).symm w
  have heK (i : g.Chart) (w : ℂ) (hw : w ∈ i.U) : delta B B' m i w = K w := by
    change (coeff m (Z i) w - coeff m (BaseLift.adjust g Z m (fun _ ↦ K) i) w) * _ = _
    rw [BaseLift.adjust_at, sub_sub_cancel, div_mul_cancel₀ _ (pow_ne_zero _ (conormal_ne g i hw))]
  refine ⟨B', h + degreeWalls d m u, b', p', ?_, hbelow, degree_below _ _⟩
  have hdd := hd.change hΩ b b' heq hm (standardStep_eqBelow_of_wall_eq hs hs
    (Nat.le_succ _) (Nat.le_succ _) (degree_below h u) base)
  apply (error_zero_iff hdd hm).mpr
  intro i j a w hi hj
  have e : K (d.shift (a,1) w) = K (w + d.τ) := by
    rw [show d.shift (a,1) w = w + d.τ + a by simp [Data.shift, add_right_comm w]]
    simpa using hKp.int_mul a (w + d.τ)
  rw [error_change hΩ b b' heq hm h hs.1.nodup u hi hj, heK _ _ hi, heK _ _ hj, e,
    ← he i j a w hi hj, sub_eq_zero]
  exact hsol w

/-- At stage m, both the walls and the coordinates have been fixed below m.
Any sufficiently large finite slope list can be used to check the deck law. -/
structure Stage (g : BoundaryGerm d) (Ω : Volume g.S) (μ : ℝ) (m : ℕ) where
  B : g.Chart → ChartMap
  h : Walls d
  pos : 0 < m
  adapted : Adapted g Ω B
  periodic : PeriodicBelow B m
  deck : ∀ {M ss}, IsSlopeList d μ M ss → m ≤ M+1 → DeckBelow B h ss m

namespace Stage

def start (hΩ : Normalized g Ω) (μ : ℝ) : Stage g Ω μ 1 where
  B := adapt g Ω (fun _ ↦ base)
  h := 0
  pos := Nat.one_pos
  adapted := (BaseLift.initial g.S).adapted hΩ
  periodic := BaseLift.initial _
  deck := fun _ _ ↦ initial ((BaseLift.initial g.S).adapted hΩ) _ _

theorem advance (hΩ : Normalized g Ω) (x : Stage g Ω μ m) :
    ∃ y : Stage g Ω μ (m+1), (∀ i, EqBelow m (y.B i).Z (x.B i).Z) ∧
      ∀ l < m, x.h l = y.h l := by
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ m
  obtain ⟨Z,hZ,he⟩ := BaseLift.lift_next x.periodic x.pos
  have b : Adapted g Ω (adapt g Ω Z) := hZ.adapted hΩ
  have e : SameBelow x.B (adapt g Ω Z) m := fun i w _ k hk ↦ congrFun (he i k hk).symm w
  have hd := (x.deck hs (Nat.le_succ _)).change hΩ x.adapted b e x.pos (EqBelow.refl _)
  obtain ⟨B',h',b',p',hd',e',eh⟩ := correct hΩ b hZ x.pos hs hd
  refine ⟨⟨B',h',Nat.succ_pos _,b',p',?_⟩,fun i ↦ (e' i).trans (he i),eh⟩
  intro M ss' hs' hm
  exact hd'.trunc hΩ b' (Nat.succ_pos m) hs hs' le_rfl hm (fun _ _ ↦ rfl)

end Stage

theorem stages_of_all_orders (hΩ : Normalized g Ω) (μ : ℝ) :
    ∃ B h, Adapted g Ω B ∧ (∀ m, PeriodicBelow B m) ∧
      ∀ {M ss}, IsSlopeList d μ M ss → DeckBelow B h ss (M+1) := by
  let A (n : ℕ) := Stage g Ω μ (n+1)
  let x : ∀ n, A n := Nat.rec (motive := A) (Stage.start hΩ μ)
    (fun _ y ↦ (Stage.advance hΩ y).choose)
  have he (n i) : EqBelow (n+1) ((x (n+1)).B i).Z ((x n).B i).Z :=
    (Stage.advance hΩ (x n)).choose_spec.1 i
  have hh (n l) (hl : l < n+1) : (x n).h l = (x (n+1)).h l :=
    (Stage.advance hΩ (x n)).choose_spec.2 l hl
  let Z := fun i ↦ assemble fun n ↦ ((x n).B i).Z
  let h : Walls d := fun l ↦ (x l).h l
  let B := adapt g Ω Z
  have hp (m : ℕ) : BaseLift g.S Z m := BaseLift.limit
    (fun n i ↦ ((x n).B i).Z) (fun n ↦ (x n).periodic) he m
  have b : Adapted g Ω B := (hp 1).adapted hΩ
  refine ⟨B,h,b,hp,?_⟩
  intro M ss hs
  have h₁ (i : g.Chart) : EqBelow (M+1) (Z i) ((x M).B i).Z :=
    (assemble_spec _ (fun n ↦ (he n i).mono (Nat.le_succ _)) _).trans (he M i)
  have h₂ : SameBelow (x M).B B (M+1) :=
    fun i w _ k hk ↦ congrFun (h₁ i k hk).symm w
  have h₃ (l : ℕ) (hl : l < M+1) : (x M).h l = h l := by
    have hle : l ≤ M := Nat.lt_succ_iff.mp hl
    clear hs h₁ h₂ hl
    induction M, hle using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hh n _ (Nat.lt_succ_of_le hn)).symm.trans ih
  exact ((x M).deck hs le_rfl).change hΩ (x M).adapted b h₂ (Nat.succ_pos M)
    (standardStep_eqBelow_of_wall_eq hs hs le_rfl le_rfl h₃ _)

theorem act_step_translate (B : ChartMap) (h : Walls d) (ss : List ℚ) (a : ℤ) :
    B.act (standardStep h ss (base + C (fun _ ↦ (a : ℂ)))) =
      B.act (standardStep h ss base) + C (fun _ ↦ (a : ℂ)) := by
  rw [standardStep_base_add, ChartMap.act,
    pull_scalar_add _ _ _ (entire_standardStep _ _ entire_base)]

theorem local_of_all_orders (hΩ : Normalized g Ω) (b : Adapted g Ω B)
    (p : ∀ m, PeriodicBelow B m)
    (hd : ∀ {M ss}, IsSlopeList d μ M ss → DeckBelow B h ss (M+1)) :
    LocalStandard g Ω h μ B := by
  refine ⟨b, fun M ↦ ?_⟩
  obtain ⟨ss,hs⟩ := exists_isSlopeList d μ M
  refine ⟨ss,hs,?_⟩
  have h₀ (i j : g.Chart) (a : ℤ) (w : ℂ) (hi : w ∈ i.U) (hj : d.shift (a,0) w ∈ j.U) :
      agreesThrough M w (alongTransition (change i j) (B j).Z)
        ((B i).act (base + C (fun _ ↦ (a : ℂ)))) ∧
      agreesThrough M w (alongTransition (change i j) (X * (B j).R)) ((B i).act X) := by
    have hj' : w + a ∈ j.U := by simpa [Data.shift] using hj
    rw [ChartMap.act_base_add, ChartMap.act_X]
    exact ⟨fun k hk ↦ (p (M+1)).glue i j a w hi hj' k (Nat.lt_succ_iff.mpr hk),
      fun k hk ↦ BaseLift.normal_glue hΩ b (p M) i j a hi hj' k (Nat.lt_succ_iff.mpr hk)⟩
  have h₁ (i j : g.Chart) (a : ℤ) (w : ℂ) (hi : w ∈ i.U) (hj : d.shift (a,1) w ∈ j.U) :
      agreesThrough M w (alongTransition (change i j) (B j).Z)
        ((B i).act (standardStep h ss (base + C (fun _ ↦ (a : ℂ))))) ∧
      agreesThrough M w (alongTransition (change i j) (X * (B j).R))
        ((B i).act (standardStep h ss X)) := by
    rw [act_step_translate]
    exact ⟨fun k hk ↦ hd hs i j a w hi hj k (Nat.lt_succ_iff.mpr hk),
      fun k hk ↦ b.standard_normal_glue hΩ h ss i j a hi hj (hd hs i j a) k (by omega)⟩
  exact fun i j a n ↦ iterate_coords_of_zero_one b h ss M h₀ h₁ n i j a

end Normalization

theorem normalPresentation (hΩ : Normalized g Ω) (μ : ℝ) : ∃ h, Presents g Ω h μ := by
  obtain ⟨B,h,b,p,hd⟩ := Normalization.stages_of_all_orders hΩ μ
  exact ⟨h,B,Normalization.local_of_all_orders hΩ b p hd⟩

end EllipticNeighborhoods
