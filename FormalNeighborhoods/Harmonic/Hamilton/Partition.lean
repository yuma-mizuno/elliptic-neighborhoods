module

public import FormalNeighborhoods.Harmonic.Hamilton.SingleWall
import Mathlib.NumberTheory.Real.Irrational

/-! Partition a period between successive rational wall centers. -/

@[expose] public section
noncomputable section

namespace FormalNeighborhoods

open PowerSeries Filter Set MeasureTheory
open scoped Topology ContDiff

variable {d : Data} {m : ℕ} {a b : ℝ}

/-- A rational slope with an integral mode at some positive transverse degree through `m`. -/
def Visible (m : ℕ) (q : ℚ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ ∃ p : ℤ, q * j = (p : ℚ)

/-- An interval with irrational endpoints and the ordered list of exactly the visible slopes whose
centers lie in its interior. -/
structure WallInterval (d : Data) (m : ℕ) (a b : ℝ) (ss : List ℚ) : Prop where
  lt : a < b
  left : Irrational a
  right : Irrational b
  sorted : ss.Pairwise (· < ·)
  mem : ∀ q : ℚ, q ∈ ss ↔ wallCenter d q ∈ Icc a b ∧ Visible m q

theorem wallCenter_ne {r : ℝ} (hr : Irrational r) (d : Data) (q : ℚ) : wallCenter d q ≠ r := by
  simpa [wallCenter] using (hr.ne_rat (-q / d.n)).symm

theorem wallCenter_lt {q r : ℚ} (h : q < r) : wallCenter d r < wallCenter d q := by
  have hn := d.hn
  exact div_lt_div_of_pos_right (neg_lt_neg (by exact_mod_cast h)) (by positivity)

theorem wallCenter_mode {j : ℕ} (hj : 0 < j) {p : ℤ} {q : ℚ} (he : q * j = (p : ℚ)) :
    wallCenter d q = -(p : ℝ) / (d.n * j) := by
  have hp : (q : ℝ) * j = (p : ℝ) := by exact_mod_cast he
  have hn := d.hn
  unfold wallCenter
  rw [← hp]
  field_simp

theorem WallInterval.of_slopes (hs : Irrational b) {ss : List ℚ}
    (hss : IsSlopeList d (-b*d.n) m ss) : WallInterval d m (b-1) b ss := by
  refine ⟨by linarith, by simpa using hs.sub_natCast 1, hs, hss.1,fun q ↦ ?_⟩
  have hn : 0 < (d.n : ℝ) := by exact_mod_cast d.hn
  rw [hss.2,mem_Icc]
  have en := wallCenter_ne hs d q
  unfold wallCenter at *
  have hne : (q : ℝ) ≠ -b*d.n := by
    intro e
    apply en
    rw [e,neg_mul,neg_neg,mul_div_cancel_right₀ _ hn.ne']
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  change _ ↔ _ ∧ Visible m q
  exact ⟨fun h ↦ ⟨⟨by linarith [h.2.1],by linarith [h.1]⟩,h.2.2⟩,
    fun h ↦ ⟨lt_of_le_of_ne (by linarith [h.1.2]) hne.symm, by linarith [h.1.1],h.2⟩⟩

theorem WallInterval.interior {ss : List ℚ} (h : WallInterval d m a b ss) {q : ℚ}
    (hq : q ∈ ss) : a < wallCenter d q ∧ wallCenter d q < b :=
  ⟨lt_of_le_of_ne ((h.mem q).mp hq).1.1 (wallCenter_ne h.left d q).symm,
    lt_of_le_of_ne ((h.mem q).mp hq).1.2 (wallCenter_ne h.right d q)⟩

theorem WallInterval.split {q : ℚ} {ss : List ℚ} (h : WallInterval d m a b (q :: ss)) :
    ∃ c : ℝ, WallInterval d m a c ss ∧ WallInterval d m c b [q] := by
  obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp h.sorted
  obtain ⟨hqa,hqb⟩ := h.interior List.mem_cons_self
  have cut : ∃ c : ℝ, Irrational c ∧ a < c ∧ c < wallCenter d q ∧
      ∀ r ∈ ss, wallCenter d r < c := by
    cases ss with
    | nil =>
      obtain ⟨c,hc,ha,hq⟩ := exists_irrational_btwn hqa
      exact ⟨c,hc,ha,hq,by simp⟩
    | cons r rs =>
      obtain ⟨c,hc,hr,hq⟩ := exists_irrational_btwn
        (wallCenter_lt (d := d) (lt r List.mem_cons_self))
      have ha := (h.interior (List.mem_cons_of_mem q List.mem_cons_self)).1
      refine ⟨c,hc,ha.trans hr,hq,fun k hk ↦ ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hr
      · exact (wallCenter_lt ((List.pairwise_cons.mp sorted).1 k hk)).trans hr
  obtain ⟨c,hc,ha,hq,hr⟩ := cut
  refine ⟨c,⟨ha,h.left,hc,sorted,?_⟩,⟨hq.trans hqb,hc,h.right,by simp,?_⟩⟩
  · intro r
    constructor
    · intro e
      have he := (h.mem r).mp (List.mem_cons_of_mem _ e)
      exact ⟨⟨he.1.1,(hr r e).le⟩,he.2⟩
    · rintro ⟨⟨e,f⟩,v⟩
      have hh := (h.mem r).mpr ⟨⟨e,f.trans (hq.trans hqb).le⟩,v⟩
      exact (List.mem_cons.mp hh).resolve_left fun he ↦ hq.not_ge (he ▸ f)
  · intro r
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨hq.le,hqb.le⟩,((h.mem r).mp List.mem_cons_self).2⟩
    · rintro ⟨⟨e,f⟩,v⟩
      have hh := (h.mem r).mpr ⟨⟨ha.le.trans e,f⟩,v⟩
      exact (List.mem_cons.mp hh).resolve_right fun he ↦ (hr r he).not_ge e

/-- The integral Fourier index of a slope in the chosen degree, if that index exists. -/
def slopeIndex (q : ℚ) (j : ℕ) : Option ℤ :=
  if (⌊q * j⌋ : ℚ) = q * j then some ⌊q * j⌋ else none

theorem WallInterval.mode_mem {ss : List ℚ} (h : WallInterval d m a b ss)
    {j : ℕ} (hj : 0 < j) (hjm : j ≤ m) {p : ℤ}
    (hp : -(p : ℝ) / (d.n * j) ∈ uIcc a b) :
    ∃ q ∈ ss, slopeIndex q j = some p := by
  let q : ℚ := p / (j : ℚ)
  have he : q * j = (p : ℚ) := div_mul_cancel₀ _ (by positivity)
  rw [uIcc_of_le h.lt.le, ← wallCenter_mode hj he] at hp
  exact ⟨q,(h.mem q).mpr ⟨hp,j,hj,hjm,p,he⟩,by simp [slopeIndex,he]⟩

theorem singleWall_coeff (h : Walls d) (q : ℚ) (t s : ℝ) (hj : 0 < m) (z : ℂ) :
    coeff m ((singleWall h q t).field s) z =
      singleCenterProfile d h m (slopeIndex q m) t s z := by
  change coeff m (scaledWall h q (fun k ↦ wallWeight d q t k s)).val z = _
  rw [coeff_scaledWall, wall, coeff_mk, slopeIndex]
  dsimp only
  split_ifs with he he' he'
  · rw [singleCenterProfile,mode_logVertical_eq,wallWeight,wallWidth,
      wallCenter_mode hj he.2.symm,neg_div,sub_neg_eq_add,modeAmplitude]
    dsimp only
    push_cast
    ring_nf
  · exact False.elim (he' he.2)
  · exact False.elim (he ⟨hj,he'⟩)
  · simp [singleCenterProfile]

end FormalNeighborhoods
