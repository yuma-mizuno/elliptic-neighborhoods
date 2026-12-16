module

public import FormalNeighborhoods.Cylinder.Cocycle

/-!
# Frames on ordered covers

A cocycle already trivialized over an ordered open cover admits a global frame when the overlap
ratios have logarithms and the intersections have the required order pattern.
-/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology
variable {ι : Type*}

namespace Cocycle
variable {C : Cocycle ι}

/-- Every nowhere-zero holomorphic function on the set has a holomorphic logarithm there. -/
def HasLogs (V : Set ℂ) : Prop :=
  ∀ r : ℂ → ℂ, DifferentiableOn ℂ r V → (∀ z ∈ V, r z ≠ 0) →
    ∃ l : ℂ → ℂ, DifferentiableOn ℂ l V ∧ ∀ z ∈ V, Complex.exp (l z) = r z

theorem logs_of_convex {V : Set ℂ} (ho : IsOpen V) (hc : Convex ℝ V) : HasLogs V := by
  intro r hr hn
  obtain ⟨l,_,hl,he⟩ := hc.exists_continuousOn_differentiableOn_eqOn_exp_comp
    hr.continuousOn (hr.mono interior_subset) (by rintro ⟨z,hz,h⟩; exact hn z hz h)
  exact ⟨l,ho.interior_eq ▸ hl,fun _ hz ↦ he hz⟩

/-- The local frames of an ordered cover extend to a trivialization of their union under the
logarithm and overlap hypotheses. -/
theorem chain {α : Type*} [LinearOrder α] {U : α → Set ℂ} (ho : ∀ i, IsOpen (U i))
    (ht : ∀ i, C.TrivialOn (U i))
    (hcov : ∀ i z, z ∈ U i → ∃ k, z ∈ C.U k)
    (hlog : ∀ i j, i ≠ j → HasLogs (U i ∩ U j))
    (hchain : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, i = j ∨ j = k ∨ k = i) :
    C.TrivialOn (⋃ i, U i) := by
  classical
  let b (i : α) := Classical.choice (ht i)
  have ex (i j : α) : ∃ l : ℂ → ℂ, DifferentiableOn ℂ l (U i ∩ U j) ∧
      ∀ k z, z ∈ U i ∩ U j → z ∈ C.U k → Complex.exp (l z) * (b j).b k z = (b i).b k z := by
    by_cases h : i = j
    · subst j
      exact ⟨0,differentiableOn_const _,by simp⟩
    obtain ⟨r,hr,hn,he⟩ := ratio (b i) (b j) (ho i) (ho j) (fun z hz ↦ hcov i z hz.1)
    obtain ⟨l,hl,e⟩ := hlog i j h r hr hn
    exact ⟨l,hl,fun k z hz hk ↦ by rw [e z hz,he k z hz hk]⟩
  choose L hL he using ex
  let l (i j : α) := if i < j then L i j else if j < i then -L j i else 0
  have skew (i j : α) (z : ℂ) : l i j z + l j i z = 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [l,h,h.not_gt]
    · subst j; simp [l]
    · simp [l,h,h.not_gt]
  apply glue ho b l
  · intro i j
    unfold l
    split_ifs
    · exact hL _ _
    · rw [inter_comm]; exact (hL _ _).neg
    · exact differentiableOn_const _
  · intro i j k z hz
    rcases hchain i j k z hz with rfl|rfl|rfl
    · simpa [show l i i z = 0 by simp [l]] using skew i k z
    · simpa [show l j j z = 0 by simp [l]] using skew i j z
    · rw [skew]; simp [l]
  · intro i j k z hz hk
    rcases lt_trichotomy i j with h|rfl|h
    · simpa only [l,h,↓reduceIte] using he i j k z hz hk
    · simp [l]
    · rw [show l i j z = -L j i z by simp [l,h,h.not_gt],Complex.exp_neg,
        ← he j i k z ⟨hz.2,hz.1⟩ hk,inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

end Cocycle
end FormalNeighborhoods.CylinderCover
