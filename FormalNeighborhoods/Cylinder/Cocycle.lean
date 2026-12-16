module

public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Complex.Cousin

/-! Splitting invertible transition functions by an additive Cousin problem. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology
variable {ι : Type*}


/-- A multiplicative cocycle of nowhere-zero holomorphic transition functions on an open cover. -/
structure Cocycle (ι : Type*) where
  U : ι → Set ℂ
  isOpen : ∀ i, IsOpen (U i)
  c : ι → ι → ℂ → ℂ
  hol : ∀ i j z, z ∈ U i → z ∈ U j → DifferentiableAt ℂ (c i j) z
  nz : ∀ i j z, z ∈ U i → z ∈ U j → c i j z ≠ 0
  comp : ∀ i j k z, z ∈ U i → z ∈ U j → z ∈ U k → c i j z * c j k z = c i k z

namespace Cocycle
variable (C : Cocycle ι)

/-- A compatible family of nowhere-zero holomorphic frame functions on the part of the cover lying
in `V`. -/
structure Frame (V : Set ℂ) where
  b : ι → ℂ → ℂ
  hol : ∀ i z, z ∈ V → z ∈ C.U i → DifferentiableAt ℂ (b i) z
  nz : ∀ i z, z ∈ V → z ∈ C.U i → b i z ≠ 0
  rel : ∀ i j z, z ∈ V → z ∈ C.U i → z ∈ C.U j → C.c i j z * b j z = b i z

/-- The cocycle admits a holomorphic frame over the given set. -/
def TrivialOn (V : Set ℂ) : Prop := Nonempty (C.Frame V)

theorem local_frame (i : ι) : C.TrivialOn (C.U i) :=
  ⟨⟨fun j ↦ C.c j i,fun j z h hi ↦ C.hol j i z hi h,
    fun j z h hi ↦ C.nz j i z hi h, fun j k z h hj hk ↦ C.comp j k i z hj hk h⟩⟩

variable {C} {V W : Set ℂ}

theorem TrivialOn.mono (h : C.TrivialOn V) (hs : W ⊆ V) : C.TrivialOn W := by
  obtain ⟨b⟩ := h
  exact ⟨⟨b.b, fun i z h ↦ b.hol i z (hs h),fun i z h ↦ b.nz i z (hs h),
    fun i j z h ↦ b.rel i j z (hs h)⟩⟩

theorem ratio (b : C.Frame V) (a : C.Frame W) (hv : IsOpen V) (hw : IsOpen W)
    (hcov : ∀ z ∈ V ∩ W, ∃ i, z ∈ C.U i) :
    ∃ r : ℂ → ℂ, DifferentiableOn ℂ r (V ∩ W) ∧ (∀ z ∈ V ∩ W, r z ≠ 0) ∧
      ∀ i z, z ∈ V ∩ W → z ∈ C.U i → r z * a.b i z = b.b i z := by
  classical
  let r (z : ℂ) := if h : ∃ i, z ∈ C.U i then b.b h.choose z / a.b h.choose z else 0
  have he (i : ι) (z : ℂ) (hz : z ∈ V ∩ W) (hi : z ∈ C.U i) :
      r z = b.b i z / a.b i z := by
    have h := hcov z hz
    dsimp only [r]
    simp only [h, ↓reduceDIte]
    rw [ ← b.rel _ i z hz.1 h.choose_spec hi, ← a.rel _ i z hz.2 h.choose_spec hi,
      mul_div_mul_left _ _ (C.nz _ i z h.choose_spec hi)]
  refine ⟨r,?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := hcov z hz
    apply DifferentiableAt.differentiableWithinAt
    apply ((b.hol i z hz.1 hi).div (a.hol i z hz.2 hi) (a.nz i z hz.2 hi)).congr_of_eventuallyEq
    filter_upwards [(hv.inter hw).mem_nhds hz,(C.isOpen i).mem_nhds hi] with y hy hyi
    exact he i y hy hyi
  · intro z hz
    obtain ⟨i,hi⟩ := hcov z hz
    rw [he i z hz hi]
    exact div_ne_zero (b.nz _ _ hz.1 hi) (a.nz _ _ hz.2 hi)
  · intro i z hz hi
    rw [he i z hz hi,div_mul_cancel₀ _ (a.nz i z hz.2 hi)]

theorem glue {α : Type*} {U : α → Set ℂ} (ho : ∀ i, IsOpen (U i))
    (b : ∀ i, C.Frame (U i)) (l : α → α → ℂ → ℂ)
    (hl : ∀ i j, DifferentiableOn ℂ (l i j) (U i ∩ U j))
    (hadd : ∀ i j k, ∀ z ∈ U i ∩ U j ∩ U k, l i j z + l j k z + l k i z = 0)
    (he : ∀ i j k z, z ∈ U i ∩ U j → z ∈ C.U k →
      Complex.exp (l i j z) * (b j).b k z = (b i).b k z) :
    C.TrivialOn (⋃ i, U i) := by
  classical
  obtain ⟨g,hg,hge⟩ := TauCeti.exists_differentiableOn_sub_eq_of_cocycle ho hl hadd
  let f (k : ι) (z : ℂ) := if h : ∃ i, z ∈ U i then
    Complex.exp (-g h.choose z) * (b h.choose).b k z else 0
  have hf i k z (hz : z ∈ U i) (hk : z ∈ C.U k) :
      f k z = Complex.exp (-g i z) * (b i).b k z := by
    have h : ∃ i, z ∈ U i := ⟨i,hz⟩
    dsimp only [f]
    simp only [h, ↓reduceDIte]
    rw [ ← he _ i k z ⟨h.choose_spec,hz⟩ hk,← hge _ _ z ⟨h.choose_spec,hz⟩,
      ← mul_assoc,← Complex.exp_add,sub_eq_add_neg,neg_add_cancel_left]
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro k z hz hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have e := ((hg i).differentiableAt ((ho i).mem_nhds hi)).neg.cexp
    apply (e.mul ((b i).hol k z hi hk)).congr_of_eventuallyEq
    filter_upwards [(ho i).mem_nhds hi,(C.isOpen k).mem_nhds hk] with y hy hyk
    exact hf i k y hy hyk
  · intro k z hz hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [hf i k z hi hk]
    exact mul_ne_zero (Complex.exp_ne_zero _) ((b i).nz _ _ hi hk)
  · intro j k z hz hj hk
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    rw [hf i k z hi hk,hf i j z hi hj,mul_left_comm,(b i).rel _ _ z hi hj hk]

end Cocycle
end FormalNeighborhoods.CylinderCover
