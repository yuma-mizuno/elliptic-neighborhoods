module

public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import EllipticNeighborhoods.Geometry.Neighborhood

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Topology Set TopologicalSpace

namespace Cylinder


variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

abbrev Total (f : X → Y) (p : E → Y) := {a : X × E // f a.1 = p a.2}

def π {f : X → Y} {p : E → Y} (a : Total f p) : X := a.val.1

theorem covering {f : X → Y} {p : E → Y} (hf : Continuous f) (hp : IsCoveringMap p) :
    IsCoveringMap (π : Total f p → X) := by
  intro x
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {f x})
  obtain ⟨hd, U, hx, ho, _, H, hh⟩ := hp (f x)
  let V := f ⁻¹' U
  have hv : IsOpen V := ho.preimage hf
  let W := (π : Total f p → X) ⁻¹' V
  have hπ : Continuous (π : Total f p → X) := continuous_subtypeVal.fst
  let a : W → p ⁻¹' U := fun w ↦ ⟨w.val.val.2, by
    change p _ ∈ U
    rw [← w.val.property]
    exact w.property⟩
  let b : V → U := fun v ↦ ⟨f v, v.property⟩
  have hb : Continuous b := by unfold b; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hi (t : U × ↥(p ⁻¹' {f x})) : t.1.val = p (H.symm t).val := by
    simpa using hh (H.symm t)
  refine ⟨hd, V, hx, hv, hv.preimage hπ, {
    toFun := fun w ↦ (⟨π w.val, w.property⟩, (H (a w)).2)
    invFun := fun t ↦ ⟨⟨(t.1.val, (H.symm (b t.1, t.2)).val), hi (b t.1, t.2)⟩, t.1.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ ↦ rfl⟩
  · intro w
    have e : b ⟨π w.val, w.property⟩ = (H (a w)).1 :=
      Subtype.ext (w.val.property.trans (hh (a w)).symm)
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (H.symm (b ⟨π w.val, w.property⟩, (H (a w)).2)).val = _
    rw [e, Prod.mk.eta, H.symm_apply_apply]
  · intro t
    refine Prod.ext rfl ?_
    change (H (H.symm (b t.1, t.2))).2 = t.2
    rw [H.apply_symm_apply]
  · exact ((hπ.comp continuous_subtypeVal).subtype_mk _).prodMk (H.continuous.comp ha).snd
  · fun_prop


theorem connected {p : E → X} [PathConnectedSpace X] (hp : IsCoveringMap p)
    (L : ℂ → E) (hL : Continuous L) (hf : ∀ a, p a = p (L 0) → ∃ z, L z = a) :
    PathConnectedSpace E := by
  have join (a : E) : Joined a (L 0) := by
    obtain ⟨γ⟩ := (pathConnectedSpace_iff X).mp inferInstance |>.2 (p a) (p (L 0))
    obtain ⟨Γ, hΓ, h0⟩ := hp.exists_path_lifts γ.toContinuousMap a γ.source
    obtain ⟨z, hz⟩ := hf (Γ 1) ((congrFun hΓ 1).trans γ.target)
    have hj : Joined a (Γ 1) := ⟨⟨Γ, h0, rfl⟩⟩
    rw [← hz] at hj
    exact hj.trans (((pathConnectedSpace_iff ℂ).mp inferInstance |>.2 z 0).map hL)
  exact (pathConnectedSpace_iff _).mpr ⟨⟨L 0⟩, fun a b ↦ (join a).trans (join b).symm⟩

variable (d : Data)

def height (z : ℂ) : ℂ := d.s z * kappa

theorem height_shift (l : ℤ × ℤ) (z : ℂ) :
    height d (d.shift l z) = height d z + l.2 * kappa := by
  have hs : d.s (d.shift l z) = d.s z + l.2 := by
    simp [Data.s, Data.shift, add_div, mul_div_cancel_right₀ _ d.hτ.ne']
  rw [height, hs, height]
  push_cast
  ring

theorem height_continuous : Continuous (height d) := by
  unfold height Data.s
  fun_prop

def phase : d.E → ℂ :=
  Quotient.lift (fun z ↦ Complex.exp (height d z)) (by
    intro z w he
    obtain ⟨l, rfl⟩ := d.exists_shift_of_proj_eq (z := z) (w := w) (Quotient.sound he)
    exact (Complex.exp_eq_exp_iff_exists_int.mpr ⟨l.2, height_shift d l z⟩).symm)

theorem phase_continuous : Continuous (phase d) := by
  apply continuous_quot_lift
  exact Complex.continuous_exp.comp (height_continuous d)

variable {d} (S : Surface d)

theorem extension : ∃ V : Opens S.M, PathConnectedSpace V ∧
    ∃ (ι : d.E → V) (f : V → {z : ℂ // z ≠ 0}), Continuous ι ∧ Continuous f ∧
      (∀ x, (ι x).val = S.ι x) ∧ ∀ z, (f (ι (d.proj z))).val = Complex.exp (height d z) := by
  let := ChartedSpace.locallyCompactSpace Plane S.M
  let := ChartedSpace.locallyPathConnectedSpace Plane S.M
  have hc : Continuous S.ι := S.ι.isEmbedding.continuous
  obtain ⟨K, hK, hr, _⟩ := exists_compact_between (isCompact_range hc) isOpen_univ
    (subset_univ _)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : d.E → K := fun x ↦ ⟨S.ι x, interior_subset (hr (mem_range_self x))⟩
  have he : IsClosedEmbedding e := (hc.subtype_mk _).isClosedEmbedding
    (fun _ _ h ↦ S.ι.isEmbedding.injective (congrArg Subtype.val h))
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension he (⟨phase d, phase_continuous d⟩ : C(d.E, ℂ))
  let G : interior K → ℂ := fun y ↦ F ⟨y.val, interior_subset y.property⟩
  have hG : Continuous G := by unfold G; fun_prop
  let U := Subtype.val '' {y : interior K | G y ≠ 0}
  have ho : IsOpen U := isOpen_interior.isOpenMap_subtypeVal _ (isOpen_ne_fun hG continuous_const)
  have hr' : range S.ι ⊆ U := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨S.ι x, hr (mem_range_self x)⟩, ?_, rfl⟩
    change F (e x) ≠ 0
    rw [show F (e x) = phase d x from DFunLike.congr_fun hF x]
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact Complex.exp_ne_zero _
  let V : Opens S.M := ⟨pathComponentIn U (S.ι (d.proj 0)), ho.pathComponentIn _⟩
  have hp : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_pathComponentIn (hr' (mem_range_self _)))
  have hrs : IsPathConnected (range S.ι) := by
    have hproj : Continuous d.proj := continuous_quotient_mk'
    have h := isPathConnected_range (hc.comp hproj)
    rwa [range_comp, show range d.proj = univ from range_eq_univ.mpr (Quotient.mk_surjective),
      image_univ] at h
  have hi : range S.ι ⊆ V := hrs.subset_pathComponentIn (mem_range_self _) hr'
  have hv : (V : Set S.M) ⊆ U := pathComponentIn_subset
  have hvi (v : V) : v.val ∈ interior K := by
    obtain ⟨y, _, ey⟩ := hv v.property
    exact ey ▸ y.property
  let r : V → interior K := fun v ↦ ⟨v.val, hvi v⟩
  have hne (v : V) : G (r v) ≠ 0 := by
    obtain ⟨y, hy, ey⟩ := hv v.property
    rw [show r v = y from Subtype.ext ey.symm]
    exact hy
  refine ⟨V, hp, fun x ↦ ⟨S.ι x, hi (mem_range_self x)⟩, fun v ↦ ⟨_, hne v⟩,
    hc.subtype_mk _, (hG.comp (show Continuous r by unfold r; fun_prop)).subtype_mk _, fun _ ↦ rfl, ?_⟩
  exact fun z ↦ DFunLike.congr_fun hF (d.proj z)



abbrev expMap (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨_, Complex.exp_ne_zero z⟩

def translate {f : X → {w : ℂ // w ≠ 0}} (a : ℤ)
    (y : Total f expMap) : Total f expMap :=
  ⟨(y.val.1, y.val.2 + a * kappa), y.property.trans (Subtype.ext
    (Complex.exp_eq_exp_iff_exists_int.mpr ⟨a, rfl⟩).symm)⟩

def deck (f : X → {w : ℂ // w ≠ 0}) : Total f expMap ≃ₜ Total f expMap where
  toFun := translate 1
  invFun := translate (-1)
  left_inv y := by ext <;> simp [translate]
  right_inv y := by ext <;> simp [translate]
  continuous_toFun := by unfold translate; fun_prop
  continuous_invFun := by unfold translate; fun_prop

theorem proj_height (z w : ℂ) :
    d.proj z = d.proj w ∧ height d z = height d w ↔ ∃ a : ℤ, w = z + a := by
  constructor
  · rintro ⟨hp, hh⟩
    obtain ⟨⟨a,b⟩, rfl⟩ := d.exists_shift_of_proj_eq hp
    rw [height_shift, eq_comm, add_eq_left] at hh
    have hk : kappa ≠ 0 := by unfold kappa; exact mul_ne_zero (by positivity) Complex.I_ne_zero
    have hb : b = 0 := by exact_mod_cast (mul_eq_zero.mp hh).resolve_right hk
    exact ⟨a, by simp [Data.shift, hb]⟩
  · rintro ⟨a, rfl⟩
    have he : z + a = d.shift (a, 0) z := by simp [Data.shift]
    rw [he, d.proj_shift, height_shift]
    simp

end Cylinder

open Cylinder in
theorem cylinder_exists {d : Data} (S : Surface d) : Nonempty (CylinderCover S) := by
  obtain ⟨V, hp, ι, f, hi, hf, he, hphase⟩ := extension S
  let L : ℂ → Total f expMap := fun z ↦
    ⟨(ι (d.proj z), height d z), Subtype.ext (hphase z)⟩
  have hL : Continuous L :=
    ((hi.comp (show Continuous d.proj from continuous_quotient_mk')).prodMk
      (height_continuous d)).subtype_mk _
  have over (z : ℂ) : (Cylinder.π (L z)).val = S.ι (d.proj z) := he _
  have full (y : Total f expMap) (hy : (Cylinder.π y).val ∈ range S.ι) :
      ∃ z, L z = y := by
    obtain ⟨x, hx⟩ := hy
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    have hx' : ι (d.proj z) = y.val.1 := Subtype.ext ((he _).trans hx)
    have h : Complex.exp y.val.2 = Complex.exp (height d z) :=
      (congrArg Subtype.val y.property.symm).trans
        ((congrArg (fun w ↦ (f w).val) hx'.symm).trans (hphase z))
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨d.shift (0,n) z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ι (d.proj _) = _
      rw [d.proj_shift, hx']
    · exact (height_shift _ _ _).trans hn.symm
  have cov : IsCoveringMap (Cylinder.π : Total f expMap → V) :=
    covering hf Complex.isCoveringMap_exp
  have : PathConnectedSpace (Total f expMap) := Cylinder.connected cov L hL (by
    intro a ha
    apply full
    rw [ha, over]
    exact mem_range_self _)
  refine ⟨⟨V, Total f expMap, Cylinder.π, cov, L, hL, over, ?_, full,
    Cylinder.deck f, fun _ ↦ rfl, ?_⟩⟩
  · intro z w
    rw [← proj_height (d := d)]
    constructor
    · intro h
      exact ⟨S.ι.isEmbedding.injective ((over z).symm.trans
        ((congrArg (fun y : Total f expMap ↦ (Cylinder.π y).val) h).trans (over w))),
        congrArg (fun y ↦ y.val.2) h⟩
    · rintro ⟨h, e⟩
      exact Subtype.ext (Prod.ext (congrArg ι h) e)
  · intro z
    have h : z + d.τ = d.shift (0,1) z := by simp [Data.shift]
    rw [h]
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg ι (d.proj_shift (0,1) z).symm
    · exact (height_shift d (0,1) z).symm

end EllipticNeighborhoods
