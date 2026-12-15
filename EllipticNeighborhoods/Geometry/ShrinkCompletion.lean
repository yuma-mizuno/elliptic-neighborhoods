module

public import EllipticNeighborhoods.Geometry.ShrinkMap
public import EllipticNeighborhoods.Geometry.Limit

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open TauCeti.holomorphicStructureSheaf Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

variable {d : Data} {S T U : Surface d}

/-- A holomorphic map defined near the marked curve, over its identity. -/
structure BoundaryMap (S T : Surface d) where
  f : S.M → T.M
  fixes : ∀ x, f (S.ι x) = T.ι x
  analytic : ∀ x, ∀ᶠ y in 𝓝 (S.ι x), ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ, Plane) ω f y

namespace BoundaryMap

variable (b : BoundaryMap S T) (x : d.E)

theorem tends : Tendsto b.f (𝓝 (S.ι x)) (𝓝 (T.ι x)) :=
  (b.fixes x) ▸ (b.analytic x).self_of_nhds.continuousAt.tendsto

theorem exists_pull (a : Stalk T x) :
    ∃ c : Stalk S x, underlying S x c = (underlying T x a).compTendsto b.f (b.tends x) := by
  obtain ⟨f, hf, he⟩ := exists_toFilterGerm_eq _ a
  unfold underlying
  rw [he _ le_rfl]
  apply (exists_toFilterGerm_nhds_eq_iff (f := f ∘ b.f)).mpr
  filter_upwards [b.analytic x, (b.tends x).eventually hf] with y hy hfy
  exact hfy.comp y hy

def pull (x : d.E) : Stalk T x →+* Stalk S x where
  toFun a := (b.exists_pull x a).choose
  map_zero' := by
    apply toFilterGerm_nhds_injective
    change underlying S x _ = underlying S x _
    rw [(b.exists_pull x 0).choose_spec, map_zero, map_zero]
    rfl
  map_one' := by
    apply toFilterGerm_nhds_injective
    change underlying S x _ = underlying S x _
    rw [(b.exists_pull x 1).choose_spec, map_one, map_one]
    rfl
  map_add' a c := by
    apply toFilterGerm_nhds_injective
    change underlying S x _ = underlying S x _
    rw [(b.exists_pull x _).choose_spec, map_add, map_add,
      (b.exists_pull x a).choose_spec, (b.exists_pull x c).choose_spec]
    obtain ⟨f, _, hf⟩ := exists_toFilterGerm_eq _ a
    obtain ⟨g, _, hg⟩ := exists_toFilterGerm_eq _ c
    unfold underlying
    rw [hf _ le_rfl, hg _ le_rfl]
    rfl
  map_mul' a c := by
    apply toFilterGerm_nhds_injective
    change underlying S x _ = underlying S x _
    rw [(b.exists_pull x _).choose_spec, map_mul, map_mul,
      (b.exists_pull x a).choose_spec, (b.exists_pull x c).choose_spec]
    obtain ⟨f, _, hf⟩ := exists_toFilterGerm_eq _ a
    obtain ⟨g, _, hg⟩ := exists_toFilterGerm_eq _ c
    unfold underlying
    rw [hf _ le_rfl, hg _ le_rfl]
    rfl

theorem pull_rep {a : Stalk T x} {f : T.M → ℂ}
    (h : underlying T x a = (f : Germ (𝓝 (T.ι x)) ℂ)) :
    underlying S x (b.pull x a) = ((f ∘ b.f) : Germ (𝓝 (S.ι x)) ℂ) := by
  rw [show underlying S x (b.pull x a) = _ from (b.exists_pull x a).choose_spec, h]
  rfl

theorem ideal : boundaryIdeal T x ≤ (boundaryIdeal S x).comap (b.pull x) := by
  intro a ha
  change stalkPrecomp _ _ T.ι T.ι.contMDiff x a = 0 at ha
  change stalkPrecomp _ _ S.ι S.ι.contMDiff x (b.pull x a) = 0
  apply toFilterGerm_nhds_injective
  obtain ⟨f, _, hf⟩ := exists_toFilterGerm_eq _ a
  have h := congrArg (toFilterGerm 𝓘(ℂ) d.E x (𝓝 x) le_rfl) ha
  rw [toFilterGerm_stalkPrecomp, hf _ le_rfl, map_zero] at h
  rw [toFilterGerm_stalkPrecomp, map_zero, ← h]
  change (underlying S x (b.pull x a)).compTendsto _ _ = _
  rw [b.pull_rep x (hf _ le_rfl)]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun y ↦ congrArg f (b.fixes y))

def cutMap (m : ℕ) :
    Stalk T x ⧸ boundaryIdeal T x ^ m →+* Stalk S x ⧸ boundaryIdeal S x ^ m :=
  Ideal.quotientMap _ (b.pull x) (by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (b.ideal x)) _)

theorem tower_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (boundaryIdeal S x) h).comp
      ((b.cutMap x n).comp (cut T x n).toRingHom) = (b.cutMap x m).comp (cut T x m).toRingHom := by
    apply RingHom.ext
    intro F
    change Ideal.Quotient.factorPow _ h (b.cutMap x n (cut T x n F)) = b.cutMap x m (cut T x m F)
    unfold cut
    rw [← factor_cut _ F h]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (boundaryIdeal T x) n F)
    rw [← ha]
    rfl

def tower : Tower T x →+* Tower S x :=
  AdicCompletion.liftRingHom _ (fun n ↦ (b.cutMap x n).comp (cut T x n).toRingHom)
    (b.tower_compat x)

theorem cut_tower (m : ℕ) (F : Tower T x) :
    cut S x m (b.tower x F) = b.cutMap x m (cut T x m F) :=
  AdicCompletion.evalₐ_liftRingHom _ _ (b.tower_compat x) _ _

theorem tower_of (a : Stalk T x) :
    b.tower x (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ (b.pull x a) := by
  apply AdicCompletion.ext_evalₐ
  intro m
  rw [← cut, b.cut_tower, cut, cut, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  rfl

theorem tower_alg (c : ℂ) : b.tower x (algebraMap ℂ _ c) = algebraMap ℂ _ c := by
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, b.tower_of]
  congr 1
  apply toFilterGerm_nhds_injective
  exact (b.pull_rep x (f := fun _ ↦ c) (toFilterGerm_algebraMap_stalk le_rfl c)).trans
    (toFilterGerm_algebraMap_stalk le_rfl c).symm

def sectionsMap (W : Opens d.E) : Formal T W →ₐ[ℂ] Formal S W where
  toFun F := ⟨fun x ↦ b.tower x (F.val x), by
    intro m x
    obtain ⟨V, hx, i, f, hf⟩ := F.property m x
    refine ⟨V, hx, i, f ∘ b.f, fun y ↦ ?_⟩
    obtain ⟨a, ha, he⟩ := hf y
    refine ⟨b.pull y a, b.pull_rep y ha, ?_⟩
    change cut S y m (b.tower y (F.val ⟨y.val, i.le y.property⟩)) = _
    exact (b.cut_tower y m _).trans (congrArg (b.cutMap y m) he)⟩
  map_zero' := Subtype.ext (funext fun x ↦ map_zero (b.tower x))
  map_one' := Subtype.ext (funext fun x ↦ map_one (b.tower x))
  map_add' F G := Subtype.ext (funext fun x ↦ map_add (b.tower x) (F.val x) (G.val x))
  map_mul' F G := Subtype.ext (funext fun x ↦ map_mul (b.tower x) (F.val x) (G.val x))
  commutes' c := Subtype.ext (funext fun x ↦ b.tower_alg x c)

theorem retract (a : BoundaryMap T S)
    (h : ∀ x, a.f ∘ b.f =ᶠ[𝓝 (S.ι x)] id) (W : Opens d.E) (F : Formal S W) :
    b.sectionsMap W (a.sectionsMap W F) = F := by
  apply formal_ext_cut
  intro x m
  change cut S x m (b.tower x (a.tower x (F.val x))) = _
  rw [b.cut_tower, a.cut_tower]
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (cut S x m (F.val x))
  rw [← hc]
  change Ideal.Quotient.mk _ (b.pull x (a.pull x c)) = _
  congr 1
  apply toFilterGerm_nhds_injective
  obtain ⟨f, _, hf⟩ := exists_toFilterGerm_eq _ c
  exact (b.pull_rep x (a.pull_rep x (hf _ le_rfl))).trans
    ((Germ.coe_eq.mpr ((h x).fun_comp f)).trans (hf _ le_rfl).symm)

end BoundaryMap

namespace Shrinking

variable {r g : BoundaryGerm d} (j : Shrinking r g)

def forward : BoundaryMap r.S g.S :=
  ⟨j.j, j.fixes, fun _ ↦ Eventually.of_forall j.analytic⟩

def backward : BoundaryMap g.S r.S :=
  ⟨j.e.symm, j.inv_fixes, fun x ↦ by
    filter_upwards [j.e.open_target.mem_nhds (j.tgt x)] with y hy
    exact j.inv_analytic.contMDiffAt (j.e.open_target.mem_nhds hy)⟩

def equiv (W : Opens d.E) : Formal g.S W ≃ₐ[ℂ] Formal r.S W :=
  AlgEquiv.ofAlgHom (j.forward.sectionsMap W) (j.backward.sectionsMap W)
    (AlgHom.ext (j.forward.retract j.backward
      (fun x ↦ j.e.eventually_left_inverse (j.src x)) W))
    (AlgHom.ext (j.backward.retract j.forward
      (fun x ↦ j.e.eventually_right_inverse (j.tgt x)) W))

end Shrinking

end EllipticNeighborhoods
