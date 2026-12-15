module

public import EllipticNeighborhoods.Geometry.ShrinkCompletion
public import EllipticNeighborhoods.Geometry.Uniqueness
public import EllipticNeighborhoods.Geometry.Neighborhood

/-! Invariance of the completed algebra, its filtration and harmonic coordinates under shrinking. -/

@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter Topology TopologicalSpace PowerSeries TauCeti.holomorphicStructureSheaf
open scoped Manifold

variable {d : Data} {r g : BoundaryGerm d} {Ω : Volume g.S} {Ω' : Volume r.S}

namespace Shrinking

variable (j : Shrinking r g) {p : Candidate g}

def candidate (p : Candidate g) : Candidate r where
  A := p.A
  φ W := (p.φ W).comp (j.equiv W).symm.toAlgHom

theorem filtered (W : Opens d.E) (m : ℕ) (F : Formal r.S W) :
    (∀ x : W, cut r.S x m (F.val x) = 0) ↔
      ∀ x : W, cut g.S x m (((j.equiv W).symm F).val x) = 0 := by
  constructor
  · intro h x
    exact (j.backward.cut_tower x m _).trans
      ((congrArg (j.backward.cutMap x m) (h x)).trans (map_zero _))
  · intro h x
    have e : cut r.S x m ((j.equiv W ((j.equiv W).symm F)).val x) = 0 :=
      (j.forward.cut_tower x m _).trans
        ((congrArg (j.forward.cutMap x m) (h x)).trans (map_zero _))
    rwa [AlgEquiv.apply_symm_apply] at e

theorem iso (hp : IsHarmonic g Ω p) (W : Opens d.E) : IsLocalIso r (j.candidate p) W where
  inj := (hp.iso W).inj.comp (j.equiv W).symm.injective
  image := by
    change Set.range (p.φ W ∘ (j.equiv W).symm) = {F | InKernel p.A F}
    rw [Set.range_comp, (j.equiv W).symm.surjective.range_eq, Set.image_univ, (hp.iso W).image]
  filtered m F := (j.filtered W m F).trans ((hp.iso W).filtered m _)
  boundary F z a h := by
    obtain ⟨f, _, hf⟩ := exists_toFilterGerm_eq _ a
    refine ((hp.iso W).boundary ((j.equiv W).symm F) z (j.backward.pull _ a)
      ((j.backward.cut_tower _ 1 _).trans (congrArg (j.backward.cutMap _ 1) h))).trans ?_
    rw [eval_eq_of_toFilterGerm_eq (j.backward.pull_rep _ (hf _ le_rfl)),
      eval_eq_of_toFilterGerm_eq (hf _ le_rfl)]
    exact congrArg f (j.backward.fixes _)

theorem represents (i : r.Chart) {W : Opens d.E}
    {h : Set.MapsTo d.proj (i.U : Set ℂ) (W : Set d.E)} {f : Plane → ℂ}
    {F : Formal g.S W} (hF : Represents (j.up i) h f F) :
    Represents i h f (j.equiv W F) := by
  intro z hz
  obtain ⟨a, ha, e⟩ := hF z hz
  refine ⟨j.forward.pull _ a, (j.forward.pull_rep _ ha).trans
    (Germ.coe_eq.mpr ((j.up_comp i _).fun_comp f)), ?_⟩
  exact (congrArg (j.forward.tower _) e).trans (j.forward.tower_of _ _)

theorem harmonic (hp : IsHarmonic g Ω p) : IsHarmonic r (j.volume Ω) (j.candidate p) where
  positive := hp.positive
  harmonic := hp.harmonic
  compatible U V h F := hp.compatible U V h ((j.equiv V).symm F)
  iso := j.iso hp
  form i := by
    obtain ⟨W,h,e,Z,T,u,hZ,hT,hu,hm,hf⟩ := hp.form (j.up i)
    refine ⟨W,h,e,_,_,_,j.represents i hZ,j.represents i hT,j.represents i hu,?_⟩
    have eφ (F : Formal g.S W) : (j.candidate p).φ W (j.equiv W F) = p.φ W F :=
      congrArg (p.φ W) ((j.equiv W).symm_apply_apply F)
    simp only [eφ, show (j.candidate p).A = p.A from rfl]
    exact ⟨fun z hz ↦ (hm z hz).trans (j.up_mark i hz),hf⟩

end Shrinking

theorem shrinkInvariant (j : Shrinking r g) : ShrinkInvariant r g j := by
  refine ⟨j.equiv,fun _ _ _ _ ↦ rfl,?_,fun Ω Ω' hΩ hΩ' ↦ ⟨j.presents_iff hΩ hΩ',?_⟩⟩
  · intro W F x m a f ha h
    exact ⟨j.forward.pull x a, j.forward.pull_rep x ha,
      (j.forward.cut_tower x m _).trans (congrArg (j.forward.cutMap x m) h)⟩
  · intro p p' hp hp'
    have h : IsHarmonic r Ω' (j.candidate p) := by
      rw [normalizedOmega_unique hΩ' (j.normalized hΩ)]
      exact j.harmonic hp
    rw [harmonic_unique hΩ' hp' h]
    refine ⟨rfl,fun W F ↦ ?_⟩
    exact congrArg (p.φ W) ((j.equiv W).symm_apply_apply F).symm

theorem neighborhoodComparison : NeighborhoodComparison :=
  ⟨fun _ S ↦ ⟨germComparison S,completionLimit S⟩,fun _ _ _ ↦ coverComparison,
    fun _ _ _ ↦ shrinkInvariant⟩

end EllipticNeighborhoods
