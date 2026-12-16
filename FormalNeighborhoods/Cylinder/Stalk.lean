module

public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic

/-! Families of germs along a map, locally represented by a single section. -/

@[expose] public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

/-- The ring of germs of the locally ringed space at the given point. -/
abbrev R (X : LocallyRingedSpace.{0}) (x : X) := X.presheaf.stalk x

/-- Families of stalk elements along a map to the locally ringed space. -/
abbrev Family (X : LocallyRingedSpace.{0}) {A : Type} (p : A → X) := ∀ t, R X (p t)

/-- A family of germs is locally represented by a single section near the given parameter. -/
def RegularAt (X : LocallyRingedSpace.{0}) {p : A → X} (s : Family X p) (a : A) : Prop :=
  ∃ (U : Opens X) (v : X.presheaf.obj (op U)),
    ∀ᶠ t in 𝓝 a, ∃ h : p t ∈ U, X.presheaf.germ U (p t) h v = s t

variable {p : A → X} {a : A} {s t : Family X p}

theorem RegularAt.congr (hs : RegularAt X s a) (e : ∀ᶠ x in 𝓝 a, s x = t x) :
    RegularAt X t a := by
  obtain ⟨U,v,hv⟩ := hs
  refine ⟨U,v,?_⟩
  filter_upwards [hv,e] with y hy ey
  rwa [← ey]

theorem RegularAt.eventually (hs : RegularAt X s a) : ∀ᶠ x in 𝓝 a, RegularAt X s x := by
  obtain ⟨U,v,hv⟩ := hs
  exact hv.eventually_nhds.mono (fun _ h ↦ ⟨U,v,h⟩)

theorem RegularAt.comp (hs : RegularAt X s a) {f : B → A} {b : B}
    (hf : Tendsto f (𝓝 b) (𝓝 a)) : RegularAt X (p := p ∘ f) (fun u ↦ s (f u)) b := by
  obtain ⟨U,v,hv⟩ := hs
  exact ⟨U,v,hf.eventually hv⟩

theorem RegularAt.eq (hs : RegularAt X s a) (ht : RegularAt X t a)
    (hp : ContinuousAt p a) (he : s a = t a) :
    ∀ᶠ x in 𝓝 a, s x = t x := by
  obtain ⟨U,u,hu⟩ := hs
  obtain ⟨V,v,hv⟩ := ht
  obtain ⟨ha,e⟩ := hu.self_of_nhds
  obtain ⟨hb,f⟩ := hv.self_of_nhds
  obtain ⟨W,hw,i,j,hij⟩ := X.presheaf.germ_eq _ ha hb u v (e.trans (he.trans f.symm))
  filter_upwards [hu,hv,hp (W.isOpen.mem_nhds hw)] with x hx hy hz
  obtain ⟨_,rfl'⟩ := hx
  obtain ⟨_,rfl''⟩ := hy
  rw [← rfl',← rfl'']
  exact (X.presheaf.germ_res_apply i (p x) hz u).symm.trans
    ((congrArg (X.presheaf.germ W (p x) hz) hij).trans (X.presheaf.germ_res_apply j (p x) hz v))

theorem exists_reg (hp : ContinuousAt p a) (v : R X (p a)) :
    ∃ s : Family X p, RegularAt X s a ∧ s a = v := by
  classical
  obtain ⟨U,hx,u,hu⟩ := X.presheaf.exists_germ_eq v
  refine ⟨fun y ↦ if h : p y ∈ U then X.presheaf.germ U _ h u else 0,
    ⟨U,u,?_⟩,by simpa only [hx,↓reduceDIte] using hu⟩
  filter_upwards [hp (U.isOpen.mem_nhds hx)] with y hy
  exact ⟨hy,by simp [show p y ∈ U from hy]⟩

theorem RegularAt.binary (hs : RegularAt X s a) (ht : RegularAt X t a)
    (op' : ∀ S : CommRingCat.{0}, S → S → S)
    (hop : ∀ {S T : CommRingCat.{0}} (f : S ⟶ T) (x y : S),
      f (op' S x y) = op' T (f x) (f y)) :
    RegularAt X (fun x ↦ op' _ (s x) (t x)) a := by
  obtain ⟨U,u,hu⟩ := hs
  obtain ⟨V,v,hv⟩ := ht
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  refine ⟨U ⊓ V,op' _ (X.presheaf.map i.op u) (X.presheaf.map j.op v),?_⟩
  filter_upwards [hu,hv] with x hx hy
  obtain ⟨ha,e⟩ := hx
  obtain ⟨hb,f⟩ := hy
  refine ⟨⟨ha,hb⟩,?_⟩
  erw [hop,X.presheaf.germ_res_apply i,X.presheaf.germ_res_apply j,e,f]

theorem RegularAt.add (hs : RegularAt X s a) (ht : RegularAt X t a) :
    RegularAt X (s+t) a := hs.binary ht (fun _ ↦ (·+·)) (fun f ↦ map_add f.hom)

theorem RegularAt.sub (hs : RegularAt X s a) (ht : RegularAt X t a) :
    RegularAt X (s-t) a := hs.binary ht (fun _ ↦ (·-·)) (fun f ↦ map_sub f.hom)

theorem RegularAt.mul (hs : RegularAt X s a) (ht : RegularAt X t a) :
    RegularAt X (s*t) a := hs.binary ht (fun _ ↦ (·*·)) (fun f ↦ map_mul f.hom)

theorem regular_zero : RegularAt X (0 : Family X p) a :=
  ⟨⊤,0,Eventually.of_forall fun _ ↦ ⟨trivial,map_zero _⟩⟩

theorem regular_one : RegularAt X (1 : Family X p) a :=
  ⟨⊤,1,Eventually.of_forall fun _ ↦ ⟨trivial,map_one _⟩⟩

theorem RegularAt.pow (hs : RegularAt X s a) (n : ℕ) : RegularAt X (s^n) a := by
  induction n with
  | zero => rw [pow_zero]; exact regular_one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

end FormalNeighborhoods.CylinderCover
