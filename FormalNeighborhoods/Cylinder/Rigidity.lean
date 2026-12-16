module

public import FormalNeighborhoods.Cylinder.Decompose

/-!
# Rigidity of local evaluation homomorphisms

The stalk rings of a smooth thickening are Noetherian. In these local rings a local homomorphism
out of an ambient holomorphic germ ring is determined by the coordinate images and its action on
the scalars.
-/

public section
noncomputable section
namespace FormalNeighborhoods.CylinderCover
open Set Filter Topology TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
variable {X Y Z : LocallyRingedSpace.{0}} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
open TauCeti
open scoped Manifold ContDiff


variable {D E F : Diagram} {i j k : ℕ}
open LocallyRingedSpace holomorphicStructureSheaf Function.Periodic
variable {d : Data}

variable {z t : ℂ} {m : ℕ} {x : stage D 0}

theorem noeth (hD : IsSmoothFormalSurface D) (x : stage D 0) (m : ℕ) :
    IsNoetherianRing (Fiber D x m) := by
  obtain ⟨_,⟨M⟩⟩ := Model.exists_model hD x
  exact isNoetherianRing_of_surjective _ _ (M.proj m) (M.surj m)

/-- Homomorphisms to a Noetherian local ring agree if they agree on the constants and the two
coordinate germs and satisfy the stated locality hypothesis. -/
theorem rigidity {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    {f g : O z →+* S} (hl : IsLocalHom f)
    (hc : ∀ c : ℂ, f (algebraMap ℂ (O z) c) = g (algebraMap ℂ (O z) c))
    (hh : f (horizontal z) = g (horizontal z))
    (hv : f (transverse z) = g (transverse z)) : f = g := by
  let I := IsLocalRing.maximalIdeal S
  have hm (a : O z) (ha : ev z a = 0) : f a ∈ I := by
    change ¬ IsUnit (f a)
    rw [isUnit_map_iff]
    exact fun h ↦ (isUnit_stalk_iff 𝓘(ℂ, Plane) Plane _).mp h ha
  have hx := hm (horizontal z - algebraMap ℂ (O z) z) (by rw [map_sub,ev_horiz,ev_const,sub_self])
  have hy := hm (transverse z) (ev_vert z)
  have he (n : ℕ) (a : O z) : f a - g a ∈ I ^ n := by
    induction n generalizing a with
    | zero => simp
    | succ n ih =>
      obtain ⟨b,c,e⟩ := decompose a
      rw [show f a - g a = f (horizontal z - algebraMap ℂ (O z) z) * (f b - g b) +
          f (transverse z) * (f c - g c) by
        conv_lhs => rw [e]
        simp only [map_add,map_sub,map_mul,hc,hh,hv]
        ring,pow_succ']
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hx (ih b)) (Ideal.mul_mem_mul hy (ih c))
  apply RingHom.ext
  intro a
  have h : f a - g a ∈ ⨅ n, I^n := Ideal.mem_iInf.mpr fun n ↦ he n a
  rw [I.iInf_pow_eq_bot_of_isLocalRing (Ideal.IsMaximal.ne_top inferInstance),Ideal.mem_bot,
    sub_eq_zero] at h
  exact h

theorem proj_ev (e : Quotient.elliptic d ≅ D.obj 0) {w : ℂ}
    (M : MarkedModel D (base e w) t) (a : O t) :
    value e w (M.proj 0 a) = ev t a := by
  have hn : ¬ IsUnit (a - algebraMap ℂ (O t) (ev t a)) := by
    intro h
    apply (isUnit_stalk_iff 𝓘(ℂ, Plane) Plane _).mp h
    change ev t _ = _
    rw [map_sub,ev_const,sub_self]
  have := IsLocalHom.of_surjective _ (M.surj 0)
  rw [← isUnit_map_iff (M.proj 0),value_unit e,map_sub,M.const,map_sub,value_const,
    not_not,sub_eq_zero] at hn
  exact hn

end FormalNeighborhoods.CylinderCover
