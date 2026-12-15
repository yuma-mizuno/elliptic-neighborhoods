module

public import EllipticNeighborhoods.Geometry.Comparison

/-! The inverse limit of the sections of the finite quotient sheaves, on every open. -/
@[expose] public section
noncomputable section

namespace EllipticNeighborhoods

open Filter TopologicalSpace Opposite TauCeti.holomorphicStructureSheaf
open scoped Topology Manifold ContDiff

private theorem adic_family {R : Type} [CommRing R] (I : Ideal R)
    (a : ∀ n : ℕ, R ⧸ I ^ n)
    (ha : ∀ m n (h : m ≤ n), Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (a n) = a m) :
    ∃! F : AdicCompletion I R, ∀ n, AdicCompletion.evalₐ I n F = a n := by
  have he (n : ℕ) : (I ^ n • ⊤ : Ideal R) = I ^ n := by ext; simp
  let b := fun n ↦ Ideal.Quotient.factor (he n).ge (a n)
  let F : AdicCompletion I R := ⟨b, by
    intro m n h
    dsimp [b]
    rw [← ha m n h]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a n)
    rw [← hr]
    rfl⟩
  refine ⟨F, fun n ↦ ?_, fun G hG ↦ ?_⟩
  · rw [← AdicCompletion.factor_eval_eq_evalₐ I F (he n).le]
    change Ideal.Quotient.factor (he n).le (Ideal.Quotient.factor (he n).ge (a n)) = _
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a n)
    rw [← hr]
    rfl
  · apply Subtype.ext
    funext n
    change AdicCompletion.eval I R n G = b n
    rw [← AdicCompletion.factor_evalₐ_eq_eval I G (he n).ge, hG]

theorem factor_cut {R : Type} [CommRing R] (I : Ideal R) (F : AdicCompletion I R)
    {m n : ℕ} (h : m ≤ n) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h) (AdicCompletion.evalₐ I n F) =
      AdicCompletion.evalₐ I m F := by
  have he (k : ℕ) : (I ^ k • ⊤ : Ideal R) = I ^ k := by ext; simp
  rw [← AdicCompletion.factor_eval_eq_evalₐ I F (he n).le,
    ← AdicCompletion.factor_eval_eq_evalₐ I F (he m).le]
  simp only [AdicCompletion.eval_apply]
  rw [← F.property h]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (F.val n)
  rw [← hr]
  rfl

variable {d : Data} (S : Surface d)

theorem liftAt_iff_quotientSection {W : Opens d.E} (m : ℕ) (F : ∀ x : W, Tower S x) :
    (liftAt S m).sheafify.pred F ↔ QuotientSection S W m (fun x ↦ cut S x m (F x)) := by
  classical
  constructor
  · intro h x
    obtain ⟨V, hx, i, f, hf⟩ := h x
    obtain ⟨t, ht, et⟩ := S.ι.isEmbedding.isInducing.isOpen_iff.mp V.isOpen
    have mem (y : d.E) : S.ι y ∈ t ↔ y ∈ V := Set.ext_iff.mp et y
    obtain ⟨a, ha, _⟩ := hf ⟨x, hx⟩
    have reg : ∀ᶠ y in 𝓝 (S.ι x), ContMDiffAt 𝓘(ℂ, Plane) 𝓘(ℂ) ω f y :=
      exists_toFilterGerm_nhds_eq_iff.mp ⟨a, ha⟩
    obtain ⟨s, hs, ho, hx'⟩ := eventually_nhds_iff.mp reg
    let U : Opens S.M := ⟨s ∩ t, ho.inter ht⟩
    let b := ofContMDiff (I := 𝓘(ℂ, Plane)) (fun y : U ↦ f y)
      (fun y ↦ contMDiffAt_subtype_iff.2 (hs y y.property.1))
    refine ⟨U, ⟨hx', (mem x).mpr hx⟩, b, fun y hy ↦ ?_⟩
    obtain ⟨c, hc, ec⟩ := hf ⟨y, (mem y).mp hy.2⟩
    refine ec.trans (congrArg (Ideal.Quotient.mk _) ?_)
    apply toFilterGerm_nhds_injective (S.ι y)
    exact hc.trans (toFilterGerm_germ le_rfl hy b f fun z ↦ ofContMDiff_apply _ _ z).symm
  · intro h x
    obtain ⟨U, hx, f, hf⟩ := h x
    let V : Opens d.E := ⟨S.ι ⁻¹' U, U.isOpen.preimage S.ι.isEmbedding.continuous⟩
    let g : S.M → ℂ := fun y ↦ if hy : y ∈ U then
      toFun 𝓘(ℂ, Plane) S.M (op U) f ⟨y, hy⟩ else 0
    refine ⟨W ⊓ V, ⟨x.property, hx⟩, CategoryTheory.homOfLE (show W ⊓ V ≤ W from inf_le_left), g, fun y ↦ ?_⟩
    refine ⟨_, ?_, hf ⟨y, y.property.1⟩ y.property.2⟩
    exact toFilterGerm_germ (I := 𝓘(ℂ, Plane)) (U := U) (x := S.ι y) le_rfl y.property.2 f g fun z ↦ by simp [g, z.property]

theorem completionLimit : CompletionLimit S := by
  intro W
  refine ⟨fun F m ↦ (liftAt_iff_quotientSection S m F.val).mp (F.property m),
    fun F _ _ h x ↦ factor_cut _ (F.val x) h, ?_⟩
  intro a ha compat
  have h (x : W) := adic_family (boundaryIdeal S x) (fun n ↦ a n x)
    (fun m n h ↦ compat m n h x)
  choose F hF using fun x ↦ (h x).exists
  have mem : (completeLaw S).pred F := by
    intro m
    apply (liftAt_iff_quotientSection S m F).mpr
    have e : (fun x : W ↦ cut S x m (F x)) = a m := funext fun x ↦ hF x m
    rw [e]
    exact ha m
  refine ⟨⟨F, mem⟩, fun m x ↦ hF x m, fun G hG ↦ ?_⟩
  exact Subtype.ext (funext fun x ↦ (h x).unique (fun m ↦ hG m x) (hF x))

end EllipticNeighborhoods
