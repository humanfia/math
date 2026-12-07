import Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
open AlgebraicGeometry CategoryTheory IsLocalRing
universe u
noncomputable section
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M N : Type u} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] [IsCentralScalar R N]
attribute [local instance] localThickening
local notation "sR" => 𝟙 (Spec (CommRingCat.of R))
omit [IsLocalRing R] in
@[reassoc (attr := simp)]
theorem zeroSection_change (v : M →ₗ[R] N) :
    zeroSection sR ≫ change sR v = zeroSection sR := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, Spec.map_inj]
  exact CommRingCat.hom_ext (RingHom.ext fun z => by simp)
set_option backward.isDefEq.respectTransparency false in
/-- Smooth points lift along a surjection of the infinitesimal coefficients.
The local test scheme lands in one affine neighborhood of its closed point. -/
theorem lift_smooth {X : Over (Spec (.of R))} (hX : Smooth X.hom)
    (v : M →ₗ[R] N) (hv : Function.Surjective v) (a : thickening sR N ⟶ X) :
    ∃ b : thickening sR M ⟶ X, change sR v ≫ b = a := by
  let p := TrivSqZeroExt.map v
  have hp : Function.Surjective p := by
    rintro ⟨r, n⟩
    obtain ⟨m, hm⟩ := hv n
    exact ⟨⟨r, m⟩, TrivSqZeroExt.ext (by simp [p]) (by simp [p, hm])⟩
  have hn : IsNilpotent (RingHom.ker p.toRingHom) := by
    have hle : RingHom.ker p.toRingHom ≤ TrivSqZeroExt.kerIdeal R M := fun x hx =>
      show x.fst = 0 by simpa [p] using congrArg TrivSqZeroExt.fst (RingHom.mem_ker.mp hx)
    exact ⟨2, bot_unique ((pow_le_pow_left' hle 2).trans_eq (TrivSqZeroExt.kerIdeal_sq ..))⟩
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := a.left (closedPoint (TrivSqZeroExt R N))) (U := ⊤) (by simp)
  have hr : Set.range a.left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    exact (Scheme.preimage_eq_top_of_closedPoint_mem a.left hx).ge (show y ∈ ⊤ from trivial)
  let c := IsOpenImmersion.lift hU.fromSpec a.left hr
  have hc : c ≫ hU.fromSpec = a.left := IsOpenImmersion.lift_fac ..
  let t := Spec.preimage (hU.fromSpec ≫ X.hom)
  let := t.hom.toAlgebra
  have : Algebra.Smooth R Γ(X.left, U) := by
    change t.hom.Smooth
    apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    dsimp [t]
    rw [Spec.map_preimage]
    infer_instance
  have he : t ≫ Spec.preimage c = CommRingCat.ofHom (TrivSqZeroExt.inlHom R N) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, show Spec.map t = _ from Spec.map_preimage _,
      ← Category.assoc, hc, a.w]
    exact Category.comp_id _
  let g : Γ(X.left, U) →ₐ[R] TrivSqZeroExt R N :=
    { (Spec.preimage c).hom with commutes' := fun r => congr($(he) r) }
  let b := Algebra.FormallySmooth.liftOfSurjective g p hp hn
  let b' := Spec.map (CommRingCat.ofHom b.toRingHom) ≫ hU.fromSpec
  have hb : b' ≫ X.hom = (thickening sR M).hom := by
    change (Spec.map _ ≫ _) ≫ _ = Spec.map _ ≫ 𝟙 _
    rw [Category.assoc, ← Spec.map_preimage (hU.fromSpec ≫ X.hom), ← Spec.map_comp, Category.comp_id,
      Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext b.commutes)
  refine ⟨Over.homMk b' hb, Over.OverMorphism.ext ?_⟩
  change Spec.map (CommRingCat.ofHom p.toRingHom) ≫ Spec.map _ ≫ _ = _
  rw [← Spec.map_comp_assoc, ← hc, ← Spec.map_preimage c]
  congr 2
  exact CommRingCat.hom_ext (RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply g p hp hn))
omit [IsLocalRing R] in
private theorem change_local (v : M →ₗ[R] N) : IsLocalHom (TrivSqZeroExt.map v).toRingHom :=
  ⟨fun x hx => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    (by simpa using TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hx)⟩
/-- An injective change of coefficients detects equality of points. -/
theorem change_injective (v : M →ₗ[R] N) (hv : Function.Injective v) {X : Over (Spec (.of R))}
    {a b : thickening sR M ⟶ X} (h : change sR v ≫ a = change sR v ≫ b) : a = b := by
  let p := CommRingCat.ofHom (TrivSqZeroExt.map v).toRingHom
  have : IsLocalHom p.hom := change_local v
  apply Over.OverMorphism.ext
  apply maps_ext p p _ (congrArg (·.left) h) (congrArg (·.left) h)
  intro x y e _
  exact TrivSqZeroExt.ext (by simpa [p] using congrArg TrivSqZeroExt.fst e)
    (hv (by simpa [p] using congrArg TrivSqZeroExt.snd e))
/-- A point reducing to its constant part modulo v has all its coefficients
in the kernel of v. If that kernel is the image of i, divide them by i. -/
theorem factor_change (v : M →ₗ[R] N) (i : M →ₗ[R] M) (hi : Function.Injective i)
    (hex : ∀ m, v m = 0 → m ∈ Set.range i) {X : Over (Spec (.of R))}
    (a : thickening sR M ⟶ X) (ha : change sR v ≫ a = change sR (0 : M →ₗ[R] N) ≫ a) :
    ∃ b : thickening sR M ⟶ X, change sR i ≫ b = a := by
  let p := (TrivSqZeroExt.map i).toRingHom
  have hinj : Function.Injective p := fun x y h =>
    TrivSqZeroExt.ext (by simpa [p] using congrArg TrivSqZeroExt.fst h)
      (hi (by simpa [p] using congrArg TrivSqZeroExt.snd h))
  let x := a.left (closedPoint (TrivSqZeroExt R M))
  let g := Scheme.stalkClosedPointTo a.left
  have hg : Spec.map g ≫ X.left.fromSpecStalk x = a.left :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk a.left
  have he := congrArg (·.left) ha
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map v).toRingHom) ≫ a.left =
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (0 : M →ₗ[R] N)).toRingHom) ≫ a.left at he
  rw [← hg, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, cancel_mono, Spec.map_inj] at he
  have hr (z : X.left.presheaf.stalk x) : g z ∈ p.range := by
    have hz : v (g z).snd = 0 := by
      simpa using congrArg TrivSqZeroExt.snd (congr($(he) z))
    obtain ⟨m, hm⟩ := hex _ hz
    exact ⟨⟨(g z).fst, m⟩, TrivSqZeroExt.ext (TrivSqZeroExt.fst_map i ⟨_, m⟩)
      ((TrivSqZeroExt.snd_map i ⟨(g z).fst, m⟩).trans hm)⟩
  let e := RingEquiv.ofBijective p.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), p.rangeRestrict_surjective⟩
  let g' := e.symm.toRingHom.comp (g.hom.codRestrict p.range hr)
  have hpg : CommRingCat.ofHom g' ≫ CommRingCat.ofHom p = g :=
    CommRingCat.hom_ext (RingHom.ext fun r => congrArg Subtype.val (e.apply_symm_apply _))
  let b := Spec.map (CommRingCat.ofHom g') ≫ X.left.fromSpecStalk x
  have hb : Spec.map (CommRingCat.ofHom p) ≫ b = a.left := by
    dsimp only [b]
    rw [← Spec.map_comp_assoc, hpg, hg]
  have : IsLocalHom p := change_local i
  have hw : b ≫ X.hom = (thickening sR M).hom := by
    have he : Spec.map (CommRingCat.ofHom p) ≫ b ≫ X.hom =
        Spec.map (CommRingCat.ofHom p) ≫ (thickening sR M).hom := by
      rw [← Category.assoc, hb, a.w]
      exact (change sR i).w.symm
    exact maps_ext (CommRingCat.ofHom p) _ (fun _ _ h _ => hinj h) he he
  exact ⟨Over.homMk b hw, Over.OverMorphism.ext hb⟩
end
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion.Infinitesimal
