import Mathlib
namespace Submission.Lib.EtaleGroupPower
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
theorem hom_ext_of_square_zero_projections {R R₁ R₂ : CommRingCat.{u}}
    [Subsingleton (Spec R)] [Nonempty (Spec R₁)]
    (p : R ⟶ R₁) (q : R ⟶ R₂)
    (he : ∀ a b : R, p a = p b → q a = q b → a = b)
    {X : Scheme.{u}} {f g : Spec R ⟶ X}
    (hp : Spec.map p ≫ f = Spec.map p ≫ g) (hq : Spec.map q ≫ f = Spec.map q ≫ g) : f = g := by
  let z := (Spec.map p) (Classical.arbitrary (Spec R₁))
  have hz : f z = g z := congrArg (fun h : Spec R₁ ⟶ X ↦ h (Classical.arbitrary (Spec R₁))) hp
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := f z) (U := ⊤) (by simp)
  have hf : Set.range f ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim x z ▸ hx
  have hg : Set.range g ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim x z ▸ hz ▸ hx
  let a := IsOpenImmersion.lift hU.fromSpec f hf
  let b := IsOpenImmersion.lift hU.fromSpec g hg
  have ha : a ≫ hU.fromSpec = f := IsOpenImmersion.lift_fac ..
  have hb : b ≫ hU.fromSpec = g := IsOpenImmersion.lift_fac ..
  have eq_comp {T : CommRingCat.{u}} (h : R ⟶ T) (hh : Spec.map h ≫ f = Spec.map h ≫ g) :
      Spec.preimage a ≫ h = Spec.preimage b ≫ h := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    apply (cancel_mono hU.fromSpec).mp
    simpa only [Category.assoc, ha, hb] using hh
  have h : Spec.preimage a = Spec.preimage b := by
    ext t
    exact he _ _ (congrArg (fun e : Γ(X,U) ⟶ R₁ ↦ e t) (eq_comp p hp))
      (congrArg (fun e : Γ(X,U) ⟶ R₂ ↦ e t) (eq_comp q hq))
  have hab : a = b := by simpa using congrArg Spec.map h
  rw [← ha, ← hb, hab]
section Parameters
variable (k : Type u) [Field k]
variable (M N P : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    [AddCommGroup N] [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N]
    [AddCommGroup P] [Module k P] [Module kᵐᵒᵖ P] [IsCentralScalar k P]
/-- The first-order thickening of a field associated to a square-zero module. -/
noncomputable def infinitesimalTest : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom k M)))
/-- The underlying field point of the square-zero test scheme. -/
noncomputable def infinitesimalOrigin : 𝟙_ (Over (Spec (.of k))) ⟶ infinitesimalTest k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k M).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp]; exact Spec.map_id _)
variable {k M N P}
/-- Restriction along a linear change of square-zero parameters. -/
noncomputable def infinitesimalMap (f : M →ₗ[k] N) : infinitesimalTest k N ⟶ infinitesimalTest k M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext (TrivSqZeroExt.map_inl f)))
theorem infinitesimalOrigin_comp (f : M →ₗ[k] N) :
    infinitesimalOrigin k N ≫ infinitesimalMap f = infinitesimalOrigin k M := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ TrivSqZeroExt.fst_map f x)
private theorem infinitesimalMap_comp (f : M →ₗ[k] N) (g : N →ₗ[k] P) :
    infinitesimalMap g ≫ infinitesimalMap f = infinitesimalMap (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, TrivSqZeroExt.map_comp_map]
  rfl
private theorem infinitesimalMap_id : infinitesimalMap (LinearMap.id : M →ₗ[k] M) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.id : M →ₗ[k] M)).toRingHom) = 𝟙 _
  rw [TrivSqZeroExt.map_id]; exact Spec.map_id _
private theorem infinitesimalMap_zero : infinitesimalMap (0 : M →ₗ[k] N) =
    toUnit _ ≫ infinitesimalOrigin k M := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change TrivSqZeroExt.map (0 : M →ₗ[k] N) x = TrivSqZeroExt.inl x.fst
  exact TrivSqZeroExt.ext (by simp) (by simp)
theorem subsingleton_infinitesimalTest (k : Type u) [Field k] (M : Type u)
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Subsingleton ↥(infinitesimalTest k M).left := by
  let f := (TrivSqZeroExt.fstHom k k M).toRingHom
  have hs : Function.Surjective f := fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩
  have h : Function.Surjective (PrimeSpectrum.comap f) := by
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hs,
      PrimeSpectrum.zeroLocus_eq_univ_iff]
    intro x hx
    have hx' : x ∈ TrivSqZeroExt.kerIdeal k M := hx
    have hz := (TrivSqZeroExt.mem_kerIdeal_iff_inr k M x).mp hx'
    exact ⟨2, by rw [hz, pow_two, TrivSqZeroExt.inr_mul_inr]; exact Ideal.zero_mem _⟩
  exact Function.Surjective.subsingleton h
end Parameters
section GroupPoints
variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] {G : Over (Spec (.of k))} [MonObj G]
omit [MonObj G] in
private theorem tangent_pair_ext {x y : infinitesimalTest k (M × M) ⟶ G}
    (h₁ : infinitesimalMap (LinearMap.fst k M M) ≫ x = infinitesimalMap (LinearMap.fst k M M) ≫ y)
    (h₂ : infinitesimalMap (LinearMap.snd k M M) ≫ x = infinitesimalMap (LinearMap.snd k M M) ≫ y) : x = y := by
  have : Subsingleton ↥(Spec (.of (TrivSqZeroExt k (M × M)))) := subsingleton_infinitesimalTest k (M × M)
  apply Over.OverMorphism.ext
  apply hom_ext_of_square_zero_projections
    (CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.fst k M M)).toRingHom)
    (CommRingCat.ofHom (TrivSqZeroExt.map (LinearMap.snd k M M)).toRingHom) _
    (congrArg Over.Hom.left h₁) (congrArg Over.Hom.left h₂)
  intro a b e₁ e₂
  change TrivSqZeroExt.map _ a = TrivSqZeroExt.map _ b at e₁ e₂
  apply TrivSqZeroExt.ext
  · simpa using congrArg TrivSqZeroExt.fst e₁
  · exact Prod.ext (by simpa using congrArg TrivSqZeroExt.snd e₁)
      (by simpa using congrArg TrivSqZeroExt.snd e₂)
private theorem tangent_diagonal (x : infinitesimalTest k M ⟶ G)
    (hx : infinitesimalOrigin k M ≫ x = η[G]) :
    infinitesimalMap ((LinearMap.id : M →ₗ[k] M).prod LinearMap.id) ≫ x =
    (infinitesimalMap (LinearMap.inl k M M) ≫ x) * (infinitesimalMap (LinearMap.inr k M M) ≫ x) := by
  apply tangent_pair_ext <;>
    simp [comp_mul, ← Category.assoc, infinitesimalMap_comp, infinitesimalMap_zero,
      infinitesimalMap_id, Category.assoc (toUnit _), hx, ← Hom.one_def]
/-- On first-order group points specializing to the identity, multiplication by
n scales the square-zero parameter by n. -/
theorem infinitesimal_pow (x : infinitesimalTest k M ⟶ G)
    (hx : infinitesimalOrigin k M ≫ x = η[G]) (n : ℕ) :
    x ^ n = infinitesimalMap (n • (LinearMap.id : M →ₗ[k] M)) ≫ x := by
  induction n with
  | zero => simp [infinitesimalMap_zero, hx, Hom.one_def]
  | succ n ih =>
    let t := (n • (LinearMap.id : M →ₗ[k] M)).coprod LinearMap.id
    have heq := congrArg (fun z ↦ infinitesimalMap t ≫ z) (tangent_diagonal x hx)
    simp only [comp_mul, ← Category.assoc, infinitesimalMap_comp] at heq
    rw [pow_succ, ih]
    have ha : t.comp ((LinearMap.id : M →ₗ[k] M).prod LinearMap.id) = (n+1) • LinearMap.id := by
      apply LinearMap.ext
      intro v
      simp [t]
    rw [ha] at heq
    simpa [t, infinitesimalMap_id] using heq.symm
/-- Multiplication by an invertible integer permutes first-order points over the identity. -/
theorem bijective_infinitesimal_pow (n : ℕ) (hn : (n : k) ≠ 0) :
    Function.Bijective (fun x : {x : infinitesimalTest k M ⟶ G // infinitesimalOrigin k M ≫ x = η[G]} ↦
      (⟨x.val ^ n, by rw [comp_pow, x.property]; exact one_pow _⟩ :
        {x : infinitesimalTest k M ⟶ G // infinitesimalOrigin k M ≫ x = η[G]})) := by
  let m := n • (LinearMap.id : M →ₗ[k] M)
  let v := (n : k)⁻¹ • (LinearMap.id : M →ₗ[k] M)
  have e : m.comp v = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [m, v, smul_smul, ← Nat.cast_smul_eq_nsmul k, hn]
  have e' : v.comp m = LinearMap.id := by
    apply LinearMap.ext
    intro x
    simp [m, v, ← Nat.cast_smul_eq_nsmul k, smul_smul, hn]
  constructor
  · intro x y h
    apply Subtype.ext
    have h' := congrArg (fun z ↦ infinitesimalMap v ≫ z) (congrArg Subtype.val h)
    change infinitesimalMap v ≫ x.val ^ n = infinitesimalMap v ≫ y.val ^ n at h'
    rw [infinitesimal_pow _ x.property, infinitesimal_pow _ y.property,
      ← Category.assoc, ← Category.assoc, infinitesimalMap_comp] at h'
    change infinitesimalMap (v.comp m) ≫ x.val = infinitesimalMap (v.comp m) ≫ y.val at h'
    simpa only [e', infinitesimalMap_id, Category.id_comp] using h'
  · intro x
    let y := infinitesimalMap v ≫ x.val
    have hy : infinitesimalOrigin k M ≫ y = η[G] := by
      rw [← Category.assoc, infinitesimalOrigin_comp]; exact x.property
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change y ^ n = x.val
    rw [infinitesimal_pow y hy, show y = infinitesimalMap v ≫ x.val from rfl, ← Category.assoc,
      infinitesimalMap_comp, show m.comp v = LinearMap.id from e, infinitesimalMap_id, Category.id_comp]
end GroupPoints
end Submission.Lib.EtaleGroupPower
