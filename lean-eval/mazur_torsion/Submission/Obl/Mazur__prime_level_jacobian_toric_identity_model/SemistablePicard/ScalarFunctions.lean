import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GlobalFunctions
import Mathlib.AlgebraicGeometry.Artinian
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__abelian_hom_connected_finite_factor
noncomputable section
universe u
private theorem field_of_integral_connected {k A : Type u} [Field k] [CommRing A] [Nontrivial A]
    [IsReduced A] [Algebra k A] [Algebra.IsIntegral k A] [PreconnectedSpace (PrimeSpectrum A)]
    (e : A →ₐ[k] k) : Function.Surjective (algebraMap k A) := by
  intro a
  let B := Algebra.adjoin k {a}
  have : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  have : IsArtinianRing B := .of_finite k B
  let f := PrimeSpectrum.comap B.val.toRingHom
  have hd : DenseRange f := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by
    rw [(RingHom.injective_iff_ker_eq_bot B.val.toRingHom).mp Subtype.val_injective]
    exact bot_le)
  have : PreconnectedSpace (PrimeSpectrum B) := hd.preconnectedSpace (PrimeSpectrum.continuous_comap _)
  have : Subsingleton (PrimeSpectrum B) := subsingleton_of_preconnected_totallyDisconnected
  have : _root_.IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have : IsField B := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance
  let := this.toField
  let j : B →ₐ[k] k := e.comp B.val
  let t : B := ⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩
  refine ⟨j t, congrArg Subtype.val (j.injective (show j (algebraMap k B (j t)) = j t from j.commutes _))⟩
/-- On a reduced connected proper scheme with a rational point over a
field, every global function is scalar. This includes reducible curves. -/
theorem scalar_on_connected_reduced {k : Type u} [Field k] {X : Scheme.{u}} [IsReduced X]
    [PreconnectedSpace X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (c : Spec (.of k) ⟶ X) (hc : c ≫ p = 𝟙 _) : IsIso p.appTop := by
  let A := Γ(X,⊤)
  let v := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  let e := c.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom
  have ev : v ≫ e = 𝟙 _ := by
    dsimp only [v,e]
    rw [Category.assoc, ← Category.assoc p.appTop, ← Scheme.Hom.comp_appTop, hc, Scheme.Hom.id_appTop,
      Category.id_comp, Iso.inv_hom_id]
  let := v.hom.toAlgebra
  let b : A →ₐ[k] k := { e.hom with commutes' := fun r ↦ congr($(ev) r) }
  have : Algebra.IsIntegral k A := algebraMap_isIntegral_iff.mp (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
      (ConcreteCategory.bijective_of_isIso _).surjective) (isIntegral_appTop_of_universallyClosed p))
  have : Nonempty X := ⟨c (IsLocalRing.closedPoint k)⟩
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : PreconnectedSpace (PrimeSpectrum A) := X.toSpecΓ.denseRange.preconnectedSpace X.toSpecΓ.continuous
  have hs := field_of_integral_connected b
  have : IsIso v := (ConcreteCategory.isIso_iff_bijective v).mpr
    ⟨Function.LeftInverse.injective (show Function.LeftInverse e v from fun r ↦ congr($(ev) r)), hs⟩
  exact IsIso.of_isIso_fac_left (f := (Scheme.ΓSpecIso (.of k)).inv) (show _ = v from rfl)
/-- Flat affine base change preserves scalar global functions for a quasicompact
quasiseparated scheme over an affine base. -/
theorem flat_base_scalars {X Y S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {i : T ⟶ S} {g : Y ⟶ X} {u : X ⟶ S} {v : Y ⟶ T} (H : IsPullback g v u i)
    [Flat i] [QuasiCompact u] [QuasiSeparated u] [IsIso u.appTop] : IsIso v.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace u
  have hqs : IsQuasiSeparated ((⊤ : X.Opens) : Set X) :=
    u.isQuasiSeparated_preimage (isAffineOpen_top S).isQuasiSeparated
  have hUX : (⊤ : X.Opens) ≤ u ⁻¹ᵁ ⊤ := le_top
  have hUT : (⊤ : T.Opens) ≤ i ⁻¹ᵁ ⊤ := le_top
  have hY : (⊤ : Y.Opens) = g ⁻¹ᵁ ⊤ ⊓ v ⁻¹ᵁ ⊤ := by simp
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hUT hUX hY
    (isAffineOpen_top S) (isAffineOpen_top T) isCompact_univ hqs
  have hsq := (isIso_pushoutSection_iff H hUT hUX hY).mp h
  have hU : u.appTop = u.appLE ⊤ ⊤ hUX := u.app_eq_appLE
  have : IsIso (u.appLE ⊤ ⊤ hUX) := hU ▸ ‹IsIso u.appTop›
  have hV : v.appTop = v.appLE ⊤ ⊤ le_top := v.app_eq_appLE
  exact hV.symm ▸ hsq.isIso_inr_of_isIso
namespace ScalarFunctions
open ScalarCover UniversalEqualizer
attribute [local instance] Presentation.ringA Presentation.ringD Presentation.algA Presentation.algD
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (C : Over (Spec (.of R))) [Flat C.hom] [IsProper C.hom] (c : Over.mk (𝟙 _) ⟶ C)
    [IsIso C.hom.appTop] [IsIso (pullback.snd C.hom (Spec.algebraMap R (IsLocalRing.ResidueField R))).appTop]
include c
theorem affine (T : Type u) [CommRing T] [Algebra R T] :
    IsIso (pullback.snd C.hom (Spec.algebraMap R T)).appTop := by
  obtain ⟨H⟩ := exists_presentation (X := C)
  let k := IsLocalRing.ResidueField R
  have hk : IsIso ((Over.pullback (Spec.algebraMap R k)).obj C).hom.appTop := by assumption
  have := H.flat_overlap
  have he := scalar_baseChange H.f H.g
    (H.scalar_iff.mpr (ConcreteCategory.bijective_of_isIso _).surjective)
    ((H.baseChange k).scalar_iff.mpr (ConcreteCategory.bijective_of_isIso _).surjective) T
  let p := pullback.snd C.hom (Spec.algebraMap R T)
  let j : Spec (.of T) ⟶ pullback C.hom (Spec.algebraMap R T) :=
    pullback.lift (Spec.algebraMap R T ≫ c.left) (𝟙 _) (by simp [c.w])
  have hj : j ≫ p = 𝟙 _ := pullback.lift_snd ..
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨Function.LeftInverse.injective (fun t ↦ congr($(congrArg Scheme.Hom.appTop hj) t)),
      (H.baseChange T).scalar_iff.mp he⟩
theorem affine_test {T X : Scheme.{u}} [IsAffine T] (t : T ⟶ Spec (.of R))
    (j : X ⟶ C.left) (p : X ⟶ T) (H : IsPullback j p C.hom t) : IsIso p.appTop := by
  let φ := Spec.preimage (T.isoSpec.inv ≫ t)
  let := φ.hom.toAlgebra
  let t' := Spec.algebraMap R Γ(T,⊤)
  have ht : T.isoSpec.inv ≫ t = t' := (Spec.map_preimage _).symm
  have h : t = T.isoSpec.hom ≫ t' := by simp [← ht]
  have H' : IsPullback j (p ≫ T.isoSpec.hom) C.hom t' :=
    H.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec (Iso.refl _) (by simp) (by simp)
      (by simp) (by simpa using h)
  have : IsIso (pullback.snd C.hom t').appTop := affine C c Γ(T,⊤)
  have : IsIso H'.isoPullback.hom.appTop := Scheme.Γ.map_isIso H'.isoPullback.hom.op
  have : IsIso T.isoSpec.hom.appTop := Scheme.Γ.map_isIso T.isoSpec.hom.op
  have eq := congrArg Scheme.Hom.appTop H'.isoPullback_hom_snd
  simp only [Scheme.Hom.comp_appTop] at eq
  have : IsIso (T.isoSpec.hom.appTop ≫ p.appTop) := eq ▸ inferInstance
  exact IsIso.of_isIso_fac_left (f := T.isoSpec.hom.appTop) rfl
set_option backward.isDefEq.respectTransparency false in
theorem all_tests {T X : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (j : X ⟶ C.left) (p : X ⟶ T) (H : IsPullback j p C.hom t) : IsoOnSections p := by
  apply isoOnSections_of_basis
  intro U x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hx
  refine ⟨V,hVU,hxV,?_⟩
  have : IsAffine V := hV
  have h := affine_test C c (Scheme.Opens.ι (X := T) V ≫ t) _ (p ∣_ V) ((isPullback_morphismRestrict p V).flip.paste_horiz H)
  rw [morphismRestrict_appTop] at h
  have := @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ _ h rfl
  exact (Scheme.Opens.ι_image_top (X := T) V) ▸ this
end ScalarFunctions
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
