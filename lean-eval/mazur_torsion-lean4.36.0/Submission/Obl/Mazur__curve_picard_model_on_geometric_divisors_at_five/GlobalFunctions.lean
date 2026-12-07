import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ScalarCover
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
import Mathlib.AlgebraicGeometry.Geometrically.Integral
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits UniversalEqualizer ScalarCover
noncomputable section
universe u
namespace GlobalFunctions
/-- A retraction of an integral extension of domains is an isomorphism. -/
theorem isIso_of_section {S X : Scheme.{u}} [IsIntegral S] [IsAffine S] [IsIntegral X]
    (p : X ⟶ S) [UniversallyClosed p] (c : S ⟶ X) (h : c ≫ p = 𝟙 S) : IsIso p.appTop := by
  let R := Γ(S, ⊤)
  let A := Γ(X, ⊤)
  let := p.appTop.hom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨isIntegral_appTop_of_universallyClosed p⟩
  have hr : p.appTop ≫ c.appTop = 𝟙 R := congrArg Scheme.Hom.appTop h
  have hi : Function.Injective c.appTop.hom := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply Ideal.eq_bot_of_under_eq_bot (R := R)
    ext r
    change c.appTop (p.appTop r) = 0 ↔ _
    rw [show c.appTop (p.appTop r) = r from congr($hr r), Ideal.mem_bot]
  refine ⟨⟨c.appTop, hr, CommRingCat.hom_ext (RingHom.ext fun a => hi ?_)⟩⟩
  exact congr($hr (c.appTop a))
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (C : Over (Spec (.of R))) [Smooth C.hom] [IsProper C.hom] [GeometricallyIntegral C.hom]
    (c : Over.mk (𝟙 _) ⟶ C)
include c
attribute [local instance] Presentation.ringA Presentation.ringD Presentation.algA Presentation.algD
theorem affine_baseChange (T : Type u) [CommRing T] [Algebra R T] :
    IsIso (pullback.snd C.hom (Spec.algebraMap R T)).appTop := by
  let k := IsLocalRing.ResidueField R
  obtain ⟨H⟩ := exists_presentation (X := C)
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_isLocallyNoetherian C.hom
  have h₀ := isIso_of_section C.hom c.left c.w
  have hk := isIso_of_section (pullback.snd C.hom (Spec.algebraMap R k))
    (pullback.lift (Spec.algebraMap R k ≫ c.left) (𝟙 _) (by simp [c.w])) (pullback.lift_snd ..)
  change IsIso ((Over.pullback (Spec.algebraMap R k)).obj C).hom.appTop at hk
  have := H.flat_overlap
  have he := scalar_baseChange H.f H.g
    (H.scalar_iff.mpr (ConcreteCategory.bijective_of_isIso _).surjective)
    ((H.baseChange k).scalar_iff.mpr (ConcreteCategory.bijective_of_isIso _).surjective) T
  let p := pullback.snd C.hom (Spec.algebraMap R T)
  let j : Spec (.of T) ⟶ pullback C.hom (Spec.algebraMap R T) := pullback.lift (Spec.algebraMap R T ≫ c.left) (𝟙 _) (by simp [c.w])
  have hj : j ≫ p = 𝟙 _ := pullback.lift_snd ..
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨Function.LeftInverse.injective (show Function.LeftInverse j.appTop p.appTop from
    fun t => congr($(congrArg Scheme.Hom.appTop hj) t)), (H.baseChange T).scalar_iff.mp he⟩
private theorem affine_test {T X : Scheme.{u}} [IsAffine T] (t : T ⟶ Spec (.of R))
    (j : X ⟶ C.left) (p : X ⟶ T) (H : IsPullback j p C.hom t) : IsIso p.appTop := by
  let φ := Spec.preimage (T.isoSpec.inv ≫ t)
  let := φ.hom.toAlgebra
  have hφ : T.isoSpec.inv ≫ t = Spec.algebraMap R Γ(T, ⊤) := (Spec.map_preimage _).symm
  have h : t = T.isoSpec.hom ≫ Spec.algebraMap R Γ(T, ⊤) := by simp [← hφ]
  let t' := Spec.algebraMap R Γ(T, ⊤)
  have H' : IsPullback j (p ≫ T.isoSpec.hom) C.hom t' :=
    H.of_iso (Iso.refl _) (Iso.refl _) T.isoSpec (Iso.refl _) (by simp) (by simp)
      (by simp) (by simpa using h)
  have : IsIso (pullback.snd C.hom t').appTop := affine_baseChange C c Γ(T, ⊤)
  have : IsIso H'.isoPullback.hom.appTop := Scheme.Γ.map_isIso H'.isoPullback.hom.op
  have : IsIso T.isoSpec.hom.appTop := Scheme.Γ.map_isIso T.isoSpec.hom.op
  have eq := congrArg Scheme.Hom.appTop H'.isoPullback_hom_snd
  simp only [Scheme.Hom.comp_appTop] at eq
  have : IsIso (T.isoSpec.hom.appTop ≫ p.appTop) := eq ▸ inferInstance
  exact IsIso.of_isIso_fac_left (f := T.isoSpec.hom.appTop) rfl
set_option backward.isDefEq.respectTransparency false in
/-- On every test scheme every function on an inverse image of an open
comes from a unique function on that open. -/
theorem isoOnSections {T X : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (j : X ⟶ C.left) (p : X ⟶ T) (H : IsPullback j p C.hom t) :
    Mazur__abelian_hom_connected_finite_factor.IsoOnSections p := by
  apply Mazur__abelian_hom_connected_finite_factor.isoOnSections_of_basis
  intro U x hx
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hx
  refine ⟨V, hVU, hxV, ?_⟩
  have : IsAffine V := hV
  have h := affine_test C c (Scheme.Opens.ι (X := T) V ≫ t) _ (p ∣_ V) ((isPullback_morphismRestrict p V).flip.paste_horiz H)
  rw [morphismRestrict_appTop] at h
  have := @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ _ h rfl
  exact (Scheme.Opens.ι_image_top (X := T) V) ▸ this
end GlobalFunctions
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
