import Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.IntermediateNormalization
import Submission.Obl.Mazur__pointed_curve_smooth_abel_sum.NormalSchemes
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.DivisorNormalization
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace GenericCover
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace IsLocalRing
open Submission.Obl.Mazur__pointed_curve_smooth_abel_sum
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
universe u
noncomputable section
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
/-- A point over the generic point with prescribed embedding of function fields. -/
def point {E : Type u} [Field E] (f : X.functionField ⟶ CommRingCat.of E) : Spec (.of E) ⟶ X :=
  Spec.map f ≫ X.fromSpecStalk (genericPoint X)
theorem point_support {E : Type u} [Field E] (f : X.functionField ⟶ CommRingCat.of E)
    (z : Spec (.of E)) : point f z = genericPoint X := by
  change X.fromSpecStalk _ (Spec.map f z) = _
  have : Subsingleton (Spec X.functionField) := inferInstanceAs (Subsingleton (PrimeSpectrum X.functionField))
  rw [Subsingleton.elim (Spec.map f z) (closedPoint X.functionField), Scheme.fromSpecStalk_closedPoint]
theorem mem_generic (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)
theorem preimage_top {E : Type u} [Field E] (f : X.functionField ⟶ CommRingCat.of E)
    (U : X.Opens) [Nonempty U] : point f ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro x _
  change point f x ∈ U
  rw [point_support]
  exact mem_generic U
/-- Sections on the preimage of a nonempty open evaluate in the generic field. -/
theorem point_sections {E : Type u} [Field E] (f : X.functionField ⟶ CommRingCat.of E)
    (U : X.Opens) [Nonempty U] : ∃ e : Γ(Spec (.of E), point f ⁻¹ᵁ U) ≅ CommRingCat.of E,
      (point f).app U ≫ e.hom = X.germToFunctionField U ≫ f := by
  let T := Spec (.of E)
  let d := (Scheme.ΓSpecIso (.of E)).inv ≫ T.presheaf.map (homOfLE (le_top (a := point f ⁻¹ᵁ U))).op
  have : IsIso (homOfLE (le_top (a := point f ⁻¹ᵁ U))) := by rw [preimage_top f U]; exact IsIso.id _
  have : IsIso d := inferInstanceAs (IsIso (_ ≫ _))
  refine ⟨(asIso d).symm, (Iso.comp_inv_eq (asIso d)).mpr ?_⟩
  change (Spec.map f ≫ X.fromSpecStalk _).app U = (X.germToFunctionField U ≫ f) ≫ d
  rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app (mem_generic U)]
  unfold d
  simp only [Category.assoc]
  apply congrArg (X.germToFunctionField U ≫ ·)
  rw [Scheme.ΓSpecIso_inv_naturality_assoc f]
  apply congrArg ((Scheme.ΓSpecIso X.functionField).inv ≫ ·)
  exact (Spec.map f).naturality (homOfLE le_top).op
/-- The map from a generic point is dominant. -/
theorem point_dominant {E : Type u} [Field E] (f : X.functionField ⟶ CommRingCat.of E) :
    IsDominant (point f) := by
  constructor
  intro x
  apply closure_mono (s := {genericPoint X}) _ (show x ∈ closure {genericPoint X} by rw [genericPoint_spec]; trivial)
  exact Set.singleton_subset_iff.mpr ⟨closedPoint E, point_support f _⟩
/-- The generic point of a smooth integral variety has trivial relative normalization. -/
theorem normalization_generic {k : Type u} [Field k] (g : X ⟶ Spec (.of k)) [Smooth g] :
    IsIso (point (X := X) (E := X.functionField) (𝟙 X.functionField)).fromNormalization := by
  let j := point (X := X) (E := X.functionField) (𝟙 X.functionField)
  have := point_dominant (X := X) (E := X.functionField) (𝟙 X.functionField)
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  apply isIso_fromNormalization_of_integral_sections j
  intro U _ x hx
  by_cases h : Nonempty U
  · obtain ⟨e, he⟩ := point_sections (X := X) (E := X.functionField) (𝟙 X.functionField) U
    rw [Category.comp_id] at he
    let := (j.app U).hom.toAlgebra
    let a : Γ(Spec (.of X.functionField), j ⁻¹ᵁ U) →ₐ[Γ(X,U)] X.functionField :=
      { e.hom.hom with commutes' := fun t ↦ congrArg (fun v : Γ(X,U) ⟶ _ ↦ v t) he }
    obtain ⟨r, hr⟩ := (isIntegrallyClosedIn_iff.mp (smooth_sections_normal_in g U)).2
      ((show _root_.IsIntegral Γ(X,U) x from hx).map a)
    exact ⟨r, e.commRingCatIsoToRingEquiv.injective ((a.commutes r).trans hr)⟩
  · obtain rfl : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h ⟨⟨x,hx⟩⟩).elim
    have : Subsingleton Γ(Spec (.of X.functionField), j ⁻¹ᵁ ⊥) := by rw [Scheme.Hom.preimage_bot]; infer_instance
    exact ⟨0, Subsingleton.elim ..⟩
private theorem cover_of_affine_closures {Z W : Scheme.{u}} (j : Z ⟶ W)
    [QuasiCompact j] [QuasiSeparated j]
    (h : ∀ U : W.Opens, IsAffineOpen U →
      letI := (j.app U).hom.toAlgebra
      Module.Finite Γ(W,U) (integralClosure Γ(W,U) Γ(Z, j ⁻¹ᵁ U)) ∧
        Algebra.Etale Γ(W,U) (integralClosure Γ(W,U) Γ(Z, j ⁻¹ᵁ U))) :
    IsFinite j.fromNormalization ∧ Etale j.fromNormalization := by
  constructor
  · constructor
    intro U hU
    rw [j.fromNormalization_app hU]
    apply (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
    exact RingHom.finite_algebraMap.mpr (h U hU).1
  · have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Etale)
    apply IsZariskiLocalAtSource.of_openCover j.normalizationOpenCover
    intro U
    rw [j.ι_fromNormalization U]
    let := (j.app U.1).hom.toAlgebra
    have he : Etale (Spec.map (j.normalizationDiagramMap.app (.op U.1))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr (h U.1 U.2).2)
    have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    exact @Etale.etale_comp _ _ _ _ _ he (inferInstanceAs (Etale U.2.fromSpec))
/-- The intermediate field of a finite étale cover of a smooth variety
gives a finite étale cover of the whole variety by normalization. -/
theorem finite_etale_normalization {k E : Type u} [Field k] [Field E]
    (q : X ⟶ Y) [IsDominant q] [IsFinite q] [Etale q] (g : Y ⟶ Spec (.of k)) [Smooth g]
    [CharZero Y.functionField] (i : Y.functionField ⟶ CommRingCat.of E)
    (t : CommRingCat.of E ⟶ X.functionField) (ht : i ≫ t = pullFunction q) :
    IsFinite (point i).fromNormalization ∧ Etale (point i).fromNormalization := by
  let j := point i
  let K := Y.functionField
  let F := X.functionField
  let := (pullFunction q).hom.toAlgebra
  let := i.hom.toAlgebra
  let τ : E →ₐ[K] F := { t.hom with commutes' := fun r ↦ congrArg (fun v : K ⟶ F ↦ v r) ht }
  have : FiniteDimensional K F := finite_pullFunction q
  have : FiniteDimensional K E := .of_injective τ.toLinearMap τ.injective
  apply cover_of_affine_closures j
  intro U hU
  let R := Γ(Y,U)
  let C := Γ(Spec (.of E), j ⁻¹ᵁ U)
  let := (j.app U).hom.toAlgebra
  by_cases h : Nonempty U
  · let V := q ⁻¹ᵁ U
    let B := Γ(X,V)
    have := preimage_nonempty q U
    have := IsIntegral.component_integral (X := Y) U
    have := IsIntegral.component_integral (X := X) V
    have := smooth_sections_normal g U
    have := functionField_isFractionRing_of_isAffineOpen Y U hU
    have := functionField_isFractionRing_of_isAffineOpen X V (hU.preimage q)
    let := (q.app U).hom.toAlgebra
    let := ((X.germToFunctionField V).hom.comp (q.app U).hom).toAlgebra
    have : IsScalarTower R B F := IsScalarTower.of_algebraMap_eq' rfl
    have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq'
      (congrArg CommRingCat.Hom.hom (germ_pullFunction q U).symm)
    let := (i.hom.comp (Y.germToFunctionField U).hom).toAlgebra
    have : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq' rfl
    have := IsSchemeTheoreticallyDominant.of_isDominant q
    have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr (q.app_injective U)
    have : Module.Finite R B := q.finite_app U hU
    have : Algebra.Etale R B := by
      change (q.app U).hom.Etale
      simpa only [← Scheme.Hom.app_eq_appLE] using q.etale_appLE hU (hU.preimage q) le_rfl
    have : IsNoetherianRing R := by
      let a := Spec.preimage (hU.fromSpec ≫ g)
      let := a.hom.toAlgebra
      have : Algebra.FiniteType k R := by
        change a.hom.FiniteType
        apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
        rw [Spec.map_preimage]
        infer_instance
      exact Algebra.FiniteType.isNoetherianRing k R
    obtain ⟨hf,he⟩ := IntermediateNormalization.finite_etale_intermediate R B K F E τ
    obtain ⟨e,hj⟩ := point_sections i U
    let a : C ≃ₐ[R] E := { e.commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ congrArg (fun v : R ⟶ CommRingCat.of E ↦ v r) hj }
    exact ⟨.equiv a.mapIntegralClosure.symm.toLinearEquiv, .of_equiv a.mapIntegralClosure.symm⟩
  · obtain rfl : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h ⟨⟨x,hx⟩⟩).elim
    have := Module.subsingleton R (integralClosure R C)
    let e := AlgEquiv.ofBijective (Algebra.ofId R (integralClosure R C))
      ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, Subsingleton.elim ..⟩⟩
    exact ⟨.equiv e.toLinearEquiv, .of_equiv e⟩
omit [IsIntegral X] in
private theorem cast_stalk {x y : X} (e : x = y) :
    Spec.map (eqToHom (congrArg X.presheaf.stalk e)) ≫ X.fromSpecStalk x = X.fromSpecStalk y := by
  subst y
  simp
theorem point_pull (q : X ⟶ Y) [IsDominant q] :
    point (E := X.functionField) (pullFunction q) =
      point (X := X) (E := X.functionField) (𝟙 _) ≫ q := by
  unfold point pullFunction
  rw [Spec.map_comp, Category.assoc, cast_stalk (map_generic q).symm, Scheme.SpecMap_stalkMap_fromSpecStalk]
  rw [Spec.map_id]
  exact congrArg (· ≫ q) (Category.id_comp (X.fromSpecStalk (genericPoint X))).symm
/-- The normalization gives a factorization by finite étale surjections,
with prescribed map on the generic points. -/
theorem factor {k E : Type u} [Field k] [Field E] (q : X ⟶ Y)
    [IsDominant q] [IsFinite q] [Etale q] (g : Y ⟶ Spec (.of k)) [Smooth g]
    [CharZero Y.functionField] (i : Y.functionField ⟶ CommRingCat.of E)
    (t : CommRingCat.of E ⟶ X.functionField) (ht : i ≫ t = pullFunction q) :
    ∃ u : X ⟶ (point i).normalization, u ≫ (point i).fromNormalization = q ∧
      IsFinite u ∧ Etale u ∧ Surjective u ∧
      point (X := X) (E := X.functionField) (𝟙 _) ≫ u = Spec.map t ≫ (point i).toNormalization := by
  let j := point i
  let a := point (X := X) (E := X.functionField) (𝟙 _)
  have := normalization_generic (q ≫ g)
  obtain ⟨hn,he⟩ := finite_etale_normalization q g i t ht
  have H : (Spec.map t ≫ j.toNormalization) ≫ j.fromNormalization = a ≫ q := by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, ← point_pull q]
    unfold j point
    rw [← Category.assoc, ← Spec.map_comp, ht]
  obtain ⟨u,hu,hu'⟩ := lift_of_normalization_iso a (Spec.map t ≫ j.toNormalization) q j.fromNormalization H
  have : IsFinite (u ≫ j.fromNormalization) := hu' ▸ inferInstanceAs (IsFinite q)
  have : Etale (u ≫ j.fromNormalization) := hu' ▸ inferInstanceAs (Etale q)
  have := IsFinite.of_comp u j.fromNormalization
  have := Etale.of_comp u j.fromNormalization
  have : Surjective (Spec.map t) := ⟨fun x ↦ ⟨closedPoint X.functionField,
    Subsingleton.elim (α := PrimeSpectrum E) _ _⟩⟩
  have : IsDominant (a ≫ u) := hu ▸ inferInstanceAs (IsDominant (Spec.map t ≫ j.toNormalization))
  have := IsDominant.of_comp a u
  have : Surjective u := ⟨Set.range_eq_univ.mp (u.isClosedMap.isClosed_range.closure_eq.symm.trans u.denseRange.closure_range)⟩
  exact ⟨u,hu',‹_›,‹_›,‹_›,hu⟩
open scoped nonZeroDivisors
private theorem mono_inclusion {R B E K : Type u} [CommRing R] [IsDomain R] [CommRing B]
    [Field E] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra R E] [Algebra K E]
    [IsScalarTower R K E] [FiniteDimensional K E] [Algebra R B] (e : B ≃ₐ[R] E) :
    Mono (Spec.map (CommRingCat.ofHom (integralClosure R B).val.toRingHom)) := by
  have : IsFractionRing (integralClosure R E) E := integralClosure.isFractionRing_of_finite_extension K E
  let d := e.mapIntegralClosure
  let b := CommRingCat.ofHom (integralClosure R B).val.toRingHom
  let a := CommRingCat.ofHom (algebraMap (integralClosure R E) E)
  have h : b = (d.toRingEquiv.toCommRingCatIso).hom ≫ a ≫ e.toRingEquiv.toCommRingCatIso.inv := by
    ext x
    exact (e.symm_apply_apply x.val).symm
  have : IsPreimmersion (Spec.map a) := IsPreimmersion.of_isLocalization (integralClosure R E)⁰
  change Mono (Spec.map b)
  rw [h, Spec.map_comp, Spec.map_comp]
  infer_instance
/-- The point defining the normalization embeds into it. In an affine chart
the defining field is the fraction field of its integral closure. -/
theorem mono_generic_normalization {E : Type u} [Field E] (i : X.functionField ⟶ CommRingCat.of E)
    (hfin : i.hom.Finite) : Mono (point i).toNormalization := by
  let j := point i
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  let W := j ⁻¹ᵁ U
  have hw : W = ⊤ := preimage_top i U
  have : IsIso W.ι := by rw [hw]; exact ((Spec (.of E)).topIso).isIso_hom
  have : IsAffine W := hw ▸ isAffineOpen_top (Spec (.of E))
  have : IsIso W.toSpecΓ := by unfold Scheme.Opens.toSpecΓ; infer_instance
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := IsIntegral.component_integral (X := X) U
  let := i.hom.toAlgebra
  have : FiniteDimensional X.functionField E := hfin
  let := (i.hom.comp (X.germToFunctionField U).hom).toAlgebra
  have : IsScalarTower Γ(X,U) X.functionField E := IsScalarTower.of_algebraMap_eq' rfl
  let := (j.app U).hom.toAlgebra
  obtain ⟨e,he⟩ := point_sections i U
  let d : Γ(Spec (.of E),W) ≃ₐ[Γ(X,U)] E := { e.commRingCatIsoToRingEquiv with
    commutes' := fun r ↦ congrArg (fun v : Γ(X,U) ⟶ CommRingCat.of E ↦ v r) he }
  let m := Spec.map (CommRingCat.ofHom (integralClosure Γ(X,U) Γ(Spec (.of E),W)).val.toRingHom)
  let n := j.normalizationOpenCover.f ⟨U,hU⟩
  have hm : Mono m := mono_inclusion (K := X.functionField) d
  have : IsOpenImmersion n := j.normalizationOpenCover.map_prop ⟨U,hU⟩
  have hn : Mono n := IsOpenImmersion.mono n
  have hmn : Mono (m ≫ n) := @mono_comp _ _ _ _ _ m hm n hn
  have : Mono (W.ι ≫ j.toNormalization) := by
    rw [j.ι_toNormalization ⟨U,hU⟩]
    exact @mono_comp _ _ _ _ _ W.toSpecΓ inferInstance (m ≫ n) hmn
  exact (mono_comp_iff_of_isIso W.ι j.toNormalization).mp ‹_›
end
end GenericCover
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
