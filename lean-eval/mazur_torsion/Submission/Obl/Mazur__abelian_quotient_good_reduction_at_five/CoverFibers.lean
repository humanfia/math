import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.SmoothSections
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits TensorProduct
open Submission.Lib.FiniteProjectiveLineFiber
universe u
/-- Relative normality of a morphism between affine schemes implies
integral closedness of the corresponding ring extension. -/
theorem closedIn_of_normalization {C L : Type u} [CommRing C] [CommRing L] [Algebra C L]
    (hi : Function.Injective (algebraMap C L)) {U : Scheme.{u}} (p : U ⟶ Spec (.of C))
    [QuasiCompact p] [QuasiSeparated p] [IsIso p.fromNormalization] (e : Spec (.of L) ≅ U)
    (he : e.hom ≫ p = Spec.map (CommRingCat.ofHom (algebraMap C L))) : IsIntegrallyClosedIn C L := by
  let E := integralClosure C L
  let a := CommRingCat.ofHom (algebraMap C E)
  let b := CommRingCat.ofHom (integralClosure C L).val.toRingHom
  have : IsIntegralHom (Spec.map a) := IsIntegralHom.SpecMap_iff.mpr
    (fun x : E ↦ Algebra.IsIntegral.isIntegral x)
  let g := e.inv ≫ Spec.map b
  have hg : p = g ≫ Spec.map a := by
    apply (cancel_epi e.hom).mp
    rw [he]
    simp [g, ← Spec.map_comp]
    rfl
  let s := inv p.fromNormalization ≫ p.normalizationDesc g (Spec.map a) hg
  have hs : p ≫ s = g := by
    change p ≫ inv p.fromNormalization ≫ _ = g
    nth_rw 1 [← p.toNormalization_fromNormalization]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, p.toNormalization_normalizationDesc]
  let j := Spec.preimage s
  have hj : j ≫ CommRingCat.ofHom (algebraMap C L) = b := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← he, Category.assoc, hs]
    simp [g]
  refine ⟨hi, fun {z} ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · exact ⟨j.hom ⟨z, hz⟩, congrArg (fun t ↦ CommRingCat.Hom.hom t (⟨z, hz⟩ : E)) hj⟩
  · rintro ⟨x, rfl⟩
    exact isIntegral_algebraMap
/-- Every affine chart of a flat relatively normal model is integrally
closed in its generic fiber. -/
theorem closedIn_generic_chart {R K C : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing C] [Algebra R C]
    {X : Scheme.{u}} (w : X ⟶ Spec (.of R)) [Flat w]
    [IsIso (pullback.fst w (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ w = Spec.map (CommRingCat.ofHom (algebraMap R C))) :
    IsIntegrallyClosedIn C (C ⊗[R] K) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let p := pullback.fst w i
  let p' := pullback.snd p j
  have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap R C))) := hj ▸ inferInstanceAs (Flat (j ≫ w))
  have : Module.Flat R C := RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf)
  have : IsIso p'.fromNormalization := by
    change IsIso (pullback.snd p j).fromNormalization
    rw [← p.normalizationPullback_snd j]
    infer_instance
  let e := (pullbackSpecIso R C K).symm ≪≫ pullback.congrHom hj.symm rfl ≪≫
    (pullbackRightPullbackFstIso w i j).symm ≪≫ pullbackSymmetry j p
  apply closedIn_of_normalization (Algebra.TensorProduct.includeLeft_injective
    (R := R) (S := R) (A := C) (B := K) (IsFractionRing.injective R K)) p' e
  simp [e, p', p, i]
/-- A proper schematically dominant map from a smooth scheme over a DVR
gives a reduced geometric fiber on a relatively normal affine target. -/
theorem reduced_tensor_of_proper_cover {R K C : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing C] [Algebra R C] [IsIntegrallyClosedIn C (C ⊗[R] K)]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of C)) [IsProper p] [IsSchemeTheoreticallyDominant p]
    [Smooth (p ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)))]
    (L : Type u) [Field L] [Algebra R L] : _root_.IsReduced (C ⊗[R] L) := by
  let c := CommRingCat.ofHom (algebraMap R C)
  let w := p ≫ Spec.map c
  let E := Γ(X, ⊤)
  let a := (Scheme.ΓSpecIso (.of C)).inv ≫ p.appTop
  let : Algebra C E := a.hom.toAlgebra
  let : Algebra R E := openScalars w ⊤
  have : IsScalarTower R C E := by
    apply IsScalarTower.of_algebraMap_eq'
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ w.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom =
      (c ≫ a).hom
    simp [w, a, Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  have hint : a.hom.IsIntegral := by
    apply (RingHom.isIntegral_respectsIso.cancel_left_isIso _ _).mpr
    exact isIntegral_appTop_of_universallyClosed p
  have : Algebra.IsIntegral C E := ⟨hint⟩
  have hf : Function.Injective (algebraMap C E) := (p.app_injective ⊤).comp
    ((Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv.injective)
  have := torsionFree_open_sections w ⊤
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hred := isReduced_tensor_smooth_sections w L
  have := tensor_injective_of_integral (R := R) (K := K) hf L
  exact isReduced_of_injective _ this
/-- Relative normality and a proper cover by a smooth DVR-scheme imply
geometrically reduced fibers. -/
theorem geometricallyReduced_of_proper_cover {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {X Y : Scheme.{u}} (w : Y ⟶ Spec (.of R)) [Flat w]
    [IsIso (pullback.fst w (Spec.map (CommRingCat.ofHom (algebraMap R K)))).fromNormalization]
    (p : X ⟶ Y) [IsProper p] [IsSchemeTheoreticallyDominant p] [Smooth (p ≫ w)] :
    GeometricallyReduced w := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ t ↦ ?_⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  let : Algebra R L := φ.hom.toAlgebra
  let t := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let 𝒰 := Y.affineCover.pullback₁ (pullback.fst w t)
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := 𝒰)
  intro u
  let C := Y.affineOpenCover.X u
  let j : Spec C ⟶ Y := Y.affineOpenCover.f u
  have : IsOpenImmersion j := Y.affineCover.map_prop u
  let ψ := Spec.preimage (j ≫ w)
  let : Algebra R C := ψ.hom.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have hj : j ≫ w = g := (Spec.map_preimage _).symm
  let p' := pullback.snd p j
  have : Smooth (p' ≫ g) := by
    rw [← hj, ← Category.assoc, ← pullback.condition, Category.assoc]
    infer_instance
  have hn := @closedIn_generic_chart R K C _ _ _ _ _ C.commRing inferInstance _ w _ _ j _ hj
  have hred := @reduced_tensor_of_proper_cover R K C _ _ _ _ _ _ C.commRing inferInstance hn _ p' _ _ ‹Smooth (p' ≫ g)› L _ inferInstance
  let e := pullbackSymmetry (pullback.fst w t) j ≪≫ pullbackRightPullbackFstIso w t j ≪≫
    pullback.congrHom hj rfl ≪≫ pullbackSpecIso R C L
  change AlgebraicGeometry.IsReduced (pullback (pullback.fst w t) j)
  exact isReduced_of_isOpenImmersion e.hom
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
