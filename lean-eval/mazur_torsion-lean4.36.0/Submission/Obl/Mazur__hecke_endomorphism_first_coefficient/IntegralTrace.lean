import Mathlib
/-! Adapted from: here:o037
Extending a function-field value which extends after a finite cover. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open AlgebraicGeometry CategoryTheory Limits
noncomputable section
universe u
private abbrev specRing {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
private theorem finite_scheme_section {A K : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of A)) [IsFinite g] (q : Spec (.of K) ⟶ Z)
    (hq : q ≫ g = specRing (algebraMap A K)) :
    ∃ s : Spec (.of A) ⟶ Z, s ≫ g = 𝟙 _ ∧ specRing (algebraMap A K) ≫ s = q := by
  have := isAffine_of_isAffineHom g
  obtain ⟨B, e⟩ : ∃ B : CommRingCat, Nonempty (Z ≅ Spec B) := ⟨_, ⟨Z.isoSpec⟩⟩
  let e := e.some
  obtain ⟨f, hf⟩ := Spec.map_surjective (e.inv ≫ g)
  obtain ⟨v, hv⟩ := Spec.map_surjective (q ≫ e.hom)
  let : Algebra A B := f.hom.toAlgebra
  let : Algebra B K := v.hom.toAlgebra
  have hcomp : f ≫ v = CommRingCat.ofHom (algebraMap A K) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp, hv, hf, Category.assoc, e.hom_inv_id_assoc, hq]
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hcomp).symm
  have hfin : IsFinite (Spec.map f) := by rw [hf]; infer_instance
  have : Module.Finite A B := (IsFinite.SpecMap_iff f).mp hfin
  let z := IsIntegralClosure.lift A A K (S := B)
  have hz : CommRingCat.ofHom z.toRingHom ≫ CommRingCat.ofHom (algebraMap A K) = v :=
    CommRingCat.hom_ext (RingHom.ext (IsIntegralClosure.algebraMap_lift A A K))
  have hfz : f ≫ CommRingCat.ofHom z.toRingHom = 𝟙 _ :=
    CommRingCat.hom_ext (RingHom.ext z.commutes)
  refine ⟨specRing z.toRingHom ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hf, ← Spec.map_comp, hfz, Spec.map_id]
  · rw [← Category.assoc, ← Spec.map_comp, hz, hv, Category.assoc, e.hom_inv_id, Category.comp_id]
set_option backward.isDefEq.respectTransparency false in
/-- A rational section of a separated finite-type target over a normal affine base extends
if it has an extension on a finite cover. The compatibility can be tested over any common
field. The image of the finite cover is finite over the base, and normality extends the
section of this image. -/
theorem section_of_finite_cover {A K L : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Field L] (i : K →+* L)
    {W Y : Scheme.{u}} (sY : Y ⟶ Spec (.of A)) [IsSeparated sY] [LocallyOfFiniteType sY]
    (q : Spec (.of K) ⟶ Y) (hq : q ≫ sY = specRing (algebraMap A K))
    (f : W ⟶ Y) [IsFinite (f ≫ sY)] (w : Spec (.of L) ⟶ W)
    (hw : w ≫ f = specRing i ≫ q) :
    ∃ s : Spec (.of A) ⟶ Y, s ≫ sY = 𝟙 _ ∧ specRing (algebraMap A K) ≫ s = q := by
  have him : IsFinite (f.imageι ≫ sY) :=
    IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsFinite) (f := f.imageι ≫ sY) fun x =>
      exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage f sY x
        (((f ≫ sY).finite_preimage_singleton x).image f)
  have : IsDominant (specRing i) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
    (((RingHom.injective_iff_ker_eq_bot i).mp i.injective).le.trans bot_le)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant (specRing i)
  have hk : f.imageι.ker ≤ q.ker := by
    change f.ker.subschemeι.ker ≤ _
    rw [Scheme.IdealSheafData.ker_subschemeι]
    refine (w.le_ker_comp f).trans_eq ?_
    rw [hw, Scheme.Hom.ker_comp, (specRing i).ker_eq_bot, Scheme.IdealSheafData.map_bot]
  let t := IsClosedImmersion.lift f.imageι q hk
  have ht : t ≫ f.imageι = q := IsClosedImmersion.lift_fac ..
  obtain ⟨s, hs, he⟩ := finite_scheme_section (f.imageι ≫ sY) t
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ sY) ht).trans hq))
  exact ⟨s ≫ f.imageι, (Category.assoc ..).trans hs, (Category.assoc ..).symm.trans
    ((congrArg (· ≫ f.imageι) he).trans ht)⟩
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
