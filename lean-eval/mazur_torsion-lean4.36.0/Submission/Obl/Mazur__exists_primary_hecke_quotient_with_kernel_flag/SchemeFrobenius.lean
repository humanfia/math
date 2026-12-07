import Mathlib
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SchemeFrobenius
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonObj CartesianMonoidalCategory MonoidalCategory
universe u
noncomputable section
variable {k : Type u} [Field k] [Fintype k]
local notation "S" => Spec (CommRingCat.of k)
private abbrev sectionsAlgebra (X : Over S) (U : X.left.Opens) : Algebra k Γ(X.left, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appLE ⊤ U (by simp)).hom.toAlgebra
private def presheafMap (X : Over S) : X.left.toPresheafedSpace ⟶ X.left.toPresheafedSpace where
  base := 𝟙 _
  c :=
    { app := fun U ↦ by
        letI := sectionsAlgebra X U.unop
        exact CommRingCat.ofHom (FiniteField.frobeniusAlgHom k Γ(X.left, U.unop)).toRingHom
      naturality := fun U V i ↦ CommRingCat.hom_ext <| RingHom.ext fun a ↦ (map_pow _ a _).symm }
private def schemeMap (X : Over S) : X.left ⟶ X.left where
  toHom := presheafMap X
  prop x := by
    constructor
    intro a ha
    obtain ⟨U, hU, b, rfl⟩ := X.left.presheaf.exists_germ_eq a
    rw [PresheafedSpace.stalkMap_germ_apply] at ha
    change IsUnit ((X.left.presheaf.germ U x hU) (b ^ Fintype.card k)) at ha
    rwa [map_pow, isUnit_pow_iff Fintype.card_pos.ne'] at ha
private theorem schemeMap_natural {X Y : Over S} (f : X.left ⟶ Y.left) :
    schemeMap X ≫ f = f ≫ schemeMap Y := by
  apply Scheme.Hom.ext (f := schemeMap X ≫ f) (g := f ≫ schemeMap Y) rfl
  intro U
  change (schemeMap X ≫ f).app U ≫ X.left.presheaf.map (𝟙 (op (f ⁻¹ᵁ U))) = (f ≫ schemeMap Y).app U
  erw [X.left.presheaf.map_id, Category.comp_id]
  exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ (map_pow (f.app U).hom a (Fintype.card k)).symm
private theorem schemeMap_spec {A : Type u} [CommRing A] [Algebra k A]
    (s : Spec (.of A) ⟶ S) :
    schemeMap (Over.mk s) = Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A).toRingHom) := by
  apply ext_of_isAffine (Y := Spec (.of A))
  apply (cancel_mono (Scheme.ΓSpecIso (.of A)).hom).mp
  rw [Scheme.ΓSpecIso_naturality]
  exact CommRingCat.hom_ext <| RingHom.ext fun a ↦ map_pow (Scheme.ΓSpecIso (.of A)).hom.hom a _
/-- Absolute Frobenius over a finite ground field, with the field cardinal
as exponent. -/
def map (X : Over S) : X ⟶ X := Over.homMk (schemeMap X) (by
  have e := schemeMap_natural (X := X) (Y := Over.mk (𝟙 S)) X.hom
  have h : schemeMap (Over.mk (𝟙 S)) = 𝟙 S := by
    have h := schemeMap_spec (k := k) (A := k) (𝟙 S)
    have eq : (FiniteField.frobeniusAlgHom k k).toRingHom = RingHom.id k :=
      RingHom.ext FiniteField.pow_card
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, eq, CommRingCat.ofHom_id, Spec.map_id] using h
  rw [h] at e
  exact e.trans (Category.comp_id X.hom))
theorem natural {X Y : Over S} (f : X ⟶ Y) : map X ≫ f = f ≫ map Y :=
  Over.OverMorphism.ext (schemeMap_natural f.left)
/-- Frobenius preserves every monoid structure, by naturality on the product
and on the two projections. -/
theorem isMonHom_map (X : Over S) [MonObj X] : IsMonHom (map X) where
  one_hom := by
    rw [← natural η[X], show map (𝟙_ (Over S)) = 𝟙 _ from toUnit_unique _ _, Category.id_comp]
  mul_hom := by
    rw [← natural μ[X]]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [natural, tensorHom_fst]
    · rw [natural, tensorHom_snd]
/-- The underlying Frobenius of an affine scheme is independent of its
chosen structure map to the ground field. -/
theorem spec_left (A : Type u) [CommRing A] [Algebra k A] (s : Spec (.of A) ⟶ S) :
    (map (Over.mk s)).left = Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A).toRingHom) :=
  schemeMap_spec s
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SchemeFrobenius
