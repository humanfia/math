import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Stalk
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory Limits Scheme.IdealSheafData
noncomputable section
universe u
def specIdeal (A : CommRingCat.{u}) : (Spec A).IdealSheafData ≃o Ideal A :=
  equivOfIsAffine.toOrderIso.trans (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.idealComapOrderIso
theorem specIdeal_map {A B : CommRingCat.{u}} (f : A ⟶ B) (I : (Spec B).IdealSheafData) :
    specIdeal A (I.map (Spec.map f)) = (specIdeal B I).comap f.hom := by
  change ((I.map (Spec.map f)).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso A).inv.hom =
    ((I.ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso B).inv.hom).comap f.hom
  rw [ideal_map_of_isAffineHom, Ideal.comap_comap, Ideal.comap_comap]
  change (I.ideal ⟨⊤, isAffineOpen_top _⟩).comap ((Scheme.ΓSpecIso A).inv ≫ (Spec.map f).appTop).hom =
    (I.ideal ⟨⊤, isAffineOpen_top _⟩).comap (f ≫ (Scheme.ΓSpecIso B).inv).hom
  rw [Scheme.ΓSpecIso_inv_naturality]
theorem specIdeal_comap {A B : CommRingCat.{u}} (f : A ⟶ B) (I : (Spec A).IdealSheafData) :
    specIdeal B (I.comap (Spec.map f)) = (specIdeal A I).map f.hom := by
  apply eq_of_forall_ge_iff
  intro J
  obtain ⟨K, rfl⟩ := (specIdeal B).surjective J
  rw [(specIdeal B).le_iff_le, ← le_map_iff_comap_le, ← (specIdeal A).le_iff_le,
    specIdeal_map, Ideal.map_le_iff_le_comap]
theorem specIdeal_ker {A B : CommRingCat.{u}} (f : A ⟶ B) :
    specIdeal A (Spec.map f).ker = RingHom.ker f.hom := by
  rw [← map_bot, specIdeal_map, OrderIso.map_bot, RingHom.ker_eq_comap_bot]
variable {X Y : Scheme.{u}}
def stalkIdeal (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  specIdeal _ (I.comap (X.fromSpecStalk x))
theorem stalkIdeal_comap (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    stalkIdeal (I.comap f) x = (stalkIdeal I (f x)).map (f.stalkMap x).hom := by
  rw [stalkIdeal, ← comap_comp, ← Scheme.SpecMap_stalkMap_fromSpecStalk, comap_comp,
    specIdeal_comap, stalkIdeal]
theorem stalkIdeal_fromSpec (I : X.IdealSheafData) {x : X} {U : X.Opens} (hU : IsAffineOpen U)
    (hx : x ∈ U) : stalkIdeal I x =
      (specIdeal _ (I.comap hU.fromSpec)).map (X.presheaf.germ U x hx).hom := by
  rw [stalkIdeal, ← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk,
    comap_comp, specIdeal_comap]
theorem ker_comap_of_isPullback {Z X' Z' : Scheme.{u}} {i : Z ⟶ X} {i' : Z' ⟶ X'}
    {f : X' ⟶ X} {g : Z' ⟶ Z} [IsClosedImmersion i] (h : IsPullback i' g f i) :
    i.ker.comap f = i'.ker := by
  rw [← ker_fst_of_isClosedImmersion, ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom]
  congr 1
  exact h.isoPullback_hom_fst
end
end Submission.Lib.CurvePicardDiagonal
