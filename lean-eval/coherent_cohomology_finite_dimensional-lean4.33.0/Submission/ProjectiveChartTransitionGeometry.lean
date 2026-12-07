import Submission.ProjectiveChartTransition

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum

namespace Submission.ProjectiveSegre

noncomputable section

open Submission.ProjectiveSpace Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance chartRingAlgebraGeometry {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  Submission.ProjectiveSegre.chartRingAlgebra R j

noncomputable def ordinaryPivotMap {N : ℕ} (p q : Fin (N + 1)) :
    chartRing R N q →+* Localization.Away (chartCoordinate R p q) :=
  chartChangePivotMap R p q
    (algebraMap (chartRing R N p) _)
    (IsLocalization.Away.algebraMap_isUnit _)

noncomputable def ordinaryBaseMap {N : ℕ} (p q : Fin (N + 1)) :
    chartRing R N p →+* Localization.Away (chartCoordinate R p q) :=
  algebraMap _ _

lemma ordinaryPivotMap_factor {N : ℕ} (p q : Fin (N + 1)) :
    ordinaryPivotMap R p q =
      (ordinaryHomogeneousOverlapEquiv R p q).symm.toRingHom.comp
        (homogeneousOverlapMap R p q) := by
  let e := ordinaryHomogeneousOverlapEquiv R p q
  calc
    ordinaryPivotMap R p q =
        e.symm.toRingHom.comp (reverseChartCompositeMap R p q) := by
      ext x
      change ordinaryPivotMap R p q x =
        e.symm (e (ordinaryPivotMap R p q x))
      rw [e.symm_apply_apply]
    _ = _ :=
      congrArg (fun h => e.symm.toRingHom.comp h)
        (reverseChartMap_eq_awayMap R p q)

lemma ordinaryBaseMap_factor {N : ℕ} (p q : Fin (N + 1)) :
    ordinaryBaseMap R p q =
      (ordinaryHomogeneousOverlapEquiv R p q).symm.toRingHom.comp
        (chartToHomogeneousOverlap R p q) := by
  let e := ordinaryHomogeneousOverlapEquiv R p q
  ext x
  change ordinaryBaseMap R p q x =
    e.symm (chartToHomogeneousOverlap R p q x)
  apply e.injective
  rw [e.apply_symm_apply]
  exact ordinaryHomogeneousOverlapEquiv_algebraMap_apply R p q x

noncomputable def homogeneousQSchemeMap {N : ℕ} (p q : Fin (N + 1)) :
    Spec (CommRingCat.of (homogeneousOverlapRing R p q)) ⟶ scheme R N :=
  Spec.map (CommRingCat.ofHom (homogeneousOverlapMap R p q)) ≫
    standardAffineMap R N q

noncomputable def homogeneousPSchemeMap {N : ℕ} (p q : Fin (N + 1)) :
    Spec (CommRingCat.of (homogeneousOverlapRing R p q)) ⟶ scheme R N :=
  Spec.map (CommRingCat.ofHom (chartToHomogeneousOverlap R p q)) ≫
    standardAffineMap R N p

lemma homogeneousOverlap_square {N : ℕ} (p q : Fin (N + 1)) :
    homogeneousQSchemeMap R p q = homogeneousPSchemeMap R p q := by
  unfold homogeneousQSchemeMap homogeneousPSchemeMap
  rw [homogeneousOverlapMap_eq, standardAffineMap_eq_awayι,
    standardAffineMap_eq_awayι]
  exact (awayMap_standardAffineMap (homogeneousPieces R N)
    (coordinateProduct_mem R N {p}) (coordinateProduct_mem R N {q})
    (by simp) (by simp)).symm

noncomputable def ordinaryQSchemeMap {N : ℕ} (p q : Fin (N + 1)) :
    Spec (CommRingCat.of (Localization.Away (chartCoordinate R p q))) ⟶
      scheme R N :=
  Spec.map (CommRingCat.ofHom (ordinaryPivotMap R p q)) ≫
    standardAffineMap R N q

noncomputable def ordinaryPSchemeMap {N : ℕ} (p q : Fin (N + 1)) :
    Spec (CommRingCat.of (Localization.Away (chartCoordinate R p q))) ⟶
      scheme R N :=
  Spec.map (CommRingCat.ofHom (ordinaryBaseMap R p q)) ≫
    standardAffineMap R N p

lemma specializedChartTransition {N : ℕ} (p q : Fin (N + 1)) :
    ordinaryQSchemeMap R p q = ordinaryPSchemeMap R p q := by
  let s := Spec.map (CommRingCat.ofHom
    (ordinaryHomogeneousOverlapEquiv R p q).symm.toRingHom)
  have hq :
      ordinaryQSchemeMap R p q = s ≫ homogeneousQSchemeMap R p q := by
    unfold ordinaryQSchemeMap homogeneousQSchemeMap s
    rw [ordinaryPivotMap_factor R p q, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  have hp :
      ordinaryPSchemeMap R p q = s ≫ homogeneousPSchemeMap R p q := by
    unfold ordinaryPSchemeMap homogeneousPSchemeMap s
    rw [ordinaryBaseMap_factor R p q, CommRingCat.ofHom_comp, Spec.map_comp]
    simp only [Category.assoc]
  rw [hq, hp, homogeneousOverlap_square R p q]

end

end Submission.ProjectiveSegre
