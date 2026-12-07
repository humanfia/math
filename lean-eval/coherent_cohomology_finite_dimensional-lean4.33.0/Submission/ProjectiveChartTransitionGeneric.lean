import Submission.ProjectiveChartTransitionGeometry

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum

namespace Submission.ProjectiveSegre

noncomputable section

open Submission.ProjectiveSpace Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance chartRingAlgebraGeneric {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  Submission.ProjectiveSegre.chartRingAlgebra R j

noncomputable def awayBaseUnit {N : ℕ} (p q : Fin (N + 1)) :
    (Localization.Away (chartCoordinate R p q))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (chartCoordinate R p q)).unit

private lemma awayLift_inv_unit {N : ℕ} {P : Type} [CommRing P]
    (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    IsLocalization.Away.lift (chartCoordinate R p q) hφ
        (↑((awayBaseUnit R p q)⁻¹) :
          Localization.Away (chartCoordinate R p q)) =
      ↑(hφ.unit⁻¹ : Pˣ) := by
  let L : Localization.Away (chartCoordinate R p q) →+* P :=
    IsLocalization.Away.lift (chartCoordinate R p q) hφ
  let u : (Localization.Away (chartCoordinate R p q))ˣ :=
    awayBaseUnit R p q
  change L ↑u⁻¹ = ↑(hφ.unit⁻¹ : Pˣ)
  apply hφ.mul_left_cancel
  calc
    φ (chartCoordinate R p q) * L ↑u⁻¹ =
        L (algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q))
          (chartCoordinate R p q)) * L ↑u⁻¹ := by
      rw [IsLocalization.Away.lift_eq]
    _ = L (algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q))
          (chartCoordinate R p q) * ↑u⁻¹) := by
      rw [map_mul]
    _ = L 1 := by
      congr 1
      rw [← (IsLocalization.Away.algebraMap_isUnit
        (chartCoordinate R p q)).unit_spec]
      exact Units.mul_inv u
    _ = 1 := map_one L
    _ = φ (chartCoordinate R p q) * ↑(hφ.unit⁻¹ : Pˣ) := by
      calc
        1 = (↑hφ.unit : P) * ↑(hφ.unit⁻¹ : Pˣ) :=
          (Units.mul_inv hφ.unit).symm
        _ = φ (chartCoordinate R p q) * ↑(hφ.unit⁻¹ : Pˣ) :=
          congrArg (fun x : P => x * ↑(hφ.unit⁻¹ : Pˣ))
            hφ.unit_spec

lemma awayLift_comp_ordinaryPivotMap {N : ℕ} {P : Type} [CommRing P]
    (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    (IsLocalization.Away.lift (chartCoordinate R p q) hφ).comp
        (ordinaryPivotMap R p q) =
      chartChangePivotMap R p q φ hφ := by
  apply (RingHom.cancel_right
    (f := (chartPolynomialRingEquiv R q).toRingHom)
    (chartPolynomialRingEquiv R q).surjective).mp
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    have hC :
        (chartPolynomialRingEquiv R q).toRingHom (MvPolynomial.C r) =
          (algebraMap R (chartRing R N q)) r :=
      (chartPolynomialAlgEquiv R q).commutes r
    rw [hC]
    have hbase :
        ordinaryPivotMap R p q
            ((algebraMap R (chartRing R N q)) r) =
          (algebraMap R
            (Localization.Away (chartCoordinate R p q))) r := by
      unfold ordinaryPivotMap
      exact chartChangePivotMap_algebraMap R p q _ _ r
    calc
      IsLocalization.Away.lift (chartCoordinate R p q) hφ
          (ordinaryPivotMap R p q
            ((algebraMap R (chartRing R N q)) r)) =
        IsLocalization.Away.lift (chartCoordinate R p q) hφ
          ((algebraMap R
            (Localization.Away (chartCoordinate R p q))) r) :=
        congrArg _ hbase
      _ = φ ((algebraMap R (chartRing R N p)) r) :=
        IsLocalization.Away.lift_eq
          (chartCoordinate R p q) hφ _
      _ = chartChangePivotMap R p q φ hφ
          ((algebraMap R (chartRing R N q)) r) :=
        (chartChangePivotMap_algebraMap R p q φ hφ r).symm
  · intro v
    simp only [RingHom.comp_apply]
    have hX :
        (chartPolynomialRingEquiv R q).toRingHom (MvPolynomial.X v) =
          chartCoordinate R q v :=
      (chartPolynomialRingEquiv_X R q v).trans
        (chartCoordinate_nonpivot R q v).symm
    rw [hX]
    have hbase :
        ordinaryPivotMap R p q (chartCoordinate R q v) =
          algebraMap (chartRing R N p)
              (Localization.Away (chartCoordinate R p q))
              (chartCoordinate R p v) *
            ↑((awayBaseUnit R p q)⁻¹) := by
      unfold ordinaryPivotMap awayBaseUnit
      exact chartChangePivotMap_chartCoordinate R p q v _ _
    rw [hbase, chartChangePivotMap_chartCoordinate, map_mul,
      IsLocalization.Away.lift_eq, awayLift_inv_unit]

lemma awayLift_comp_ordinaryBaseMap {N : ℕ} {P : Type} [CommRing P]
    (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    (IsLocalization.Away.lift (chartCoordinate R p q) hφ).comp
        (ordinaryBaseMap R p q) = φ := by
  ext x
  exact IsLocalization.Away.lift_eq
    (chartCoordinate R p q) hφ x

lemma chartChangePivotMap_standardAffineMap {N : ℕ} {P : Type}
    [CommRing P] (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    Spec.map (CommRingCat.ofHom
        (chartChangePivotMap R p q φ hφ)) ≫
        standardAffineMap R N q =
      Spec.map (CommRingCat.ofHom φ) ≫
        standardAffineMap R N p := by
  let L : Localization.Away (chartCoordinate R p q) →+* P :=
    IsLocalization.Away.lift (chartCoordinate R p q) hφ
  let s := Spec.map (CommRingCat.ofHom L)
  have hq :
      Spec.map (CommRingCat.ofHom
          (chartChangePivotMap R p q φ hφ)) ≫
          standardAffineMap R N q =
        s ≫ ordinaryQSchemeMap R p q := by
    unfold s ordinaryQSchemeMap
    rw [← Category.assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      awayLift_comp_ordinaryPivotMap R p q φ hφ]
  have hp :
      Spec.map (CommRingCat.ofHom φ) ≫
          standardAffineMap R N p =
        s ≫ ordinaryPSchemeMap R p q := by
    unfold s ordinaryPSchemeMap
    rw [← Category.assoc]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      awayLift_comp_ordinaryBaseMap R p q φ hφ]
  rw [hq, hp, specializedChartTransition R p q]

end

end Submission.ProjectiveSegre
