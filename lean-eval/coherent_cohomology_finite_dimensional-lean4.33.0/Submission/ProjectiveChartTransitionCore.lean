import Submission.ProjectiveChartOverlap

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum

namespace Submission.ProjectiveSegre

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance chartRingAlgebraTransition {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  Submission.ProjectiveSegre.chartRingAlgebra R j

lemma chart_algebraMap_eq_fromZero {N : ℕ}
    (j : Fin (N + 1)) (r : R) :
    (algebraMap R (chartRing R N j)) r =
      HomogeneousLocalization.fromZeroRingHom (homogeneousPieces R N)
        (Submonoid.powers (coordinateProduct R N {j}))
        (⟨MvPolynomial.C r,
          MvPolynomial.isHomogeneous_C (Fin (N + 1)) r⟩ :
          homogeneousPieces R N 0) := by
  apply HomogeneousLocalization.val_injective
  rw [Algebra.algebraMap_eq_smul_one]
  rw [HomogeneousLocalization.val_smul, HomogeneousLocalization.val_one]
  rw [Algebra.smul_def]
  rw [IsScalarTower.algebraMap_apply R
    (MvPolynomial (Fin (N + 1)) R)
    (Localization (Submonoid.powers (coordinateProduct R N {j})))]
  rw [← Localization.mk_one_eq_algebraMap]
  simp only [HomogeneousLocalization.fromZeroRingHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    HomogeneousLocalization.val_mk, mul_one]
  congr 1

lemma awayMap_chartCoordinate_mul_transition {N : ℕ}
    (p q a : Fin (N + 1)) :
    HomogeneousLocalization.awayMap (homogeneousPieces R N)
          (coordinateProduct_mem R N {p}) (mul_comm _ _)
          (chartCoordinate R q a) *
        chartToHomogeneousOverlap R p q (chartCoordinate R p q) =
      chartToHomogeneousOverlap R p q (chartCoordinate R p a) := by
  rw [← isLocalizationElem_eq_chartCoordinate R q a,
    ← isLocalizationElem_eq_chartCoordinate R p q,
    ← isLocalizationElem_eq_chartCoordinate R p a]
  unfold HomogeneousLocalization.Away.isLocalizationElem
  unfold chartToHomogeneousOverlap
  rw [HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.awayMap_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul,
    Finset.card_singleton, pow_one]
  apply Localization.mk_eq_mk_iff.mpr
  rw [Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Submonoid.coe_one, one_mul, Submonoid.coe_mul]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma reverseChart_coordinate {N : ℕ} (p q a : Fin (N + 1)) :
    ordinaryHomogeneousOverlapEquiv R p q
        (chartChangePivotMap R p q
          (algebraMap (chartRing R N p)
            (Localization.Away (chartCoordinate R p q)))
          (IsLocalization.Away.algebraMap_isUnit
            (chartCoordinate R p q))
          (chartCoordinate R q a)) =
      HomogeneousLocalization.awayMap (homogeneousPieces R N)
        (coordinateProduct_mem R N {p}) (mul_comm _ _)
          (chartCoordinate R q a) := by
  rw [chartChangePivotMap_chartCoordinate, map_mul,
    ordinaryHomogeneousOverlapEquiv_algebraMap_apply]
  let u : (Localization.Away (chartCoordinate R p q))ˣ :=
    (IsLocalization.Away.algebraMap_isUnit
      (chartCoordinate R p q)).unit
  have hu :
      ordinaryHomogeneousOverlapEquiv R p q (↑u) =
        chartToHomogeneousOverlap R p q (chartCoordinate R p q) := by
    rw [show (↑u : Localization.Away (chartCoordinate R p q)) =
        (algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q)))
            (chartCoordinate R p q) by
      exact (IsLocalization.Away.algebraMap_isUnit
        (chartCoordinate R p q)).unit_spec]
    exact ordinaryHomogeneousOverlapEquiv_algebraMap_apply R p q _
  have hinv :
      ordinaryHomogeneousOverlapEquiv R p q (↑u) *
          ordinaryHomogeneousOverlapEquiv R p q (↑u⁻¹) = 1 := by
    rw [← map_mul]
    change ordinaryHomogeneousOverlapEquiv R p q
      (↑(u * u⁻¹) : Localization.Away (chartCoordinate R p q)) = 1
    have hui :
        (↑(u * u⁻¹) :
          Localization.Away (chartCoordinate R p q)) = 1 :=
      (Units.val_mul _ _).trans u.mul_inv
    rw [hui, map_one]
  calc
    chartToHomogeneousOverlap R p q (chartCoordinate R p a) *
          ordinaryHomogeneousOverlapEquiv R p q (↑u⁻¹) =
        (HomogeneousLocalization.awayMap (homogeneousPieces R N)
            (coordinateProduct_mem R N {p}) (mul_comm _ _)
            (chartCoordinate R q a) *
          chartToHomogeneousOverlap R p q (chartCoordinate R p q)) *
            ordinaryHomogeneousOverlapEquiv R p q (↑u⁻¹) := by
      rw [awayMap_chartCoordinate_mul_transition R p q a]
    _ = HomogeneousLocalization.awayMap (homogeneousPieces R N)
          (coordinateProduct_mem R N {p}) (mul_comm _ _)
          (chartCoordinate R q a) *
        (ordinaryHomogeneousOverlapEquiv R p q (↑u) *
          ordinaryHomogeneousOverlapEquiv R p q (↑u⁻¹)) := by
      rw [hu]
      ac_rfl
    _ = _ := by rw [hinv, mul_one]

lemma reverseChart_algebraMap {N : ℕ}
    (p q : Fin (N + 1)) (r : R) :
    ordinaryHomogeneousOverlapEquiv R p q
        (chartChangePivotMap R p q
          (algebraMap (chartRing R N p)
            (Localization.Away (chartCoordinate R p q)))
          (IsLocalization.Away.algebraMap_isUnit
            (chartCoordinate R p q))
          ((algebraMap R (chartRing R N q)) r)) =
      HomogeneousLocalization.awayMap (homogeneousPieces R N)
        (coordinateProduct_mem R N {p}) (mul_comm _ _)
          ((algebraMap R (chartRing R N q)) r) := by
  rw [chartChangePivotMap_algebraMap,
    ordinaryHomogeneousOverlapEquiv_algebraMap_apply]
  rw [chart_algebraMap_eq_fromZero R p r,
    chart_algebraMap_eq_fromZero R q r]
  unfold chartToHomogeneousOverlap
  rw [HomogeneousLocalization.awayMap_fromZeroRingHom,
    HomogeneousLocalization.awayMap_fromZeroRingHom]

noncomputable def reverseChartCompositeMap {N : ℕ}
    (p q : Fin (N + 1)) :
    chartRing R N q →+* homogeneousOverlapRing R p q :=
  (ordinaryHomogeneousOverlapEquiv R p q).toRingHom.comp
    (chartChangePivotMap R p q
      (algebraMap (chartRing R N p)
        (Localization.Away (chartCoordinate R p q)))
      (IsLocalization.Away.algebraMap_isUnit
        (chartCoordinate R p q)))

noncomputable def homogeneousOverlapMap {N : ℕ}
    (p q : Fin (N + 1)) :
    chartRing R N q →+* homogeneousOverlapRing R p q :=
  HomogeneousLocalization.awayMap (homogeneousPieces R N)
    (coordinateProduct_mem R N {p}) (mul_comm _ _)

lemma homogeneousOverlapMap_eq {N : ℕ}
    (p q : Fin (N + 1)) :
    homogeneousOverlapMap R p q =
      HomogeneousLocalization.awayMap (homogeneousPieces R N)
        (coordinateProduct_mem R N {p}) (mul_comm _ _) := rfl

lemma reverseChartMaps_comp_C {N : ℕ}
    (p q : Fin (N + 1)) (r : R) :
    ((reverseChartCompositeMap R p q).comp
        (chartPolynomialRingEquiv R q).toRingHom) (MvPolynomial.C r) =
      ((homogeneousOverlapMap R p q).comp
        (chartPolynomialRingEquiv R q).toRingHom) (MvPolynomial.C r) := by
  simp only [RingHom.comp_apply, reverseChartCompositeMap,
    homogeneousOverlapMap]
  have hC :
      (chartPolynomialRingEquiv R q).toRingHom (MvPolynomial.C r) =
        (algebraMap R (chartRing R N q)) r :=
    (chartPolynomialAlgEquiv R q).commutes r
  rw [hC]
  exact reverseChart_algebraMap R p q r

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma reverseChartMaps_comp_X {N : ℕ}
    (p q : Fin (N + 1)) (v : ChartVariable N q) :
    ((reverseChartCompositeMap R p q).comp
        (chartPolynomialRingEquiv R q).toRingHom) (MvPolynomial.X v) =
      ((homogeneousOverlapMap R p q).comp
        (chartPolynomialRingEquiv R q).toRingHom) (MvPolynomial.X v) := by
  simp only [RingHom.comp_apply, reverseChartCompositeMap,
    homogeneousOverlapMap]
  have hX :
      (chartPolynomialRingEquiv R q).toRingHom (MvPolynomial.X v) =
        chartVariableSection R q v :=
    chartPolynomialRingEquiv_X R q v
  rw [hX]
  rw [← chartCoordinate_nonpivot R q v]
  change ordinaryHomogeneousOverlapEquiv R p q
      (chartChangePivotMap R p q
        (algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q)))
        (IsLocalization.Away.algebraMap_isUnit
          (chartCoordinate R p q))
        (chartCoordinate R q v)) =
    HomogeneousLocalization.awayMap (homogeneousPieces R N)
      (coordinateProduct_mem R N {p}) (mul_comm _ _)
      (chartCoordinate R q v)
  exact reverseChart_coordinate R p q v

end

end Submission.ProjectiveSegre
