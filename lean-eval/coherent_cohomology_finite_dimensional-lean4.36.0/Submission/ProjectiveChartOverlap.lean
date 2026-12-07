import Submission.ProjectiveSegreGluing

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

lemma isLocalizationElem_eq_chartCoordinate {N : ℕ}
    (p q : Fin (N + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem
        (coordinateProduct_mem R N {p})
        (coordinateProduct_mem R N {q}) =
      chartCoordinate R p q := by
  by_cases h : q = p
  · subst q
    rw [chartCoordinate_pivot]
    apply (awayToLaurent_injective R N {p})
    unfold HomogeneousLocalization.Away.isLocalizationElem
    rw [awayToLaurent_mk]
    simp only [Finset.card_singleton, pow_one, map_one]
    exact coordinateMonomial_mul_inverse R N {p}
  · rw [chartCoordinate]
    simp only [h, ↓reduceDIte]
    apply (awayToLaurent_injective R N {p})
    rw [chartVariableSection, awayToLaurent_admissibleMonomial]
    unfold HomogeneousLocalization.Away.isLocalizationElem
    rw [awayToLaurent_mk]
    simp only [Finset.card_singleton, pow_one]
    rw [polynomialToLaurent_coordinateProduct, inverseCoordinateMonomial,
      AddMonoidAlgebra.single_mul_single]
    simp only [mul_one]
    congr 1
    change supportExponent N {q} + -supportExponent N {p} =
      chartLaurentExponent p (Finsupp.single ⟨q, h⟩ 1)
    have hpq : p ≠ q := fun hpq => h hpq.symm
    funext k
    by_cases hkp : k = p
    · subst k
      simp [supportExponent, chartLaurentExponent, chartExponentSum, hpq]
    · by_cases hkq : k = q
      · subst k
        simp [supportExponent, chartLaurentExponent, h]
      · simp [supportExponent, chartLaurentExponent,
          hkp, hkq]

abbrev homogeneousOverlapRing {N : ℕ} (p q : Fin (N + 1)) :=
  HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N {p} * coordinateProduct R N {q})

noncomputable def chartToHomogeneousOverlap {N : ℕ}
    (p q : Fin (N + 1)) :
    chartRing R N p →+* homogeneousOverlapRing R p q :=
  HomogeneousLocalization.awayMap (homogeneousPieces R N)
    (coordinateProduct_mem R N {q}) rfl

local instance homogeneousOverlapAlgebra {N : ℕ}
    (p q : Fin (N + 1)) :
    Algebra (chartRing R N p) (homogeneousOverlapRing R p q) :=
  (chartToHomogeneousOverlap R p q).toAlgebra

local instance homogeneousOverlapIsLocalization {N : ℕ}
    (p q : Fin (N + 1)) :
    IsLocalization.Away (chartCoordinate R p q)
      (homogeneousOverlapRing R p q) := by
  rw [← isLocalizationElem_eq_chartCoordinate R p q]
  exact HomogeneousLocalization.Away.isLocalization_mul
    (coordinateProduct_mem R N {p})
    (coordinateProduct_mem R N {q}) rfl (by simp)

noncomputable def ordinaryHomogeneousOverlapEquiv {N : ℕ}
    (p q : Fin (N + 1)) :
    Localization.Away (chartCoordinate R p q) ≃+*
      homogeneousOverlapRing R p q :=
  (Localization.algEquiv
    (Submonoid.powers (chartCoordinate R p q))
    (homogeneousOverlapRing R p q)).toRingEquiv

lemma ordinaryHomogeneousOverlapEquiv_algebraMap_apply {N : ℕ}
    (p q : Fin (N + 1)) (x : chartRing R N p) :
    ordinaryHomogeneousOverlapEquiv R p q
        ((algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q))) x) =
      chartToHomogeneousOverlap R p q x := by
  change (Localization.algEquiv
      (Submonoid.powers (chartCoordinate R p q))
      (homogeneousOverlapRing R p q))
        ((algebraMap (chartRing R N p)
          (Localization.Away (chartCoordinate R p q))) x) =
    (algebraMap (chartRing R N p) (homogeneousOverlapRing R p q)) x
  exact (Localization.algEquiv
    (Submonoid.powers (chartCoordinate R p q))
    (homogeneousOverlapRing R p q)).commutes x

end

end Submission.ProjectiveSegre
