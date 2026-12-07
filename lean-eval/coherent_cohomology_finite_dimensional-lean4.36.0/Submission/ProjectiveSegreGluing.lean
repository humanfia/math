import Submission.ProjectiveSegreGeometry

open AlgebraicGeometry CategoryTheory Limits TensorProduct

namespace Submission.ProjectiveSegre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable
attribute [local instance] Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance gluingChartRingAlgebra {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  coordinateAwayAlgebra R N {j}

abbrev sourceChartRing {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :=
  chartRing R m i ⊗[R] chartRing R n j

abbrev sourceOverlapRing {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :=
  Localization.Away (sourceTransition R i j i' j')

abbrev targetOverlapRing {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :=
  Localization.Away (targetTransition R i j i' j')

noncomputable def sourceOverlapMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    sourceChartRing R i j →+* sourceOverlapRing R i j i' j' :=
  algebraMap _ _

noncomputable def targetOverlapMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R (segreDim m n) (segrePivot i j) →+*
      targetOverlapRing R i j i' j' :=
  algebraMap _ _

noncomputable def chartChangePivotMap {N : ℕ} {P : Type}
    [CommRing P] (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    chartRing R N q →+* P :=
  (MvPolynomial.eval₂Hom
      (φ.comp (algebraMap R (chartRing R N p)))
      (fun a : ChartVariable N q =>
        φ (chartCoordinate R p a) * ↑(hφ.unit⁻¹ : Pˣ))).comp
    (chartPolynomialRingEquiv R q).symm.toRingHom

lemma chartChangePivotMap_chartCoordinate {N : ℕ} {P : Type}
    [CommRing P] (p q a : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q))) :
    chartChangePivotMap R p q φ hφ (chartCoordinate R q a) =
      φ (chartCoordinate R p a) * ↑(hφ.unit⁻¹ : Pˣ) := by
  by_cases ha : a = q
  · subst a
    rw [chartCoordinate_pivot, map_one]
    exact (hφ.unit.mul_inv).symm
  · let v : ChartVariable N q := ⟨a, ha⟩
    have hcoord :
        chartCoordinate R q a =
          chartPolynomialRingEquiv R q (MvPolynomial.X v) := by
      rw [chartPolynomialRingEquiv_X]
      simp [chartCoordinate, v, ha]
    rw [hcoord]
    unfold chartChangePivotMap
    rw [RingHom.comp_apply]
    change MvPolynomial.eval₂Hom _ _
      ((chartPolynomialRingEquiv R q).symm
        (chartPolynomialRingEquiv R q (MvPolynomial.X v))) = _
    rw [RingEquiv.symm_apply_apply, MvPolynomial.eval₂Hom_X']

lemma chartChangePivotMap_algebraMap {N : ℕ} {P : Type}
    [CommRing P] (p q : Fin (N + 1))
    (φ : chartRing R N p →+* P)
    (hφ : IsUnit (φ (chartCoordinate R p q)))
    (r : R) :
    chartChangePivotMap R p q φ hφ
        ((algebraMap R (chartRing R N q)) r) =
      φ ((algebraMap R (chartRing R N p)) r) := by
  have hq :
      (algebraMap R (chartRing R N q)) r =
        chartPolynomialRingEquiv R q (MvPolynomial.C r) :=
    ((chartPolynomialAlgEquiv R q).commutes r).symm
  rw [hq]
  unfold chartChangePivotMap
  rw [RingHom.comp_apply]
  change MvPolynomial.eval₂Hom _ _
    ((chartPolynomialRingEquiv R q).symm
      (chartPolynomialRingEquiv R q (MvPolynomial.C r))) = _
  rw [RingEquiv.symm_apply_apply, MvPolynomial.eval₂Hom_C]
  rfl

noncomputable def localSegreOverlapMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    targetOverlapRing R i j i' j' →+*
      sourceOverlapRing R i j i' j' := by
  let g : chartRing R (segreDim m n) (segrePivot i j) →+*
      sourceOverlapRing R i j i' j' :=
    (sourceOverlapMap R i j i' j').comp (localSegreChartMap R i j)
  have hg :
      IsUnit (g (targetTransition R i j i' j')) := by
    change IsUnit ((sourceOverlapMap R i j i' j')
      (localSegreChartMap R i j (targetTransition R i j i' j')))
    rw [localSegreChartMap_transition]
    exact IsLocalization.Away.algebraMap_isUnit _
  exact IsLocalization.Away.lift (targetTransition R i j i' j') hg

lemma localSegreOverlapMap_algebraMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (x : chartRing R (segreDim m n) (segrePivot i j)) :
    localSegreOverlapMap R i j i' j'
        (targetOverlapMap R i j i' j' x) =
      sourceOverlapMap R i j i' j' (localSegreChartMap R i j x) := by
  let g : chartRing R (segreDim m n) (segrePivot i j) →+*
      sourceOverlapRing R i j i' j' :=
    (sourceOverlapMap R i j i' j').comp (localSegreChartMap R i j)
  have hg :
      IsUnit (g (targetTransition R i j i' j')) := by
    change IsUnit ((sourceOverlapMap R i j i' j')
      (localSegreChartMap R i j (targetTransition R i j i' j')))
    rw [localSegreChartMap_transition]
    exact IsLocalization.Away.algebraMap_isUnit _
  change (IsLocalization.Away.lift
      (targetTransition R i j i' j') hg)
      ((algebraMap _ _) x) = g x
  exact IsLocalization.Away.lift_eq _ _ _

noncomputable def targetReverseChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R (segreDim m n) (segrePivot i' j') →+*
      targetOverlapRing R i j i' j' :=
  chartChangePivotMap R (segrePivot i j) (segrePivot i' j')
    (targetOverlapMap R i j i' j') (by
      change IsUnit ((algebraMap
        (chartRing R (segreDim m n) (segrePivot i j))
        (Localization.Away (targetTransition R i j i' j')))
          (targetTransition R i j i' j'))
      exact IsLocalization.Away.algebraMap_isUnit _)

lemma localSegreChartMap_algebraMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) (r : R) :
    localSegreChartMap R i j
        ((algebraMap R
          (chartRing R (segreDim m n) (segrePivot i j))) r) =
      (algebraMap R (sourceChartRing R i j)) r := by
  change localSegrePolynomialMap R i j
      ((chartPolynomialRingEquiv R (segrePivot i j)).symm
        ((algebraMap R
          (chartRing R (segreDim m n) (segrePivot i j))) r)) =
    (algebraMap R (sourceChartRing R i j)) r
  have h :
      (chartPolynomialRingEquiv R (segrePivot i j)).symm
          ((algebraMap R
            (chartRing R (segreDim m n) (segrePivot i j))) r) =
        MvPolynomial.C r :=
    (chartPolynomialAlgEquiv R (segrePivot i j)).symm.commutes r
  rw [h]
  exact (localSegrePolynomialMap R i j).commutes r

lemma targetReverseChartMap_algebraMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) (r : R) :
    targetReverseChartMap R i j i' j'
        ((algebraMap R
          (chartRing R (segreDim m n) (segrePivot i' j'))) r) =
      (algebraMap R (targetOverlapRing R i j i' j')) r := by
  rw [targetReverseChartMap, chartChangePivotMap_algebraMap]
  rfl

noncomputable def sourceLeftMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R m i →+* sourceOverlapRing R i j i' j' :=
  (sourceOverlapMap R i j i' j').comp
    (Algebra.TensorProduct.includeLeft :
      chartRing R m i →ₐ[R] sourceChartRing R i j).toRingHom

noncomputable def sourceRightMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R n j →+* sourceOverlapRing R i j i' j' :=
  (sourceOverlapMap R i j i' j').comp
    (Algebra.TensorProduct.includeRight :
      chartRing R n j →ₐ[R] sourceChartRing R i j).toRingHom

lemma sourceTransition_eq_mul {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    sourceTransition R i j i' j' =
      (Algebra.TensorProduct.includeLeft :
        chartRing R m i →ₐ[R] sourceChartRing R i j)
          (chartCoordinate R i i') *
      (Algebra.TensorProduct.includeRight :
        chartRing R n j →ₐ[R] sourceChartRing R i j)
          (chartCoordinate R j j') := by
  simp [sourceTransition, Algebra.TensorProduct.tmul_mul_tmul]

lemma segreProductChart_preimage_opensRange {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    ((segreProductChartIso R i j).inv ≫
        (segreProductCover R m n).f (i, j)) ⁻¹ᵁ
        ((segreProductCover R m n).f (i', j')).opensRange =
      PrimeSpectrum.basicOpen (sourceTransition R i j i' j') := by
  rw [segreProductCover_opensRange, Scheme.Hom.preimage_inf]
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
  have hfst :
      ((segreProductChartIso R i j).inv ≫
          (segreProductCover R m n).f (i, j)) ≫
          pullback.fst (toSpec R m) (toSpec R n) =
        Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom :
              chartRing R m i →+*
                chartRing R m i ⊗[R] chartRing R n j)) ≫
          standardAffineMap R m i := by
    calc
      _ = (segreProductChartIso R i j).inv ≫
          (segreProductCover R m n).f (i, j) ≫
          pullback.fst (toSpec R m) (toSpec R n) :=
        Category.assoc _ _ _
      _ = _ := segreProductChartIso_inv_productCover_fst R i j
  have hsnd :
      ((segreProductChartIso R i j).inv ≫
          (segreProductCover R m n).f (i, j)) ≫
          pullback.snd (toSpec R m) (toSpec R n) =
        Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight.toRingHom :
              chartRing R n j →+*
                chartRing R m i ⊗[R] chartRing R n j)) ≫
          standardAffineMap R n j := by
    calc
      _ = (segreProductChartIso R i j).inv ≫
          (segreProductCover R m n).f (i, j) ≫
          pullback.snd (toSpec R m) (toSpec R n) :=
        Category.assoc _ _ _
      _ = _ := segreProductChartIso_inv_productCover_snd R i j
  rw [hfst, hsnd]
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage]
  rw [standardAffineMap_preimage_standardOpen,
    standardAffineMap_preimage_standardOpen]
  rw [SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen]
  have hmul :
      (Algebra.TensorProduct.includeLeftRingHom :
          chartRing R m i →+*
            chartRing R m i ⊗[R] chartRing R n j)
          (chartCoordinate R i i') *
        (Algebra.TensorProduct.includeRight.toRingHom :
          chartRing R n j →+*
            chartRing R m i ⊗[R] chartRing R n j)
          (chartCoordinate R j j') =
        sourceTransition R i j i' j' := by
    rw [sourceTransition_eq_mul]
    rfl
  have hopen :
      PrimeSpectrum.basicOpen
          ((Algebra.TensorProduct.includeLeftRingHom :
            chartRing R m i →+*
              chartRing R m i ⊗[R] chartRing R n j)
            (chartCoordinate R i i')) ⊓
        PrimeSpectrum.basicOpen
          ((Algebra.TensorProduct.includeRight.toRingHom :
            chartRing R n j →+*
              chartRing R m i ⊗[R] chartRing R n j)
            (chartCoordinate R j j')) =
        PrimeSpectrum.basicOpen (sourceTransition R i j i' j') := by
    rw [← PrimeSpectrum.basicOpen_mul, hmul]
  exact hopen

noncomputable def sourceOverlapIso {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    pullback
        ((segreProductCover R m n).f (i, j))
        ((segreProductCover R m n).f (i', j')) ≅
      Spec (CommRingCat.of (sourceOverlapRing R i j i' j')) :=
  IsOpenImmersion.isoOfRangeEq
    (pullback.fst
        ((segreProductCover R m n).f (i, j))
        ((segreProductCover R m n).f (i', j')) ≫
      (segreProductChartIso R i j).hom)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (sourceChartRing R i j)
        (sourceOverlapRing R i j i' j'))))
    (by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange]
      rw [Scheme.Hom.opensRange_comp,
        Scheme.Hom.opensRange_pullbackFst]
      rw [← Scheme.Hom.inv_preimage]
      have hloc :
          (Spec.map (CommRingCat.ofHom
            (algebraMap (sourceChartRing R i j)
              (sourceOverlapRing R i j i' j')))).opensRange =
            PrimeSpectrum.basicOpen
              (sourceTransition R i j i' j') := by
        exact Scheme.Hom.opensRange_localizationAway
          (R := CommRingCat.of (sourceChartRing R i j))
          (sourceTransition R i j i' j')
      have hbasic :
          ((segreProductChartIso R i j).inv ≫
              (segreProductCover R m n).f (i, j)) ⁻¹ᵁ
              ((segreProductCover R m n).f (i', j')).opensRange =
            (Spec.map (CommRingCat.ofHom
              (algebraMap (sourceChartRing R i j)
                (sourceOverlapRing R i j i' j')))).opensRange := by
        rw [segreProductChart_preimage_opensRange]
        exact hloc.symm
      have hopen :
          (segreProductChartIso R i j).inv ⁻¹ᵁ
              ((segreProductCover R m n).f (i, j) ⁻¹ᵁ
                ((segreProductCover R m n).f (i', j')).opensRange) =
            (Spec.map (CommRingCat.ofHom
              (algebraMap (sourceChartRing R i j)
                (sourceOverlapRing R i j i' j')))).opensRange := by
        calc
          _ = ((segreProductChartIso R i j).inv ≫
                (segreProductCover R m n).f (i, j)) ⁻¹ᵁ
              ((segreProductCover R m n).f (i', j')).opensRange :=
            (Scheme.Hom.comp_preimage _ _ _).symm
          _ = _ := hbasic
      exact congrArg TopologicalSpace.Opens.carrier hopen)

@[reassoc]
lemma sourceOverlapIso_hom_sourceOverlapMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapIso R i j i' j').hom ≫
        Spec.map (CommRingCat.ofHom
          (sourceOverlapMap R i j i' j')) =
      pullback.fst
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        (segreProductChartIso R i j).hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma standardAffineMap_preimage_opensRange {N : ℕ}
    (p q : Fin (N + 1)) :
    standardAffineMap R N p ⁻¹ᵁ
        (standardAffineMap R N q).opensRange =
      PrimeSpectrum.basicOpen (chartCoordinate R p q) := by
  rw [standardAffineMap_opensRange,
    standardAffineMap_preimage_standardOpen]

noncomputable def standardAffineOverlapIso {N : ℕ}
    (p q : Fin (N + 1)) :
    pullback (standardAffineMap R N p)
        (standardAffineMap R N q) ≅
      Spec (CommRingCat.of
        (Localization.Away (chartCoordinate R p q))) :=
  IsOpenImmersion.isoOfRangeEq
    (pullback.fst (standardAffineMap R N p)
      (standardAffineMap R N q))
    (Spec.map (CommRingCat.ofHom
      (algebraMap (chartRing R N p)
        (Localization.Away (chartCoordinate R p q)))))
    (by
      rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange]
      rw [Scheme.Hom.opensRange_pullbackFst]
      have hloc :
          (Spec.map (CommRingCat.ofHom
            (algebraMap (chartRing R N p)
              (Localization.Away (chartCoordinate R p q))))).opensRange =
            PrimeSpectrum.basicOpen (chartCoordinate R p q) := by
        exact Scheme.Hom.opensRange_localizationAway
          (R := CommRingCat.of (chartRing R N p))
          (chartCoordinate R p q)
      exact congrArg TopologicalSpace.Opens.carrier
        ((standardAffineMap_preimage_opensRange R p q).trans hloc.symm))

noncomputable def targetOverlapIso {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    pullback
        (standardAffineMap R (segreDim m n) (segrePivot i j))
        (standardAffineMap R (segreDim m n) (segrePivot i' j')) ≅
      Spec (CommRingCat.of (targetOverlapRing R i j i' j')) :=
  standardAffineOverlapIso R (segrePivot i j) (segrePivot i' j')

@[reassoc]
lemma targetOverlapIso_hom_targetOverlapMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (targetOverlapIso R i j i' j').hom ≫
        Spec.map (CommRingCat.ofHom
          (targetOverlapMap R i j i' j')) =
      pullback.fst
        (standardAffineMap R (segreDim m n) (segrePivot i j))
        (standardAffineMap R (segreDim m n) (segrePivot i' j')) := by
  change
    (standardAffineOverlapIso R (segrePivot i j) (segrePivot i' j')).hom ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap
            (chartRing R (segreDim m n) (segrePivot i j))
            (Localization.Away
              (chartCoordinate R (segrePivot i j) (segrePivot i' j'))))) =
      pullback.fst
        (standardAffineMap R (segreDim m n) (segrePivot i j))
        (standardAffineMap R (segreDim m n) (segrePivot i' j'))
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma localSegreToProjective_eq_chartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    localSegreToProjective R i j =
      (segreProductChartIso R i j).hom ≫
        Spec.map (CommRingCat.ofHom
          (localSegreChartMap R i j)) ≫
        standardAffineMap R (segreDim m n) (segrePivot i j) := by
  rfl

noncomputable def localSegreOverlapToProjective {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec (CommRingCat.of (sourceOverlapRing R i j i' j')) ⟶
      scheme R (segreDim m n) :=
  Spec.map (CommRingCat.ofHom
      (sourceOverlapMap R i j i' j')) ≫
    Spec.map (CommRingCat.ofHom
      (localSegreChartMap R i j)) ≫
    standardAffineMap R (segreDim m n) (segrePivot i j)

lemma localSegreOverlapToProjective_eq_target {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    localSegreOverlapToProjective R i j i' j' =
      Spec.map (CommRingCat.ofHom
          (localSegreOverlapMap R i j i' j')) ≫
        Spec.map (CommRingCat.ofHom
          (targetOverlapMap R i j i' j')) ≫
        standardAffineMap R (segreDim m n) (segrePivot i j) := by
  unfold localSegreOverlapToProjective
  simp only [← Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫
    standardAffineMap R (segreDim m n) (segrePivot i j))
  ext x
  exact (localSegreOverlapMap_algebraMap R i j i' j' x).symm

lemma pullbackFst_localSegreToProjective {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    pullback.fst
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        localSegreToProjective R i j =
      (sourceOverlapIso R i j i' j').hom ≫
        localSegreOverlapToProjective R i j i' j' := by
  rw [localSegreToProjective_eq_chartMap]
  unfold localSegreOverlapToProjective
  rw [sourceOverlapIso_hom_sourceOverlapMap_assoc]

lemma sourceOverlapMap_transition_eq_mul {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapMap R i j i' j')
        (sourceTransition R i j i' j') =
      sourceLeftMap R i j i' j' (chartCoordinate R i i') *
        sourceRightMap R i j i' j' (chartCoordinate R j j') := by
  calc
    _ = (sourceOverlapMap R i j i' j')
        ((Algebra.TensorProduct.includeLeft :
          chartRing R m i →ₐ[R] sourceChartRing R i j)
            (chartCoordinate R i i') *
        (Algebra.TensorProduct.includeRight :
          chartRing R n j →ₐ[R] sourceChartRing R i j)
            (chartCoordinate R j j')) :=
      congrArg (sourceOverlapMap R i j i' j')
        (sourceTransition_eq_mul R i j i' j')
    _ = _ := by rw [map_mul]; rfl

lemma sourceLeftTransition_isUnit {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    IsUnit (sourceLeftMap R i j i' j' (chartCoordinate R i i')) := by
  have hprod :
      IsUnit ((sourceOverlapMap R i j i' j')
        (sourceTransition R i j i' j')) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hunit :
      IsUnit (sourceLeftMap R i j i' j' (chartCoordinate R i i') *
        sourceRightMap R i j i' j' (chartCoordinate R j j')) :=
    sourceOverlapMap_transition_eq_mul R i j i' j' ▸ hprod
  exact (IsUnit.mul_iff.mp hunit).1

lemma sourceRightTransition_isUnit {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    IsUnit (sourceRightMap R i j i' j' (chartCoordinate R j j')) := by
  have hprod :
      IsUnit ((sourceOverlapMap R i j i' j')
        (sourceTransition R i j i' j')) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hunit :
      IsUnit (sourceLeftMap R i j i' j' (chartCoordinate R i i') *
        sourceRightMap R i j i' j' (chartCoordinate R j j')) :=
    sourceOverlapMap_transition_eq_mul R i j i' j' ▸ hprod
  exact (IsUnit.mul_iff.mp hunit).2

noncomputable def sourceLeftReverseChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R m i' →+* sourceOverlapRing R i j i' j' :=
  chartChangePivotMap R i i' (sourceLeftMap R i j i' j')
    (sourceLeftTransition_isUnit R i j i' j')

noncomputable def sourceRightReverseChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R n j' →+* sourceOverlapRing R i j i' j' :=
  chartChangePivotMap R j j' (sourceRightMap R i j i' j')
    (sourceRightTransition_isUnit R i j i' j')

noncomputable def sourceLeftReverseChartAlgHom {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R m i' →ₐ[R] sourceOverlapRing R i j i' j' where
  toRingHom := sourceLeftReverseChartMap R i j i' j'
  commutes' r := by
    change sourceLeftReverseChartMap R i j i' j'
      ((algebraMap R (chartRing R m i')) r) =
        (algebraMap R (sourceOverlapRing R i j i' j')) r
    calc
      _ = sourceLeftMap R i j i' j'
          ((algebraMap R (chartRing R m i)) r) :=
        chartChangePivotMap_algebraMap R i i'
          (sourceLeftMap R i j i' j')
          (sourceLeftTransition_isUnit R i j i' j') r
      _ = _ := by rfl

noncomputable def sourceRightReverseChartAlgHom {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    chartRing R n j' →ₐ[R] sourceOverlapRing R i j i' j' where
  toRingHom := sourceRightReverseChartMap R i j i' j'
  commutes' r := by
    change sourceRightReverseChartMap R i j i' j'
      ((algebraMap R (chartRing R n j')) r) =
        (algebraMap R (sourceOverlapRing R i j i' j')) r
    calc
      _ = sourceRightMap R i j i' j'
          ((algebraMap R (chartRing R n j)) r) :=
        chartChangePivotMap_algebraMap R j j'
          (sourceRightMap R i j i' j')
          (sourceRightTransition_isUnit R i j i' j') r
      _ = _ := by
        have hinc :
            (Algebra.TensorProduct.includeRight :
              chartRing R n j →ₐ[R] sourceChartRing R i j)
                ((algebraMap R (chartRing R n j)) r) =
              (algebraMap R (sourceChartRing R i j)) r := by
          rw [Algebra.TensorProduct.includeRight_apply,
            ← Algebra.TensorProduct.tmul_one_eq_one_tmul,
            ← Algebra.TensorProduct.algebraMap_apply]
        exact (congrArg (sourceOverlapMap R i j i' j') hinc).trans rfl

noncomputable def sourceReverseChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    sourceChartRing R i' j' →+* sourceOverlapRing R i j i' j' :=
  (Algebra.TensorProduct.lift
      (sourceLeftReverseChartAlgHom R i j i' j')
      (sourceRightReverseChartAlgHom R i j i' j')
      (fun _ _ => .all _ _)).toRingHom

lemma sourceReverseChartMap_tmul {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (x : chartRing R m i') (y : chartRing R n j') :
    sourceReverseChartMap R i j i' j' (x ⊗ₜ[R] y) =
      sourceLeftReverseChartMap R i j i' j' x *
        sourceRightReverseChartMap R i j i' j' y := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

lemma sourceReverseChartMap_algebraMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) (r : R) :
    sourceReverseChartMap R i j i' j'
        ((algebraMap R (sourceChartRing R i' j')) r) =
      (algebraMap R (sourceOverlapRing R i j i' j')) r := by
  exact (Algebra.TensorProduct.lift
    (sourceLeftReverseChartAlgHom R i j i' j')
    (sourceRightReverseChartAlgHom R i j i' j')
    (fun _ _ => .all _ _)).commutes r

lemma sourceOverlapMap_tmul {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (x : chartRing R m i) (y : chartRing R n j) :
    sourceOverlapMap R i j i' j' (x ⊗ₜ[R] y) =
      sourceLeftMap R i j i' j' x *
        sourceRightMap R i j i' j' y := by
  have h :
      x ⊗ₜ[R] y =
        (Algebra.TensorProduct.includeLeft :
          chartRing R m i →ₐ[R] sourceChartRing R i j) x *
        (Algebra.TensorProduct.includeRight :
          chartRing R n j →ₐ[R] sourceChartRing R i j) y := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  calc
    _ = sourceOverlapMap R i j i' j'
        ((Algebra.TensorProduct.includeLeft :
          chartRing R m i →ₐ[R] sourceChartRing R i j) x *
        (Algebra.TensorProduct.includeRight :
          chartRing R n j →ₐ[R] sourceChartRing R i j) y) :=
      congrArg (sourceOverlapMap R i j i' j') h
    _ = _ := by rw [map_mul]; rfl

lemma targetReverseChartMap_chartCoordinate {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (q : Fin (segreDim m n + 1)) :
    targetReverseChartMap R i j i' j'
        (chartCoordinate R (segrePivot i' j') q) =
      targetOverlapMap R i j i' j'
          (chartCoordinate R (segrePivot i j) q) *
        ↑((IsLocalization.Away.algebraMap_isUnit
          (targetTransition R i j i' j')).unit⁻¹ :
            (targetOverlapRing R i j i' j')ˣ) := by
  exact chartChangePivotMap_chartCoordinate R
    (segrePivot i j) (segrePivot i' j') q
    (targetOverlapMap R i j i' j') _

lemma sourceLeftReverseChartMap_chartCoordinate {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (a : Fin (m + 1)) :
    sourceLeftReverseChartMap R i j i' j'
        (chartCoordinate R i' a) =
      sourceLeftMap R i j i' j' (chartCoordinate R i a) *
        ↑((sourceLeftTransition_isUnit R i j i' j').unit⁻¹ :
          (sourceOverlapRing R i j i' j')ˣ) := by
  exact chartChangePivotMap_chartCoordinate R i i' a
    (sourceLeftMap R i j i' j')
    (sourceLeftTransition_isUnit R i j i' j')

lemma sourceRightReverseChartMap_chartCoordinate {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (b : Fin (n + 1)) :
    sourceRightReverseChartMap R i j i' j'
        (chartCoordinate R j' b) =
      sourceRightMap R i j i' j' (chartCoordinate R j b) *
        ↑((sourceRightTransition_isUnit R i j i' j').unit⁻¹ :
          (sourceOverlapRing R i j i' j')ˣ) := by
  exact chartChangePivotMap_chartCoordinate R j j' b
    (sourceRightMap R i j i' j')
    (sourceRightTransition_isUnit R i j i' j')

noncomputable def sourceTransitionUnit {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapRing R i j i' j')ˣ :=
  (show IsUnit ((sourceOverlapMap R i j i' j')
    (sourceTransition R i j i' j')) from
      IsLocalization.Away.algebraMap_isUnit _).unit

noncomputable def targetTransitionUnit {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (targetOverlapRing R i j i' j')ˣ :=
  (show IsUnit ((targetOverlapMap R i j i' j')
    (targetTransition R i j i' j')) from
      IsLocalization.Away.algebraMap_isUnit _).unit

lemma sourceTransitionUnit_val {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (↑(sourceTransitionUnit R i j i' j') :
      sourceOverlapRing R i j i' j') =
      sourceOverlapMap R i j i' j'
        (sourceTransition R i j i' j') := by
  let h : IsUnit ((sourceOverlapMap R i j i' j')
      (sourceTransition R i j i' j')) :=
    IsLocalization.Away.algebraMap_isUnit _
  change (↑h.unit : sourceOverlapRing R i j i' j') =
    sourceOverlapMap R i j i' j' (sourceTransition R i j i' j')
  exact h.unit_spec

lemma targetTransitionUnit_val {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (↑(targetTransitionUnit R i j i' j') :
      targetOverlapRing R i j i' j') =
      targetOverlapMap R i j i' j'
        (targetTransition R i j i' j') := by
  let h : IsUnit ((targetOverlapMap R i j i' j')
      (targetTransition R i j i' j')) :=
    IsLocalization.Away.algebraMap_isUnit _
  change (↑h.unit : targetOverlapRing R i j i' j') =
    targetOverlapMap R i j i' j' (targetTransition R i j i' j')
  exact h.unit_spec

lemma sourceTransition_units_inv {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (↑((sourceLeftTransition_isUnit R i j i' j').unit⁻¹) :
        sourceOverlapRing R i j i' j') *
      (↑((sourceRightTransition_isUnit R i j i' j').unit⁻¹) :
        sourceOverlapRing R i j i' j') =
      (↑((sourceTransitionUnit R i j i' j')⁻¹) :
          sourceOverlapRing R i j i' j') := by
  have hu :
      (sourceLeftTransition_isUnit R i j i' j').unit *
          (sourceRightTransition_isUnit R i j i' j').unit =
        sourceTransitionUnit R i j i' j' := by
    apply Units.ext
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec,
      sourceTransitionUnit_val]
    exact (sourceOverlapMap_transition_eq_mul R i j i' j').symm
  have hi := congrArg (fun z :
    (sourceOverlapRing R i j i' j')ˣ => z⁻¹) hu
  have hv := congrArg (fun z :
    (sourceOverlapRing R i j i' j')ˣ =>
      (z : sourceOverlapRing R i j i' j')) hi
  calc
    _ = (↑((sourceLeftTransition_isUnit R i j i' j').unit⁻¹ *
        (sourceRightTransition_isUnit R i j i' j').unit⁻¹) :
          sourceOverlapRing R i j i' j') :=
      (Units.val_mul _ _).symm
    _ = (↑(((sourceLeftTransition_isUnit R i j i' j').unit *
        (sourceRightTransition_isUnit R i j i' j').unit)⁻¹) :
          sourceOverlapRing R i j i' j') := by
      congr 1
      calc
        _ = (sourceRightTransition_isUnit R i j i' j').unit⁻¹ *
            (sourceLeftTransition_isUnit R i j i' j').unit⁻¹ :=
          mul_comm _ _
        _ = _ := (mul_inv_rev _ _).symm
    _ = _ := hv

lemma localSegreOverlapMap_targetUnit_inv {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    localSegreOverlapMap R i j i' j'
        (↑((targetTransitionUnit R i j i' j')⁻¹) :
          targetOverlapRing R i j i' j') =
      (↑((sourceTransitionUnit R i j i' j')⁻¹) :
        sourceOverlapRing R i j i' j') := by
  have hu :
      Units.map (localSegreOverlapMap R i j i' j').toMonoidHom
          (targetTransitionUnit R i j i' j') =
        sourceTransitionUnit R i j i' j' := by
    apply Units.ext
    change localSegreOverlapMap R i j i' j'
      (↑(targetTransitionUnit R i j i' j')) =
        ↑(sourceTransitionUnit R i j i' j')
    rw [targetTransitionUnit_val, sourceTransitionUnit_val]
    calc
      _ = sourceOverlapMap R i j i' j'
          (localSegreChartMap R i j
            (targetTransition R i j i' j')) :=
        localSegreOverlapMap_algebraMap R i j i' j'
          (targetTransition R i j i' j')
      _ = sourceOverlapMap R i j i' j'
          (sourceTransition R i j i' j') :=
        congrArg (sourceOverlapMap R i j i' j')
          (localSegreChartMap_transition R i j i' j')
      _ = _ := rfl
  have hi := congrArg (fun z :
    (sourceOverlapRing R i j i' j')ˣ => z⁻¹) hu
  have hv := congrArg (fun z :
    (sourceOverlapRing R i j i' j')ˣ =>
      (z : sourceOverlapRing R i j i' j')) hi
  exact hv

lemma targetReverseChartMap_chartCoordinate_named {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1))
    (q : Fin (segreDim m n + 1)) :
    targetReverseChartMap R i j i' j'
        (chartCoordinate R (segrePivot i' j') q) =
      targetOverlapMap R i j i' j'
          (chartCoordinate R (segrePivot i j) q) *
        (↑((targetTransitionUnit R i j i' j')⁻¹) :
          targetOverlapRing R i j i' j') := by
  have hunit :
      (↑((IsLocalization.Away.algebraMap_isUnit
          (targetTransition R i j i' j')).unit⁻¹ :
            (targetOverlapRing R i j i' j')ˣ) :
          targetOverlapRing R i j i' j') =
        (↑((targetTransitionUnit R i j i' j')⁻¹) :
          targetOverlapRing R i j i' j') := by
    congr 1
  exact (targetReverseChartMap_chartCoordinate R i j i' j' q).trans
    (congrArg
      (fun z : targetOverlapRing R i j i' j' =>
        targetOverlapMap R i j i' j'
            (chartCoordinate R (segrePivot i j) q) * z)
      hunit)

lemma localSegreOverlapMap_algebraMap_R {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) (r : R) :
    localSegreOverlapMap R i j i' j'
        ((algebraMap R (targetOverlapRing R i j i' j')) r) =
      (algebraMap R (sourceOverlapRing R i j i' j')) r := by
  calc
    _ = localSegreOverlapMap R i j i' j'
        (targetOverlapMap R i j i' j'
          ((algebraMap R
            (chartRing R (segreDim m n) (segrePivot i j))) r)) := rfl
    _ = sourceOverlapMap R i j i' j'
        (localSegreChartMap R i j
          ((algebraMap R
            (chartRing R (segreDim m n) (segrePivot i j))) r)) :=
      localSegreOverlapMap_algebraMap R i j i' j' _
    _ = sourceOverlapMap R i j i' j'
        ((algebraMap R (sourceChartRing R i j)) r) :=
      congrArg (sourceOverlapMap R i j i' j')
        (localSegreChartMap_algebraMap R i j r)
    _ = _ := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
lemma localSegreChartMap_overlap_compat {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceReverseChartMap R i j i' j').comp
        (localSegreChartMap R i' j') =
      (localSegreOverlapMap R i j i' j').comp
        (targetReverseChartMap R i j i' j') := by
  apply (RingHom.cancel_right
    (f := (chartPolynomialRingEquiv R (segrePivot i' j')).toRingHom)
    (chartPolynomialRingEquiv R (segrePivot i' j')).surjective).mp
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    have hC :
        (chartPolynomialRingEquiv R (segrePivot i' j')).toRingHom
            (MvPolynomial.C r) =
          (algebraMap R
            (chartRing R (segreDim m n) (segrePivot i' j'))) r :=
      (chartPolynomialAlgEquiv R (segrePivot i' j')).commutes r
    rw [hC]
    rw [localSegreChartMap_algebraMap,
      sourceReverseChartMap_algebraMap,
      targetReverseChartMap_algebraMap,
      localSegreOverlapMap_algebraMap_R]
  · intro v
    simp only [RingHom.comp_apply]
    have hX :
        (chartPolynomialRingEquiv R (segrePivot i' j')).toRingHom
            (MvPolynomial.X v) =
          chartCoordinate R (segrePivot i' j') v :=
      by
        rw [chartCoordinate_nonpivot R (segrePivot i' j') v]
        exact chartPolynomialRingEquiv_X R (segrePivot i' j') v
    rw [hX]
    rw [localSegreChartMap_chartCoordinate,
      sourceReverseChartMap_tmul,
      sourceLeftReverseChartMap_chartCoordinate,
      sourceRightReverseChartMap_chartCoordinate]
    rw [targetReverseChartMap_chartCoordinate_named, map_mul,
      localSegreOverlapMap_algebraMap,
      localSegreChartMap_chartCoordinate,
      localSegreOverlapMap_targetUnit_inv]
    rw [sourceOverlapMap_tmul]
    calc
      _ = (sourceLeftMap R i j i' j'
              (chartCoordinate R i ((segreCoordinateEquiv m n) v.1).1) *
            sourceRightMap R i j i' j'
              (chartCoordinate R j ((segreCoordinateEquiv m n) v.1).2)) *
          ((↑((sourceLeftTransition_isUnit R i j i' j').unit⁻¹) :
              sourceOverlapRing R i j i' j') *
            (↑((sourceRightTransition_isUnit R i j i' j').unit⁻¹) :
              sourceOverlapRing R i j i' j')) := by
        ac_rfl
      _ = _ := by rw [sourceTransition_units_inv]

end

end Submission.ProjectiveSegre
