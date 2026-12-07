import Submission.ProjectiveChartTransitionGeneric
import Submission.ProjectiveSegreGluing

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum

namespace Submission.ProjectiveSegre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Submission.ProjectiveSpace Submission.ProjectiveBaseChange

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R]

local instance chartRingAlgebraSegreTransition {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  Submission.ProjectiveSegre.chartRingAlgebra R j

lemma targetReverseChartMap_standardAffineMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom
        (targetReverseChartMap R i j i' j')) ≫
        standardAffineMap R (segreDim m n) (segrePivot i' j') =
      Spec.map (CommRingCat.ofHom
        (targetOverlapMap R i j i' j')) ≫
        standardAffineMap R (segreDim m n) (segrePivot i j) := by
  unfold targetReverseChartMap
  exact chartChangePivotMap_standardAffineMap R _ _ _ _

lemma sourceLeftReverseChartMap_standardAffineMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom
        (sourceLeftReverseChartMap R i j i' j')) ≫
        standardAffineMap R m i' =
      Spec.map (CommRingCat.ofHom
        (sourceLeftMap R i j i' j')) ≫
        standardAffineMap R m i := by
  unfold sourceLeftReverseChartMap
  exact chartChangePivotMap_standardAffineMap R _ _ _ _

lemma sourceRightReverseChartMap_standardAffineMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec.map (CommRingCat.ofHom
        (sourceRightReverseChartMap R i j i' j')) ≫
        standardAffineMap R n j' =
      Spec.map (CommRingCat.ofHom
        (sourceRightMap R i j i' j')) ≫
        standardAffineMap R n j := by
  unfold sourceRightReverseChartMap
  exact chartChangePivotMap_standardAffineMap R _ _ _ _

lemma sourceReverseChartMap_comp_includeLeft {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceReverseChartMap R i j i' j').comp
        (Algebra.TensorProduct.includeLeftRingHom :
          chartRing R m i' →+* sourceChartRing R i' j') =
      sourceLeftReverseChartMap R i j i' j' := by
  ext x
  change sourceReverseChartMap R i j i' j' (x ⊗ₜ[R] 1) =
    sourceLeftReverseChartMap R i j i' j' x
  rw [sourceReverseChartMap_tmul, map_one, mul_one]

lemma sourceReverseChartMap_comp_includeRight {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceReverseChartMap R i j i' j').comp
        (Algebra.TensorProduct.includeRight.toRingHom :
          chartRing R n j' →+* sourceChartRing R i' j') =
      sourceRightReverseChartMap R i j i' j' := by
  ext y
  change sourceReverseChartMap R i j i' j' (1 ⊗ₜ[R] y) =
    sourceRightReverseChartMap R i j i' j' y
  rw [sourceReverseChartMap_tmul, map_one, one_mul]

lemma sourceOverlapMap_comp_includeLeft {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapMap R i j i' j').comp
        (Algebra.TensorProduct.includeLeftRingHom :
          chartRing R m i →+* sourceChartRing R i j) =
      sourceLeftMap R i j i' j' := by
  rfl

lemma sourceOverlapMap_comp_includeRight {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapMap R i j i' j').comp
        (Algebra.TensorProduct.includeRight.toRingHom :
          chartRing R n j →+* sourceChartRing R i j) =
      sourceRightMap R i j i' j' := by
  rfl

noncomputable def sourceOverlapOldToProduct {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec (CommRingCat.of (sourceOverlapRing R i j i' j')) ⟶
      segreSource R m n :=
  Spec.map (CommRingCat.ofHom (sourceOverlapMap R i j i' j')) ≫
    (segreProductChartIso R i j).inv ≫
    (segreProductCover R m n).f (i, j)

noncomputable def sourceOverlapNewToProduct {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec (CommRingCat.of (sourceOverlapRing R i j i' j')) ⟶
      segreSource R m n :=
  Spec.map (CommRingCat.ofHom (sourceReverseChartMap R i j i' j')) ≫
    (segreProductChartIso R i' j').inv ≫
    (segreProductCover R m n).f (i', j')

set_option maxRecDepth 100000 in
lemma sourceOverlapOldToProduct_eq_new {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    sourceOverlapOldToProduct R i j i' j' =
      sourceOverlapNewToProduct R i j i' j' := by
  apply pullback.hom_ext
  · unfold sourceOverlapOldToProduct sourceOverlapNewToProduct
    simp only [Category.assoc,
      segreProductChartIso_inv_productCover_fst]
    rw [← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      sourceOverlapMap_comp_includeLeft]
    rw [← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      sourceReverseChartMap_comp_includeLeft]
    exact (sourceLeftReverseChartMap_standardAffineMap
      R i j i' j').symm
  · unfold sourceOverlapOldToProduct sourceOverlapNewToProduct
    simp only [Category.assoc,
      segreProductChartIso_inv_productCover_snd]
    rw [← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      sourceOverlapMap_comp_includeRight]
    rw [← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      sourceReverseChartMap_comp_includeRight]
    exact (sourceRightReverseChartMap_standardAffineMap
      R i j i' j').symm

lemma sourceOverlapIso_hom_sourceReverseChartMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    (sourceOverlapIso R i j i' j').hom ≫
        Spec.map (CommRingCat.ofHom
          (sourceReverseChartMap R i j i' j')) =
      pullback.snd
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        (segreProductChartIso R i' j').hom := by
  let q₁ :=
    (sourceOverlapIso R i j i' j').hom ≫
      Spec.map (CommRingCat.ofHom
        (sourceReverseChartMap R i j i' j')) ≫
      (segreProductChartIso R i' j').inv
  let q₂ :=
    pullback.snd
      ((segreProductCover R m n).f (i, j))
      ((segreProductCover R m n).f (i', j'))
  have hq : q₁ = q₂ := by
    apply (cancel_mono ((segreProductCover R m n).f (i', j'))).1
    calc
      q₁ ≫ (segreProductCover R m n).f (i', j') =
          (sourceOverlapIso R i j i' j').hom ≫
            sourceOverlapNewToProduct R i j i' j' := by
        rfl
      _ = (sourceOverlapIso R i j i' j').hom ≫
            sourceOverlapOldToProduct R i j i' j' :=
        congrArg
          (fun q => (sourceOverlapIso R i j i' j').hom ≫ q)
          (sourceOverlapOldToProduct_eq_new R i j i' j').symm
      _ = pullback.fst
            ((segreProductCover R m n).f (i, j))
            ((segreProductCover R m n).f (i', j')) ≫
          (segreProductCover R m n).f (i, j) := by
        unfold sourceOverlapOldToProduct
        rw [← Category.assoc, ← Category.assoc,
          sourceOverlapIso_hom_sourceOverlapMap]
        exact congrArg
          (fun q => pullback.fst
            ((segreProductCover R m n).f (i, j))
            ((segreProductCover R m n).f (i', j')) ≫ q)
          (Iso.hom_inv_id_assoc
            (segreProductChartIso R i j)
            ((segreProductCover R m n).f (i, j)))
      _ = q₂ ≫ (segreProductCover R m n).f (i', j') :=
        pullback.condition
  calc
    (sourceOverlapIso R i j i' j').hom ≫
        Spec.map (CommRingCat.ofHom
          (sourceReverseChartMap R i j i' j')) =
      q₁ ≫ (segreProductChartIso R i' j').hom := by
        unfold q₁
        let a :=
          (sourceOverlapIso R i j i' j').hom ≫
            Spec.map (CommRingCat.ofHom
              (sourceReverseChartMap R i j i' j'))
        calc
          a = a ≫ 𝟙 _ := (Category.comp_id a).symm
          _ = a ≫ ((segreProductChartIso R i' j').inv ≫
              (segreProductChartIso R i' j').hom) :=
            congrArg (fun q => a ≫ q)
              (segreProductChartIso R i' j').inv_hom_id.symm
          _ = (a ≫ (segreProductChartIso R i' j').inv) ≫
              (segreProductChartIso R i' j').hom :=
            (Category.assoc _ _ _).symm
    _ = q₂ ≫ (segreProductChartIso R i' j').hom :=
      congrArg (fun q => q ≫ (segreProductChartIso R i' j').hom) hq
    _ = _ := rfl

noncomputable def localSegreOverlapToProjectiveReverse {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    Spec (CommRingCat.of (sourceOverlapRing R i j i' j')) ⟶
      scheme R (segreDim m n) :=
  Spec.map (CommRingCat.ofHom
      (sourceReverseChartMap R i j i' j')) ≫
    Spec.map (CommRingCat.ofHom
      (localSegreChartMap R i' j')) ≫
    standardAffineMap R (segreDim m n) (segrePivot i' j')

lemma localSegreOverlapToProjectiveReverse_eq {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    localSegreOverlapToProjectiveReverse R i j i' j' =
      localSegreOverlapToProjective R i j i' j' := by
  unfold localSegreOverlapToProjectiveReverse
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    localSegreChartMap_overlap_compat]
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    targetReverseChartMap_standardAffineMap]
  exact (localSegreOverlapToProjective_eq_target R i j i' j').symm

lemma pullbackSnd_localSegreToProjective {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    pullback.snd
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        localSegreToProjective R i' j' =
      (sourceOverlapIso R i j i' j').hom ≫
        localSegreOverlapToProjective R i j i' j' := by
  rw [localSegreToProjective_eq_chartMap]
  calc
    pullback.snd
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        ((segreProductChartIso R i' j').hom ≫
          Spec.map (CommRingCat.ofHom
            (localSegreChartMap R i' j'))) ≫
        standardAffineMap R (segreDim m n) (segrePivot i' j') =
      ((pullback.snd
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        (segreProductChartIso R i' j').hom) ≫
          Spec.map (CommRingCat.ofHom
            (localSegreChartMap R i' j'))) ≫
        standardAffineMap R (segreDim m n) (segrePivot i' j') := by
      simp only [Category.assoc]
    _ = (((sourceOverlapIso R i j i' j').hom ≫
          Spec.map (CommRingCat.ofHom
            (sourceReverseChartMap R i j i' j'))) ≫
          Spec.map (CommRingCat.ofHom
            (localSegreChartMap R i' j'))) ≫
        standardAffineMap R (segreDim m n) (segrePivot i' j') :=
      congrArg
        (fun q => (q ≫ Spec.map (CommRingCat.ofHom
          (localSegreChartMap R i' j'))) ≫
          standardAffineMap R (segreDim m n) (segrePivot i' j'))
        (sourceOverlapIso_hom_sourceReverseChartMap R i j i' j').symm
    _ = (sourceOverlapIso R i j i' j').hom ≫
        localSegreOverlapToProjectiveReverse R i j i' j' := by
      rfl
    _ = (sourceOverlapIso R i j i' j').hom ≫
        localSegreOverlapToProjective R i j i' j' :=
      congrArg
        (fun q => (sourceOverlapIso R i j i' j').hom ≫ q)
        (localSegreOverlapToProjectiveReverse_eq R i j i' j')

lemma localSegreToProjective_overlap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    pullback.fst
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        localSegreToProjective R i j =
      pullback.snd
          ((segreProductCover R m n).f (i, j))
          ((segreProductCover R m n).f (i', j')) ≫
        localSegreToProjective R i' j' := by
  rw [pullbackFst_localSegreToProjective,
    pullbackSnd_localSegreToProjective]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localSegreToProjective_preimage_standardOpen {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    (i' : Fin (m + 1)) (j' : Fin (n + 1)) :
    localSegreToProjective R i j ⁻¹ᵁ
        standardOpen R (segreDim m n) (segrePivot i' j') =
      (segreProductCover R m n).f (i, j) ⁻¹ᵁ
        ((segreProductCover R m n).f (i', j')).opensRange := by
  rw [localSegreToProjective_eq_chartMap]
  rw [Scheme.Hom.comp_preimage
    (segreProductChartIso R i j).hom
    (Spec.map (CommRingCat.ofHom (localSegreChartMap R i j)) ≫
      standardAffineMap R (segreDim m n) (segrePivot i j))]
  rw [Scheme.Hom.comp_preimage
    (Spec.map (CommRingCat.ofHom (localSegreChartMap R i j)))
    (standardAffineMap R (segreDim m n) (segrePivot i j))]
  rw [standardAffineMap_preimage_standardOpen]
  rw [SpecMap_preimage_basicOpen]
  have htransition :
      (ConcreteCategory.hom
        (CommRingCat.ofHom (localSegreChartMap R i j)))
          (chartCoordinate R (segrePivot i j) (segrePivot i' j')) =
        sourceTransition R i j i' j' :=
    localSegreChartMap_transition R i j i' j'
  rw [htransition]
  have hbasic :=
    segreProductChart_preimage_opensRange R i j i' j'
  calc
    (segreProductChartIso R i j).hom ⁻¹ᵁ
        PrimeSpectrum.basicOpen (sourceTransition R i j i' j') =
      (segreProductChartIso R i j).hom ⁻¹ᵁ
        (((segreProductChartIso R i j).inv ≫
          (segreProductCover R m n).f (i, j)) ⁻¹ᵁ
            ((segreProductCover R m n).f (i', j')).opensRange) :=
      congrArg
        (fun U => (segreProductChartIso R i j).hom ⁻¹ᵁ U)
        hbasic.symm
    _ = (((segreProductChartIso R i j).hom ≫
          (segreProductChartIso R i j).inv) ≫
          (segreProductCover R m n).f (i, j)) ⁻¹ᵁ
        ((segreProductCover R m n).f (i', j')).opensRange := by
      rw [Scheme.Hom.comp_preimage]
      exact (Scheme.Hom.comp_preimage
        (segreProductChartIso R i j).hom
        (segreProductChartIso R i j).inv
        ((segreProductCover R m n).f (i, j) ⁻¹ᵁ
          ((segreProductCover R m n).f (i', j')).opensRange)).symm
    _ = (segreProductCover R m n).f (i, j) ⁻¹ᵁ
        ((segreProductCover R m n).f (i', j')).opensRange := by
      rw [(segreProductChartIso R i j).hom_inv_id]
      simp

noncomputable def segreMap (m n : ℕ) :
    segreSource R m n ⟶ scheme R (segreDim m n) :=
  Scheme.Cover.glueMorphisms (segreProductCover R m n)
    (fun ij => localSegreToProjective R ij.1 ij.2)
    (fun ij ij' => localSegreToProjective_overlap
      R ij.1 ij.2 ij'.1 ij'.2)

@[reassoc]
lemma segreProductCover_f_segreMap {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductCover R m n).f (i, j) ≫ segreMap R m n =
      localSegreToProjective R i j :=
  Scheme.Cover.ι_glueMorphisms
    (segreProductCover R m n)
    (fun ij => localSegreToProjective R ij.1 ij.2)
    (fun ij ij' => localSegreToProjective_overlap
      R ij.1 ij.2 ij'.1 ij'.2)
    (i, j)

lemma segreMap_preimage_standardOpen {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    segreMap R m n ⁻¹ᵁ
        standardOpen R (segreDim m n) (segrePivot i j) =
      ((segreProductCover R m n).f (i, j)).opensRange := by
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro x
  let ij := (segreProductCover R m n).idx x
  change Fin (m + 1) × Fin (n + 1) at ij
  obtain ⟨y, hy⟩ := (segreProductCover R m n).covers x
  change segreMap R m n x ∈
      standardOpen R (segreDim m n) (segrePivot i j) ↔
    x ∈ ((segreProductCover R m n).f (i, j)).opensRange
  rw [← hy]
  change segreMap R m n ((segreProductCover R m n).f ij y) ∈
      standardOpen R (segreDim m n) (segrePivot i j) ↔
    (segreProductCover R m n).f ij y ∈
      ((segreProductCover R m n).f (i, j)).opensRange
  have hmap :
      (segreProductCover R m n).f ij ≫ segreMap R m n =
        localSegreToProjective R ij.1 ij.2 := by
    simpa only [Prod.eta] using
      segreProductCover_f_segreMap (R := R) ij.1 ij.2
  rw [← Scheme.Hom.comp_apply, hmap]
  change y ∈ localSegreToProjective R ij.1 ij.2 ⁻¹ᵁ
      standardOpen R (segreDim m n) (segrePivot i j) ↔
    y ∈ (segreProductCover R m n).f ij ⁻¹ᵁ
      ((segreProductCover R m n).f (i, j)).opensRange
  rw [localSegreToProjective_preimage_standardOpen]
  simp only [Prod.eta]

noncomputable def segreChartRestrictIso {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    Arrow.mk (localSegreSpec R i j) ≅
      Arrow.mk
        (segreMap R m n ∣_
          standardOpen R (segreDim m n) (segrePivot i j)) := by
  let U := standardOpen R (segreDim m n) (segrePivot i j)
  let V := segreMap R m n ⁻¹ᵁ U
  let chartMap :
      pullback
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ⟶
        segreSource R m n :=
    (segreProductCover R m n).f (i, j)
  letI : IsOpenImmersion chartMap := by
    change IsOpenImmersion ((segreProductCover R m n).f (i, j))
    infer_instance
  have hPreimage : V = chartMap.opensRange :=
    segreMap_preimage_standardOpen R i j
  let rangeIso : (segreProductCover R m n).X (i, j) ≅ (V : Scheme) :=
    IsOpenImmersion.isoOfRangeEq chartMap V.ι (by
      rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.range_ι]
      exact congrArg
        (fun W : (segreSource R m n).Opens =>
          (W : Set (segreSource R m n)))
        hPreimage.symm)
  let sourceIso :
      Spec (CommRingCat.of
        (chartRing R m i ⊗[R] chartRing R n j)) ≅ (V : Scheme) :=
    (segreProductChartIso R i j).symm ≪≫ rangeIso
  let targetIso :
      Spec (CommRingCat.of
        (chartRing R (segreDim m n) (segrePivot i j))) ≅
        (U : Scheme) :=
    (standardOpenIsoSpecChart R (segreDim m n) (segrePivot i j)).symm
  refine Arrow.isoMk sourceIso targetIso ?_
  apply (cancel_mono U.ι).1
  have hrest :
      (segreMap R m n ∣_ U) ≫ U.ι =
        V.ι ≫ segreMap R m n :=
    morphismRestrict_ι _ _
  have hrange : rangeIso.hom ≫ V.ι = chartMap :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hchart : chartMap ≫ segreMap R m n =
      localSegreToProjective R i j :=
    segreProductCover_f_segreMap R i j
  have hlocal :
      (segreProductChartIso R i j).inv ≫
          localSegreToProjective R i j =
        localSegreSpec R i j ≫ targetIso.hom ≫ U.ι := by
    have hdef := localSegreToProjective_eq_chartMap R i j
    have htarget :
        targetIso.hom ≫ U.ι =
          standardAffineMap R (segreDim m n) (segrePivot i j) := rfl
    calc
      _ = (segreProductChartIso R i j).inv ≫
          ((segreProductChartIso R i j).hom ≫
            localSegreSpec R i j ≫
            standardAffineMap R (segreDim m n) (segrePivot i j)) :=
        congrArg (fun q => (segreProductChartIso R i j).inv ≫ q) hdef
      _ = localSegreSpec R i j ≫
          standardAffineMap R (segreDim m n) (segrePivot i j) := by
        simp only [Iso.inv_hom_id_assoc]
      _ = localSegreSpec R i j ≫ targetIso.hom ≫ U.ι := by
        exact (congrArg (fun q => localSegreSpec R i j ≫ q) htarget).symm
  dsimp only [sourceIso]
  change
    (((segreProductChartIso R i j).inv ≫ rangeIso.hom) ≫
        (segreMap R m n ∣_ U)) ≫ U.ι =
      (localSegreSpec R i j ≫ targetIso.hom) ≫ U.ι
  calc
    _ = (segreProductChartIso R i j).inv ≫
        (rangeIso.hom ≫
          ((segreMap R m n ∣_ U) ≫ U.ι)) := by
      simp only [Category.assoc]
    _ = (segreProductChartIso R i j).inv ≫
        (rangeIso.hom ≫ (V.ι ≫ segreMap R m n)) :=
      congrArg
        (fun q => (segreProductChartIso R i j).inv ≫
          (rangeIso.hom ≫ q)) hrest
    _ = (segreProductChartIso R i j).inv ≫
        ((rangeIso.hom ≫ V.ι) ≫ segreMap R m n) := by
      rw [Category.assoc]
    _ = (segreProductChartIso R i j).inv ≫
        (chartMap ≫ segreMap R m n) :=
      congrArg
        (fun q => (segreProductChartIso R i j).inv ≫
          (q ≫ segreMap R m n)) hrange
    _ = (segreProductChartIso R i j).inv ≫
        localSegreToProjective R i j :=
      congrArg (fun q => (segreProductChartIso R i j).inv ≫ q) hchart
    _ = (localSegreSpec R i j ≫ targetIso.hom) ≫ U.ι := by
      simpa only [Category.assoc] using hlocal

instance segreMap_restrict_standardOpen_isClosedImmersion {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    IsClosedImmersion
      (segreMap R m n ∣_
        standardOpen R (segreDim m n) (segrePivot i j)) :=
  (MorphismProperty.arrow_mk_iso_iff
    (P := @IsClosedImmersion) (segreChartRestrictIso R i j)).mp
    (localSegreSpec_isClosedImmersion R i j)

instance segreMap_isClosedImmersion (m n : ℕ) :
    IsClosedImmersion (segreMap R m n) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun k => standardOpen R (segreDim m n) k)
    (iSup_standardOpen R (segreDim m n))
  intro k
  let ij := segreCoordinateEquiv m n k
  have hk : segrePivot ij.1 ij.2 = k := by
    exact (segreCoordinateEquiv m n).symm_apply_apply k
  rw [← hk]
  infer_instance

end

end Submission.ProjectiveSegre
