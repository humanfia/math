import Submission.ProjectiveSegre

open CategoryTheory Limits AlgebraicGeometry TensorProduct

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

local instance geometryChartRingAlgebra {N : ℕ} (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  coordinateAwayAlgebra R N {j}

noncomputable def standardAffineMap (N : ℕ) (j : Fin (N + 1)) :
    Spec (CommRingCat.of (chartRing R N j)) ⟶ scheme R N :=
  (standardOpenIsoSpecChart R N j).inv ≫
    (standardOpen R N j).ι

lemma standardAffineMap_eq_awayι
    (N : ℕ) (j : Fin (N + 1)) :
    standardAffineMap R N j =
      Proj.awayι (homogeneousPieces R N)
        (coordinateProduct R N {j})
        (coordinateProduct_mem R N {j}) (by simp) :=
  standardOpenIsoSpecChart_inv_ι R N j

instance standardAffineMap_isOpenImmersion
    (N : ℕ) (j : Fin (N + 1)) :
    IsOpenImmersion (standardAffineMap R N j) :=
  IsOpenImmersion.comp _ _

lemma standardAffineMap_opensRange (N : ℕ) (j : Fin (N + 1)) :
    (standardAffineMap R N j).opensRange = standardOpen R N j := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans
    (standardOpen R N j).opensRange_ι

lemma standardAffineMap_toSpec (N : ℕ) (j : Fin (N + 1)) :
    standardAffineMap R N j ≫ toSpec R N =
      Spec.map (CommRingCat.ofHom (chartBaseMap R N j)) := by
  exact standardOpenIsoSpecChart_inv_toSpec R N j

lemma standardAffineMap_preimage_standardOpen {N : ℕ}
    (i i' : Fin (N + 1)) :
    standardAffineMap R N i ⁻¹ᵁ standardOpen R N i' =
      PrimeSpectrum.basicOpen (chartCoordinate R i i') := by
  unfold standardAffineMap
  rw [standardOpenIsoSpecChart_inv_ι]
  change
    Proj.awayι (homogeneousPieces R N)
        (coordinateProduct R N {i})
        (coordinateProduct_mem R N {i}) (by simp) ⁻¹ᵁ
      Proj.basicOpen (homogeneousPieces R N) (coordinate R N i') =
    PrimeSpectrum.basicOpen (chartCoordinate R i i')
  rw [Proj.awayι_preimage_basicOpen
    (g_deg := coordinate_mem R N i') (hm' := by simp)]
  congr 1
  by_cases h : i' = i
  · subst i'
    simp only [chartCoordinate_pivot]
    apply HomogeneousLocalization.val_injective
      (Submonoid.powers (coordinateProduct R N {i}))
    simp [HomogeneousLocalization.Away.isLocalizationElem,
      coordinateProduct_singleton]
  · rw [chartCoordinate]
    simp only [h, ↓reduceDIte]
    apply awayToLaurent_injective R N {i}
    unfold chartVariableSection
    rw [awayToLaurent_admissibleMonomial]
    unfold HomogeneousLocalization.Away.isLocalizationElem
    rw [awayToLaurent_mk]
    simp only [Finset.card_singleton, pow_one]
    unfold coordinate
    change polynomialToLaurent R N
        (MvPolynomial.monomial (Finsupp.single i' 1) 1) *
        inverseCoordinateMonomial R N {i} =
      _
    rw [polynomialToLaurent_monomial]
    unfold inverseCoordinateMonomial
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    · funext k
      by_cases hki : k = i
      · subst k
        simp [natExponentEmbedding, Finsupp.single_apply,
          supportExponent, chartAdmissibleExponent,
          chartLaurentExponent, chartExponentSum, h]
      · by_cases hki' : k = i'
        · subst k
          simp [natExponentEmbedding, Finsupp.single_apply,
            supportExponent, chartAdmissibleExponent,
            chartLaurentExponent, hki]
        · simp [natExponentEmbedding, Finsupp.single_apply,
            supportExponent, chartAdmissibleExponent,
            chartLaurentExponent, hki, Ne.symm hki']
    · simp

noncomputable abbrev standardAffineCover (N : ℕ) :
    (scheme R N).OpenCover :=
  let 𝒰 := (scheme R N).openCoverOfIsOpenCover (standardOpen R N)
    (TopologicalSpace.IsOpenCover.mk (iSup_standardOpen R N))
  𝒰.copy (Fin (N + 1))
    (fun j => Spec (CommRingCat.of (chartRing R N j)))
    (standardAffineMap R N)
    (Equiv.refl _)
    (fun j => (standardOpenIsoSpecChart R N j).symm)
    (fun _ => rfl)

@[simp]
lemma standardAffineCover_f (N : ℕ) (j : Fin (N + 1)) :
    (standardAffineCover R N).f j = standardAffineMap R N j :=
  rfl

noncomputable abbrev segreSource (m n : ℕ) : Scheme :=
  pullback (toSpec R m) (toSpec R n)

noncomputable abbrev segreProductCover (m n : ℕ) :
    (segreSource R m n).OpenCover := by
  let 𝒰 := Scheme.Pullback.openCoverOfLeftRight
    (standardAffineCover R m) (standardAffineCover R n)
    (toSpec R m) (toSpec R n)
  exact 𝒰.copy
    (Fin (m + 1) × Fin (n + 1))
    (fun ij => pullback
      (standardAffineMap R m ij.1 ≫ toSpec R m)
      (standardAffineMap R n ij.2 ≫ toSpec R n))
    (fun ij => pullback.map
      (standardAffineMap R m ij.1 ≫ toSpec R m)
      (standardAffineMap R n ij.2 ≫ toSpec R n)
      (toSpec R m) (toSpec R n)
      (standardAffineMap R m ij.1)
      (standardAffineMap R n ij.2)
      (𝟙 _) (Category.comp_id _) (Category.comp_id _))
    (Equiv.refl _)
    (fun _ => Iso.refl _)
    (fun _ => rfl)

@[simp]
lemma segreProductCover_f {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductCover R m n).f (i, j) =
      pullback.map
        (standardAffineMap R m i ≫ toSpec R m)
        (standardAffineMap R n j ≫ toSpec R n)
        (toSpec R m) (toSpec R n)
        (standardAffineMap R m i)
        (standardAffineMap R n j)
        (𝟙 _) (Category.comp_id _) (Category.comp_id _) := by
  unfold segreProductCover
  rw [Scheme.Cover.copy_f]

lemma segreProductCover_opensRange {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    ((segreProductCover R m n).f (i, j)).opensRange =
      pullback.fst (toSpec R m) (toSpec R n) ⁻¹ᵁ
          standardOpen R m i ⊓
        pullback.snd (toSpec R m) (toSpec R n) ⁻¹ᵁ
          standardOpen R n j := by
  apply TopologicalSpace.Opens.ext
  calc
    Set.range ((segreProductCover R m n).f (i, j)) =
        Set.range (pullback.map
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n)
          (toSpec R m) (toSpec R n)
          (standardAffineMap R m i)
          (standardAffineMap R n j)
          (𝟙 _) (Category.comp_id _) (Category.comp_id _)) :=
      congrArg (fun q => Set.range q.base)
        (segreProductCover_f R i j)
    _ = pullback.fst (toSpec R m) (toSpec R n) ⁻¹'
          Set.range (standardAffineMap R m i) ∩
        pullback.snd (toSpec R m) (toSpec R n) ⁻¹'
          Set.range (standardAffineMap R n j) :=
      Scheme.Pullback.range_map
        (standardAffineMap R m i ≫ toSpec R m)
        (standardAffineMap R n j ≫ toSpec R n)
        (toSpec R m) (toSpec R n)
        (standardAffineMap R m i)
        (standardAffineMap R n j)
        (𝟙 _) (Category.comp_id _) (Category.comp_id _)
    _ = pullback.fst (toSpec R m) (toSpec R n) ⁻¹'
          (standardOpen R m i : Set (scheme R m)) ∩
        pullback.snd (toSpec R m) (toSpec R n) ⁻¹'
          (standardOpen R n j : Set (scheme R n)) := by
      rw [← Scheme.Hom.coe_opensRange,
        standardAffineMap_opensRange,
        ← Scheme.Hom.coe_opensRange,
        standardAffineMap_opensRange]

noncomputable def chartPullbackSpecIso {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    pullback
        (Spec.map (CommRingCat.ofHom (chartBaseMap R m i)))
        (Spec.map (CommRingCat.ofHom (chartBaseMap R n j))) ≅
      Spec (CommRingCat.of
        (chartRing R m i ⊗[R] chartRing R n j)) := by
  exact pullbackSpecIso R (chartRing R m i) (chartRing R n j)

@[reassoc]
lemma chartPullbackSpecIso_inv_fst {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (chartPullbackSpecIso R i j).inv ≫
        pullback.fst
          (Spec.map (CommRingCat.ofHom (chartBaseMap R m i)))
          (Spec.map (CommRingCat.ofHom (chartBaseMap R n j))) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom :
          chartRing R m i →+*
            chartRing R m i ⊗[R] chartRing R n j)) := by
  unfold chartPullbackSpecIso
  exact pullbackSpecIso_inv_fst R
    (chartRing R m i) (chartRing R n j)

@[reassoc]
lemma chartPullbackSpecIso_inv_snd {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (chartPullbackSpecIso R i j).inv ≫
        pullback.snd
          (Spec.map (CommRingCat.ofHom (chartBaseMap R m i)))
          (Spec.map (CommRingCat.ofHom (chartBaseMap R n j))) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom :
          chartRing R n j →+*
            chartRing R m i ⊗[R] chartRing R n j)) := by
  unfold chartPullbackSpecIso
  exact pullbackSpecIso_inv_snd R
    (chartRing R m i) (chartRing R n j)

noncomputable def segreProductChartIso {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    pullback
        (standardAffineMap R m i ≫ toSpec R m)
        (standardAffineMap R n j ≫ toSpec R n) ≅
      Spec (CommRingCat.of
        (chartRing R m i ⊗[R] chartRing R n j)) :=
  pullback.congrHom
      (standardAffineMap_toSpec R m i)
      (standardAffineMap_toSpec R n j) ≪≫
    chartPullbackSpecIso R i j

@[reassoc]
lemma segreProductChartIso_inv_fst {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductChartIso R i j).inv ≫
        pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom :
          chartRing R m i →+*
            chartRing R m i ⊗[R] chartRing R n j)) := by
  unfold segreProductChartIso
  simp only [Iso.trans_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_fst, Category.comp_id, chartPullbackSpecIso_inv_fst]

@[reassoc]
lemma segreProductChartIso_inv_snd {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductChartIso R i j).inv ≫
        pullback.snd
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom :
          chartRing R n j →+*
            chartRing R m i ⊗[R] chartRing R n j)) := by
  unfold segreProductChartIso
  simp only [Iso.trans_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_snd, Category.comp_id, chartPullbackSpecIso_inv_snd]

@[reassoc]
lemma segreProductCover_fst {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductCover R m n).f (i, j) ≫
        pullback.fst (toSpec R m) (toSpec R n) =
      pullback.fst
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
        standardAffineMap R m i := by
  rw [segreProductCover_f]
  unfold pullback.map
  let fᵢ := standardAffineMap R m i
  let gⱼ := standardAffineMap R n j
  have hw :
      (pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ fᵢ) ≫
          toSpec R m =
        (pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ gⱼ) ≫
          toSpec R n := by
    simpa only [Category.assoc] using
      (pullback.condition :
        pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫
            (fᵢ ≫ toSpec R m) =
          pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫
            (gⱼ ≫ toSpec R n))
  exact pullback.lift_fst
    (pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ fᵢ)
    (pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ gⱼ) hw

@[reassoc]
lemma segreProductCover_snd {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductCover R m n).f (i, j) ≫
        pullback.snd (toSpec R m) (toSpec R n) =
      pullback.snd
          (standardAffineMap R m i ≫ toSpec R m)
          (standardAffineMap R n j ≫ toSpec R n) ≫
        standardAffineMap R n j := by
  rw [segreProductCover_f]
  unfold pullback.map
  let fᵢ := standardAffineMap R m i
  let gⱼ := standardAffineMap R n j
  have hw :
      (pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ fᵢ) ≫
          toSpec R m =
        (pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ gⱼ) ≫
          toSpec R n := by
    simpa only [Category.assoc] using
      (pullback.condition :
        pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫
            (fᵢ ≫ toSpec R m) =
          pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫
            (gⱼ ≫ toSpec R n))
  exact pullback.lift_snd
    (pullback.fst (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ fᵢ)
    (pullback.snd (fᵢ ≫ toSpec R m) (gⱼ ≫ toSpec R n) ≫ gⱼ) hw

@[reassoc]
lemma segreProductChartIso_inv_productCover_fst {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductChartIso R i j).inv ≫
        (segreProductCover R m n).f (i, j) ≫
        pullback.fst (toSpec R m) (toSpec R n) =
      Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom :
            chartRing R m i →+*
              chartRing R m i ⊗[R] chartRing R n j)) ≫
        standardAffineMap R m i := by
  have hcover := congrArg
    (fun q => (segreProductChartIso R i j).inv ≫ q)
    (segreProductCover_fst R i j)
  have hchart := congrArg
    (fun q => q ≫ standardAffineMap R m i)
    (segreProductChartIso_inv_fst R i j)
  calc
    _ = (segreProductChartIso R i j).inv ≫
        (pullback.fst
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n) ≫
          standardAffineMap R m i) := hcover
    _ = ((segreProductChartIso R i j).inv ≫
          pullback.fst
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n)) ≫
        standardAffineMap R m i := by
      rw [Category.assoc]
    _ = _ := hchart

@[reassoc]
lemma segreProductChartIso_inv_productCover_snd {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductChartIso R i j).inv ≫
        (segreProductCover R m n).f (i, j) ≫
        pullback.snd (toSpec R m) (toSpec R n) =
      Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight.toRingHom :
            chartRing R n j →+*
              chartRing R m i ⊗[R] chartRing R n j)) ≫
        standardAffineMap R n j := by
  have hcover := congrArg
    (fun q => (segreProductChartIso R i j).inv ≫ q)
    (segreProductCover_snd R i j)
  have hchart := congrArg
    (fun q => q ≫ standardAffineMap R n j)
    (segreProductChartIso_inv_snd R i j)
  calc
    _ = (segreProductChartIso R i j).inv ≫
        (pullback.snd
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n) ≫
          standardAffineMap R n j) := hcover
    _ = ((segreProductChartIso R i j).inv ≫
          pullback.snd
            (standardAffineMap R m i ≫ toSpec R m)
            (standardAffineMap R n j ≫ toSpec R n)) ≫
        standardAffineMap R n j := by
      rw [Category.assoc]
    _ = _ := hchart

noncomputable def localSegreToProjective {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (segreProductCover R m n).X (i, j) ⟶
      scheme R (segreDim m n) :=
  (segreProductChartIso R i j).hom ≫
    localSegreSpec R i j ≫
    (standardOpenIsoSpecChart R (segreDim m n)
      (segrePivot i j)).inv ≫
    (standardOpen R (segreDim m n) (segrePivot i j)).ι

instance productChartRing_isDomain {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    [IsDomain R] :
    IsDomain (chartRing R m i ⊗[R] chartRing R n j) :=
  (productChartPolynomialAlgEquiv R i j).toRingEquiv.isDomain_iff.mpr
    inferInstance

instance segreProductCover_isIntegral {m n : ℕ}
    (i : Fin (m + 1)) (j : Fin (n + 1))
    [IsDomain R] :
    IsIntegral ((segreProductCover R m n).X (i, j)) := by
  letI : IsIntegral
      (Spec (CommRingCat.of
        (chartRing R m i ⊗[R] chartRing R n j))) :=
    inferInstance
  exact IsIntegral.of_isIso (segreProductChartIso R i j).inv

end

end Submission.ProjectiveSegre
