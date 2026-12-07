import Submission.ProjectiveSpace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits Opposite Simplicial TensorProduct Module

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)
variable (A : Type) [CommRing A] (f : R →+* A)
lemma comapStructureSheaf_awayToSection_coordinateProduct
    [Algebra R A]
    (S : Finset (Fin (N + 1))) (hcard : 0 < S.card)
    (z : HomogeneousLocalization.Away (homogeneousPieces R N)
      (coordinateProduct R N S)) :
    let f := coefficientGradedMap R N A
    let hf := irrelevant_le_coefficientGradedMap R N A
    let U := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
    let V := Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)
    let hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1 := by
      intro y hy
      change y ∈ Proj.map f hf ⁻¹ᵁ U
      rw [Proj.map_preimage_basicOpen]
      rw [coefficientGradedMap_coordinateProduct R N A S]
      exact hy
    Proj.comapStructureSheaf f hf U V hUV
        ((Proj.basicOpenIsoAway (homogeneousPieces R N)
          (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard).hom z) =
      (Proj.basicOpenIsoAway (homogeneousPieces A N)
        (coordinateProduct A N S) (coordinateProduct_mem A N S) hcard).hom
          (coordinateAwayMap R N A S z) := by
  dsimp only
  rw [Proj.basicOpenIsoAway_hom, Proj.basicOpenIsoAway_hom]
  obtain ⟨n, q, hq, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (homogeneousPieces R N) (coordinateProduct_mem R N S) z
  apply Proj.ext
  funext y
  have hy : ProjectiveSpectrum.comap (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) y.1 ∈
        Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) := by
    change y.1 ∈ Proj.map (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹ᵁ
        Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
    rw [Proj.map_preimage_basicOpen]
    rw [coefficientGradedMap_coordinateProduct R N A S]
    exact y.2
  apply HomogeneousLocalization.val_injective
    y.1.asHomogeneousIdeal.toIdeal.primeCompl
  change (HomogeneousLocalization.localRingHom
      (coefficientGradedMap R N A)
      (ProjectiveSpectrum.comap (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A)
        y.1).asHomogeneousIdeal.toIdeal
      y.1.asHomogeneousIdeal.toIdeal rfl
      (((Proj.awayToSection (homogeneousPieces R N)
        (coordinateProduct R N S)).hom'
          (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
            (coordinateProduct_mem R N S) n q hq)).1
        ⟨ProjectiveSpectrum.comap (coefficientGradedMap R N A)
          (irrelevant_le_coefficientGradedMap R N A) y.1, hy⟩)).val = _
  rw [HomogeneousLocalization.val_localRingHom]
  let yR : Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S) :=
    ⟨ProjectiveSpectrum.comap (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) y.1, hy⟩
  change (Localization.localRingHom
      (ProjectiveSpectrum.comap (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A) y.1).asHomogeneousIdeal.toIdeal
      y.1.asHomogeneousIdeal.toIdeal (coefficientGradedMap R N A) rfl)
      ((((ProjectiveSpectrum.Proj.awayToSection (homogeneousPieces R N)
          (coordinateProduct R N S)).1
        (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
          (coordinateProduct_mem R N S) n q hq)).1 yR).val) =
    ((((ProjectiveSpectrum.Proj.awayToSection (homogeneousPieces A N)
          (coordinateProduct A N S)).1
        (coordinateAwayMap R N A S
          (HomogeneousLocalization.Away.mk (homogeneousPieces R N)
            (coordinateProduct_mem R N S) n q hq))).1 y).val)
  rw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [ProjectiveSpectrum.Proj.awayToSection_apply]
  rw [coordinateAwayMap_mk]
  unfold HomogeneousLocalization.Away.mk
  simp only [HomogeneousLocalization.val_mk, Localization.mk_eq_mk'_apply]
  rw [IsLocalization.map_mk', Localization.localRingHom_mk', IsLocalization.map_mk']
  congr 1
  simp [coefficientGradedMap]
  exact congrArg (fun z => z ^ n)
    (coefficientGradedMap_coordinateProduct R N A S)

set_option maxHeartbeats 2000000 in
lemma basicOpenZeroAway_mapTwistSectionsOn (d : ℤ)
    [Algebra R A]
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    let f := coefficientGradedMap R N A
    let hf := irrelevant_le_coefficientGradedMap R N A
    let U := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
    let V := Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)
    let hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1 := by
      intro y hy
      change y ∈ Proj.map f hf ⁻¹ᵁ U
      rw [Proj.map_preimage_basicOpen]
      rw [coefficientGradedMap_coordinateProduct R N A S]
      exact hy
    basicOpenZeroAway A N d S i hi hcard
        (mapTwistSectionsOn f hf d U V hUV s) =
      coordinateAwayMap R N A S
        (basicOpenZeroAway R N d S i hi hcard s) := by
  dsimp only
  let targetIso := Proj.basicOpenIsoAway (homogeneousPieces A N)
    (coordinateProduct A N S) (coordinateProduct_mem A N S) hcard
  apply targetIso.commRingCatIsoToRingEquiv.injective
  change targetIso.hom
      ((Proj.basicOpenIsoAway (homogeneousPieces A N)
        (coordinateProduct A N S) (coordinateProduct_mem A N S) hcard).inv
          (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
            (homogeneousPieces A N)
            (op (Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)))
            (Submission.ProjectiveTwist.trivializeLinearEquiv
              (homogeneousPieces A N) d (coordinate A N i)
              (coordinate_mem A N i) _
              (mapTwistSectionsOn (coefficientGradedMap R N A)
                (irrelevant_le_coefficientGradedMap R N A) d _ _ _ s)))) = _
  rw [targetIso.inv_hom_id_apply]
  have hcoord : coefficientGradedMap R N A (coordinate R N i) =
      coordinate A N i := by
    simp [coefficientGradedMap, coordinate]
  let U := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
  let V := Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)
  have hUV : V.1 ⊆ ProjectiveSpectrum.comap (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹' U.1 := by
    intro y hy
    change y ∈ Proj.map (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹ᵁ U
    rw [Proj.map_preimage_basicOpen]
    rw [coefficientGradedMap_coordinateProduct R N A S]
    exact hy
  have hU : U ≤ Proj.basicOpen (homogeneousPieces R N) (coordinate R N i) := by
    dsimp only [U]
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have hV : V ≤ Proj.basicOpen (homogeneousPieces A N)
      (coefficientGradedMap R N A (coordinate R N i)) := by
    rw [hcoord]
    dsimp only [V]
    rw [basicOpen_coordinateProduct]
    exact iInf_le_of_le i (iInf_le_of_le hi le_rfl)
  have htriv := mapTwistSectionsOn_trivialize
    (coefficientGradedMap R N A) (irrelevant_le_coefficientGradedMap R N A)
      d (coordinate R N i) (coordinate_mem R N i) U V hUV hU hV s
  rw [show Submission.ProjectiveTwist.trivializeLinearEquiv
      (homogeneousPieces A N) d (coordinate A N i) (coordinate_mem A N i) _
        (mapTwistSectionsOn (coefficientGradedMap R N A)
          (irrelevant_le_coefficientGradedMap R N A) d U V hUV s) =
      mapTwistSectionsOn (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A) 0 U V hUV
          (Submission.ProjectiveTwist.trivializeLinearEquiv
            (homogeneousPieces R N) d (coordinate R N i)
              (coordinate_mem R N i) hU s) by
        simpa only [hcoord] using htriv]
  rw [mapTwistSectionsOn_zero]
  dsimp only [basicOpenZeroAway]
  let sourceIso := Proj.basicOpenIsoAway (homogeneousPieces R N)
    (coordinateProduct R N S) (coordinateProduct_mem R N S) hcard
  let sourceZero := Submission.ProjectiveTwist.zeroSectionsLinearEquiv
    (homogeneousPieces R N) (op U)
      (Submission.ProjectiveTwist.trivializeLinearEquiv
        (homogeneousPieces R N) d (coordinate R N i)
          (coordinate_mem R N i) hU s)
  change Proj.comapStructureSheaf (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) U V hUV sourceZero =
    targetIso.hom (coordinateAwayMap R N A S (sourceIso.inv sourceZero))
  rw [← comapStructureSheaf_awayToSection_coordinateProduct R N A S hcard]
  rw [sourceIso.inv_hom_id_apply]

set_option maxHeartbeats 2000000 in
lemma basicOpenSectionsAddEquiv_mapTwistSectionsOn (d : ℤ)
    [Algebra R A]
    (S : Finset (Fin (N + 1))) (i : Fin (N + 1)) (hi : i ∈ S)
    (hcard : 0 < S.card)
    (s : Submission.ProjectiveTwist.Sections (homogeneousPieces R N) d
      (op (Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)))) :
    let f := coefficientGradedMap R N A
    let hf := irrelevant_le_coefficientGradedMap R N A
    let U := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
    let V := Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)
    let hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1 := by
      intro y hy
      change y ∈ Proj.map f hf ⁻¹ᵁ U
      rw [Proj.map_preimage_basicOpen]
      rw [coefficientGradedMap_coordinateProduct R N A S]
      exact hy
    basicOpenSectionsAddEquiv A N d S i hi hcard
        (mapTwistSectionsOn f hf d U V hUV s) =
      Finsupp.mapRange (algebraMap R A) (map_zero (algebraMap R A))
        (basicOpenSectionsAddEquiv R N d S i hi hcard s) := by
  dsimp only
  change shiftAdmissibleFinsuppLinearEquiv A N d S i hi
      (awayAdmissibleLinearEquiv A N S
        (basicOpenZeroAway A N d S i hi hcard
          (mapTwistSectionsOn (coefficientGradedMap R N A)
            (irrelevant_le_coefficientGradedMap R N A) d _ _ _ s))) = _
  rw [basicOpenZeroAway_mapTwistSectionsOn R N A d S i hi hcard s]
  rw [awayAdmissibleLinearEquiv_coefficientMap R N A S]
  ext e
  simp [shiftAdmissibleFinsuppLinearEquiv_apply]
  change (algebraMap R A) _ = (algebraMap R A)
    (shiftAdmissibleFinsuppLinearEquiv R N d S i hi
      (awayAdmissibleLinearEquiv R N S
        (basicOpenZeroAway R N d S i hi hcard s)) e)
  rw [shiftAdmissibleFinsuppLinearEquiv_apply]

lemma coefficient_standardIntersection (d : ℤ) (p : ℕ)
    [Algebra R A]
    (x : Fin (p + 1) → Fin (N + 1))
    (s : (twist R N d).presheaf.obj
      (op (Submission.Cech.cechIntersection (standardOpen R N) x))) :
    let f := coefficientGradedMap R N A
    let hf := irrelevant_le_coefficientGradedMap R N A
    let U := Submission.Cech.cechIntersection (standardOpen R N) x
    let V := Submission.Cech.cechIntersection (standardOpen A N) x
    let hUV : V.1 ⊆ ProjectiveSpectrum.comap f hf ⁻¹' U.1 := by
      intro y hy
      dsimp only [U, V] at hy ⊢
      rw [standardIntersection_eq_basicOpen R N p x]
      rw [standardIntersection_eq_basicOpen A N p x] at hy
      change y ∈ Proj.map f hf ⁻¹ᵁ
        Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N (Finset.univ.image x))
      rw [Proj.map_preimage_basicOpen]
      rw [show f (coordinateProduct R N (Finset.univ.image x)) =
        coordinateProduct A N (Finset.univ.image x) from
          coefficientGradedMap_coordinateProduct R N A _]
      exact hy
    standardIntersectionSectionsAddEquiv A N d p x
        (mapTwistSectionsOn f hf d U V hUV s) =
      Finsupp.mapRange (algebraMap R A) (map_zero (algebraMap R A))
        (standardIntersectionSectionsAddEquiv R N d p x s) := by
  dsimp only
  let S := Finset.univ.image x
  let U := Submission.Cech.cechIntersection (standardOpen R N) x
  let V := Submission.Cech.cechIntersection (standardOpen A N) x
  let U' := Proj.basicOpen (homogeneousPieces R N) (coordinateProduct R N S)
  let V' := Proj.basicOpen (homogeneousPieces A N) (coordinateProduct A N S)
  have hU : U = U' := standardIntersection_eq_basicOpen R N p x
  have hV : V = V' := standardIntersection_eq_basicOpen A N p x
  have hi : x 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨x 0, hi⟩
  have hUV : V.1 ⊆ ProjectiveSpectrum.comap (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹' U.1 := by
    intro y hy
    rw [hU]
    rw [hV] at hy
    change y ∈ Proj.map (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹ᵁ U'
    rw [Proj.map_preimage_basicOpen]
    rw [coefficientGradedMap_coordinateProduct R N A S]
    exact hy
  have hUV' : V'.1 ⊆ ProjectiveSpectrum.comap (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹' U'.1 := by
    intro y hy
    change y ∈ Proj.map (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹ᵁ U'
    rw [Proj.map_preimage_basicOpen]
    rw [coefficientGradedMap_coordinateProduct R N A S]
    exact hy
  let sR := ((twist R N d).sheaf.obj.mapIso
    (eqToIso hU.symm).op).hom s
  let sA := ((twist A N d).sheaf.obj.mapIso
    (eqToIso hV.symm).op).hom
      (mapTwistSectionsOn (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A) d U V hUV s)
  have hsA : sA = mapTwistSectionsOn (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) d U' V' hUV' sR := by
    apply Subtype.ext
    funext y
    rfl
  change basicOpenSectionsAddEquiv A N d S (x 0) hi hcard sA =
    Finsupp.mapRange (algebraMap R A) (map_zero (algebraMap R A))
      (basicOpenSectionsAddEquiv R N d S (x 0) hi hcard sR)
  rw [hsA]
  exact basicOpenSectionsAddEquiv_mapTwistSectionsOn
    R N A d S (x 0) hi hcard sR
noncomputable def twistCechCoefficientPiMap (d : ℤ) (degree : ℕ) :
    ((x : Fin (degree + 1) → Fin (N + 1)) →
      admissibleDegreeIndex N d (Finset.univ.image x) →₀ R) →ₛₗ[f]
    ((x : Fin (degree + 1) → Fin (N + 1)) →
      admissibleDegreeIndex N d (Finset.univ.image x) →₀ A) where
  toFun b x := Finsupp.mapRange.linearMap f.toSemilinearMap (b x)
  map_add' b c := by ext x e; simp
  map_smul' r b := by ext x e; simp

noncomputable def twistCechCoefficientMapX (d : ℤ) (degree : ℕ) :
    (twistCechComplex R N d).X degree →ₛₗ[f]
      (twistCechComplex A N d).X degree :=
  (twistCechXDegreeIso A N d degree).inv.hom.comp
    ((twistCechCoefficientPiMap R N A f d degree).comp
      (twistCechXDegreeIso R N d degree).hom.hom)

lemma twistCechCoefficientMapX_coeff (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree)
    (x : Fin (degree + 1) → Fin (N + 1))
    (e : admissibleDegreeIndex N d (Finset.univ.image x)) :
    (twistCechXDegreeIso A N d degree).hom
      (twistCechCoefficientMapX R N A f d degree b) x e =
      f ((twistCechXDegreeIso R N d degree).hom b x e) := by
  simp [twistCechCoefficientMapX, twistCechCoefficientPiMap]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechCoefficientMapX_d (d : ℤ) (p q : ℕ)
    (hpq : (ComplexShape.up ℕ).Rel p q) :
    ∀ b : (twistCechComplex R N d).X p,
      twistCechCoefficientMapX R N A f d q
          ((twistCechComplex R N d).d p q b) =
        (twistCechComplex A N d).d p q
          (twistCechCoefficientMapX R N A f d p b) := by
  rw [ComplexShape.up_Rel] at hpq
  subst q
  intro b
  apply (twistCechXDegreeIso A N d (p + 1)).toLinearEquiv.injective
  ext x e
  change (twistCechXDegreeIso A N d (p + 1)).hom
      (twistCechCoefficientMapX R N A f d (p + 1)
        ((twistCechComplex R N d).d p (p + 1) b)) x e =
    (twistCechXDegreeIso A N d (p + 1)).hom
      ((twistCechComplex A N d).d p (p + 1)
        (twistCechCoefficientMapX R N A f d p b)) x e
  rw [twistCechCoefficientMapX_coeff]
  rw [twistCechComplex_d_apply, map_sum]
  rw [twistCechComplex_d_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  congr 1
  simp only [faceCoefficient]
  split_ifs
  · rw [twistCechCoefficientMapX_coeff]
  · simp

noncomputable def twistCechCoefficientComplexHom (d : ℤ) :
    twistCechComplexAddCommGrp R N d ⟶ twistCechComplexAddCommGrp A N d where
  f degree := AddCommGrpCat.ofHom
    (twistCechCoefficientMapX R N A f d degree).toAddHom
  comm' p q := by
    intro hpq
    apply ConcreteCategory.hom_ext
    intro b
    change (twistCechComplex A N d).d p q
        (twistCechCoefficientMapX R N A f d p b) =
      twistCechCoefficientMapX R N A f d q
        ((twistCechComplex R N d).d p q b)
    exact (twistCechCoefficientMapX_d R N A f d p q hpq b).symm

lemma coefficientStandardIntersection_le [Algebra R A] (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    (Submission.Cech.cechIntersection (standardOpen A N) x).1 ⊆
      ProjectiveSpectrum.comap (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A) ⁻¹'
          (Submission.Cech.cechIntersection (standardOpen R N) x).1 := by
  intro y hy
  rw [standardIntersection_eq_basicOpen R N p x]
  rw [standardIntersection_eq_basicOpen A N p x] at hy
  change y ∈ Proj.map (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) ⁻¹ᵁ
        Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N (Finset.univ.image x))
  rw [Proj.map_preimage_basicOpen]
  rw [coefficientGradedMap_coordinateProduct R N A]
  exact hy

lemma localizationProjMap_preimage_standardIntersection (r : R)
    (p : ℕ) (x : Fin (p + 1) → Fin (N + 1)) :
    localizationProjMap R N r ⁻¹ᵁ
        Submission.Cech.cechIntersection (standardOpen R N) x =
      Submission.Cech.cechIntersection
        (standardOpen (Localization.Away r) N) x := by
  ext y
  change y ∈ (localizationProjMap R N r).base ⁻¹'
      (↑(⨅ i, standardOpen R N (x i)) : Set _) ↔
    y ∈ (↑(⨅ i, standardOpen (Localization.Away r) N (x i)) : Set _)
  rw [Opens.coe_iInf, Opens.coe_iInf]
  simp only [Set.mem_preimage, Set.mem_iInter]
  constructor
  · intro hy i
    have hi : y ∈ localizationProjMap R N r ⁻¹ᵁ
        standardOpen R N (x i) := hy i
    rw [localizationProjMap_preimage_standardOpen] at hi
    exact hi
  · intro hy i
    have hi : y ∈ localizationProjMap R N r ⁻¹ᵁ
        standardOpen R N (x i) := by
      rw [localizationProjMap_preimage_standardOpen]
      exact hy i
    exact hi

lemma localizationProjMap_image_le_of_le_preimage (r : R)
    (U : (scheme R N).Opens)
    (V : (scheme (Localization.Away r) N).Opens)
    (hUV : V ≤ localizationProjMap R N r ⁻¹ᵁ U) :
    localizationProjMap R N r ''ᵁ V ≤ U := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hUV hx

noncomputable def localizationTwistRestrictionOn (r : R) (d : ℤ)
    (U : (scheme R N).Opens)
    (V : (scheme (Localization.Away r) N).Opens)
    (hUV : V ≤ localizationProjMap R N r ⁻¹ᵁ U) :
    Γ(twist R N d, U) →+ Γ(twist (Localization.Away r) N d, V) where
  toFun s := localizationTwistSections R N r d V
    (ConcreteCategory.hom
      ((twist R N d).restrictAppIso (localizationProjMap R N r) V).inv
        ((twist R N d).presheaf.map
          (homOfLE
            (localizationProjMap_image_le_of_le_preimage R N r U V hUV)).op s))
  map_zero' := by simp
  map_add' s t := by simp

lemma localizationTwistRestrictionOn_eq_mapTwistSectionsOn
    (r : R) (d : ℤ) (U : (scheme R N).Opens)
    (V : (scheme (Localization.Away r) N).Opens)
    (hUV : V ≤ localizationProjMap R N r ⁻¹ᵁ U)
    (s : Γ(twist R N d, U)) :
    localizationTwistRestrictionOn R N r d U V hUV s =
      mapTwistSectionsOn
        (coefficientGradedMap R N (Localization.Away r))
        (irrelevant_le_coefficientGradedMap R N (Localization.Away r))
        d U V hUV s := by
  apply Subtype.ext
  funext p
  change (algebraMap
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)) _ = _
  rfl

noncomputable def geometricStandardCechRestrictionPi [Algebra R A]
    (d : ℤ) (p : ℕ) :
    (∀ x : Fin (p + 1) → Fin (N + 1),
      ((twist R N d).presheaf.obj
        (op (Submission.Cech.cechIntersection (standardOpen R N) x)) : Type)) →+
    (∀ x : Fin (p + 1) → Fin (N + 1),
      ((twist A N d).presheaf.obj
        (op (Submission.Cech.cechIntersection (standardOpen A N) x)) : Type)) :=
  AddMonoidHom.pi fun x =>
    (mapTwistSectionsOn (coefficientGradedMap R N A)
      (irrelevant_le_coefficientGradedMap R N A) d
      (Submission.Cech.cechIntersection (standardOpen R N) x)
      (Submission.Cech.cechIntersection (standardOpen A N) x)
      (coefficientStandardIntersection_le R N A p x)).comp
        (Pi.evalAddMonoidHom (fun x : Fin (p + 1) → Fin (N + 1) =>
          ((twist R N d).presheaf.obj
            (op (Submission.Cech.cechIntersection
              (standardOpen R N) x)) : Type)) x)

noncomputable def geometricStandardCechRestrictionX [Algebra R A]
    (d : ℤ) (p : ℕ) :
    ((standardCechComplex R N (twist R N d)).X p : AddCommGrpCat.{0}) →+
      ((standardCechComplex A N (twist A N d)).X p : AddCommGrpCat.{0}) :=
  (standardCechCochainAddEquiv A N d p).symm.toAddMonoidHom.comp
    ((geometricStandardCechRestrictionPi R N A d p).comp
      (standardCechCochainAddEquiv R N d p).toAddMonoidHom)

lemma geometricStandardCechRestrictionX_apply [Algebra R A]
    (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    standardCechCochainAddEquiv A N d p
        (geometricStandardCechRestrictionX R N A d p b) x =
      mapTwistSectionsOn (coefficientGradedMap R N A)
        (irrelevant_le_coefficientGradedMap R N A) d
        (Submission.Cech.cechIntersection (standardOpen R N) x)
        (Submission.Cech.cechIntersection (standardOpen A N) x)
        (coefficientStandardIntersection_le R N A p x)
        (standardCechCochainAddEquiv R N d p b x) := by
  change standardCechCochainAddEquiv A N d p
      ((standardCechCochainAddEquiv A N d p).symm
        (geometricStandardCechRestrictionPi R N A d p
          (standardCechCochainAddEquiv R N d p b))) x = _
  rw [AddEquiv.apply_symm_apply]
  rfl

lemma geometricStandardCechRestrictionX_localization_apply
    (r : R) (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    standardCechCochainAddEquiv (Localization.Away r) N d p
        (geometricStandardCechRestrictionX R N (Localization.Away r) d p b) x =
      localizationTwistRestrictionOn R N r d
        (Submission.Cech.cechIntersection (standardOpen R N) x)
        (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x)
        (by rw [← localizationProjMap_preimage_standardIntersection R N r p x])
        (standardCechCochainAddEquiv R N d p b x) := by
  rw [geometricStandardCechRestrictionX_apply]
  rw [localizationTwistRestrictionOn_eq_mapTwistSectionsOn]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma geometricStandardCechRestrictionX_coefficient [Algebra R A]
    (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p) :
    (standardTwistCechXIso A N d p).hom
        (geometricStandardCechRestrictionX R N A d p b) =
      twistCechCoefficientMapX R N A (algebraMap R A) d p
        ((standardTwistCechXIso R N d p).hom b) := by
  apply (twistCechLaurentDegreeAddEquiv A N d p).injective
  funext x
  ext e
  rw [standardTwistCechXIso_hom_apply]
  change standardIntersectionSectionsAddEquiv A N d p x
      (standardCechCochainAddEquiv A N d p
        (geometricStandardCechRestrictionX R N A d p b) x) e =
    (twistCechXDegreeIso A N d p).hom
      (twistCechCoefficientMapX R N A (algebraMap R A) d p
        ((standardTwistCechXIso R N d p).hom b)) x e
  rw [geometricStandardCechRestrictionX_apply]
  rw [twistCechCoefficientMapX_coeff]
  have htarget := congrArg (fun z => z e)
    (coefficient_standardIntersection R N A d p x
      (standardCechCochainAddEquiv R N d p b x))
  have hsource := congrArg (fun z => z x e)
    (standardTwistCechXIso_hom_apply R N d p b)
  change (twistCechXDegreeIso R N d p).hom
      ((standardTwistCechXIso R N d p).hom b) x e =
    standardIntersectionSectionsAddEquiv R N d p x
      (standardCechCochainAddEquiv R N d p b x) e at hsource
  rw [hsource]
  simpa only [Finsupp.mapRange_apply] using htarget

noncomputable def standardTwistCechRestrictionTransport [Algebra R A]
    (d : ℤ) :
    standardCechComplex R N (twist R N d) ⟶
      standardCechComplex A N (twist A N d) :=
  (standardTwistCechComplexIso R N d).hom ≫
    twistCechCoefficientComplexHom R N A (algebraMap R A) d ≫
      (standardTwistCechComplexIso A N d).inv

lemma geometricStandardCechRestrictionX_eq_transport [Algebra R A]
    (d : ℤ) (p : ℕ) :
    AddCommGrpCat.ofHom (geometricStandardCechRestrictionX R N A d p) =
      (standardTwistCechRestrictionTransport R N A d).f p := by
  apply ConcreteCategory.hom_ext
  intro b
  change geometricStandardCechRestrictionX R N A d p b =
    (standardTwistCechXIso A N d p).inv
      (twistCechCoefficientMapX R N A (algebraMap R A) d p
        ((standardTwistCechXIso R N d p).hom b))
  apply ((standardTwistCechXIso A N d p).addCommGroupIsoToAddEquiv).injective
  change (standardTwistCechXIso A N d p).hom
      (geometricStandardCechRestrictionX R N A d p b) =
    (standardTwistCechXIso A N d p).hom
      ((standardTwistCechXIso A N d p).inv
        (twistCechCoefficientMapX R N A (algebraMap R A) d p
          ((standardTwistCechXIso R N d p).hom b)))
  rw [geometricStandardCechRestrictionX_coefficient]
  rw [(standardTwistCechXIso A N d p).inv_hom_id_apply]

noncomputable def geometricStandardCechRestriction [Algebra R A]
    (d : ℤ) :
    standardCechComplex R N (twist R N d) ⟶
      standardCechComplex A N (twist A N d) where
  f p := AddCommGrpCat.ofHom (geometricStandardCechRestrictionX R N A d p)
  comm' p q hpq := by
    calc
      AddCommGrpCat.ofHom (geometricStandardCechRestrictionX R N A d p) ≫
          (standardCechComplex A N (twist A N d)).d p q =
        (standardTwistCechRestrictionTransport R N A d).f p ≫
          (standardCechComplex A N (twist A N d)).d p q :=
            congrArg
              (fun k => k ≫ (standardCechComplex A N (twist A N d)).d p q)
              (geometricStandardCechRestrictionX_eq_transport R N A d p)
      _ = (standardCechComplex R N (twist R N d)).d p q ≫
          (standardTwistCechRestrictionTransport R N A d).f q :=
        (standardTwistCechRestrictionTransport R N A d).comm p q
      _ = (standardCechComplex R N (twist R N d)).d p q ≫
          AddCommGrpCat.ofHom (geometricStandardCechRestrictionX R N A d q) :=
            congrArg
              (fun k => (standardCechComplex R N (twist R N d)).d p q ≫ k)
              (geometricStandardCechRestrictionX_eq_transport R N A d q).symm

lemma geometricStandardCechRestriction_eq_transport [Algebra R A]
    (d : ℤ) :
    geometricStandardCechRestriction R N A d =
      standardTwistCechRestrictionTransport R N A d := by
  apply HomologicalComplex.Hom.ext
  funext p
  exact geometricStandardCechRestrictionX_eq_transport R N A d p

lemma geometricStandardCechRestriction_homologyMap [Algebra R A]
    (d : ℤ) (degree : ℕ) :
    HomologicalComplex.homologyMap
        (geometricStandardCechRestriction R N A d) degree =
      HomologicalComplex.homologyMap
        (standardTwistCechRestrictionTransport R N A d) degree := by
  rw [geometricStandardCechRestriction_eq_transport]

lemma geometricStandardCechRestriction_coefficient [Algebra R A]
    (d : ℤ) :
    geometricStandardCechRestriction R N A d ≫
        (standardTwistCechComplexIso A N d).hom =
      (standardTwistCechComplexIso R N d).hom ≫
        twistCechCoefficientComplexHom R N A (algebraMap R A) d := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro b
  change (standardTwistCechXIso A N d p).hom
      (geometricStandardCechRestrictionX R N A d p b) = _
  rw [geometricStandardCechRestrictionX_coefficient]
  rfl

lemma cechComplexMap_comp {T : Type} [TopologicalSpace T]
    {κ : Type} (U : κ → Opens T)
    {F G H : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}}
    (g : F ⟶ G) (h : G ⟶ H) :
    Submission.Cech.complexMap U g ≫ Submission.Cech.complexMap U h =
      Submission.Cech.complexMap U (g ≫ h) := by
  exact ((CategoryTheory.cechComplexFunctor U).map_comp g.hom h.hom).symm

lemma cechComplexMap_id {T : Type} [TopologicalSpace T]
    {κ : Type} (U : κ → Opens T)
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    Submission.Cech.complexMap U (𝟙 F) = 𝟙 _ := by
  exact (CategoryTheory.cechComplexFunctor U).map_id F.obj

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def finCoverRestrictionComplexHom
    {T : Type} [TopologicalSpace T] {m : ℕ}
    (V W : Fin m → Opens T) (h : ∀ i, W i ≤ V i)
    (P : (Opens T)ᵒᵖ ⥤ AddCommGrpCat.{0}) :
    Submission.Cech.complex V P ⟶ Submission.Cech.complex W P where
  f p := AddCommGrpCat.ofHom
    { toFun := Submission.Cech.finCoverRestrict V W h P p
      map_zero' := by
        apply (Submission.Cech.cechCochainEquiv W P p).injective
        funext x
        rw [Submission.Cech.finCoverRestrict_components]
        rw [Submission.Cech.cechCochainEquiv_zero,
          Submission.Cech.cechCochainEquiv_zero]
        simp
      map_add' := by
        intro a b
        have hadd (U : Fin m → Opens T)
            (c e : (Submission.Cech.complex U P).X p)
            (x : Fin (p + 1) → Fin m) :
            Submission.Cech.cechCochainEquiv U P p (c + e) x =
              Submission.Cech.cechCochainEquiv U P p c x +
                Submission.Cech.cechCochainEquiv U P p e x := by
          rw [Submission.Cech.cechCochainEquiv_apply,
            Submission.Cech.cechCochainEquiv_apply,
            Submission.Cech.cechCochainEquiv_apply]
          simp
        apply (Submission.Cech.cechCochainEquiv W P p).injective
        funext x
        rw [Submission.Cech.finCoverRestrict_components, hadd, map_add,
          hadd, Submission.Cech.finCoverRestrict_components,
          Submission.Cech.finCoverRestrict_components] }
  comm' p q hpq := by
    rw [ComplexShape.up_Rel] at hpq
    subst q
    apply ConcreteCategory.hom_ext
    intro z
    apply (Submission.Cech.cechCochainEquiv W P (p + 1)).injective
    funext x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change Submission.Cech.cechCochainEquiv W P (p + 1)
        ((Submission.Cech.complex W P).d p (p + 1)
          (Submission.Cech.finCoverRestrict V W h P p z)) x =
      Submission.Cech.cechCochainEquiv W P (p + 1)
        (Submission.Cech.finCoverRestrict V W h P (p + 1)
          ((Submission.Cech.complex V P).d p (p + 1) z)) x
    rw [Submission.Cech.finCoverRestrict_d_components]
    rw [Submission.Cech.finCoverRestrict_components]

noncomputable def localizationStandardRestrictedOpen (r : R) :
    Fin (N + 1) → (scheme R N).Opens :=
  fun i => Scheme.Hom.opensRange (localizationProjMap R N r) ⊓
    standardOpen R N i

lemma localizationStandardRestrictedOpen_le (r : R) (i : Fin (N + 1)) :
    localizationStandardRestrictedOpen R N r i ≤ standardOpen R N i :=
  inf_le_right

lemma localizationStandardRestrictedOpen_intersection
    (r : R) (p : ℕ) (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechIntersection
        (localizationStandardRestrictedOpen R N r) x =
      Scheme.Hom.opensRange (localizationProjMap R N r) ⊓
        Submission.Cech.cechIntersection (standardOpen R N) x := by
  ext y
  simp only [Submission.Cech.cechIntersection,
    localizationStandardRestrictedOpen, Opens.coe_iInf, Opens.coe_inf,
    Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro hy
    exact ⟨(hy 0).1, fun a => (hy a).2⟩
  · rintro ⟨hr, hs⟩ a
    exact ⟨hr, hs a⟩

lemma localizationProjMap_image_standardIntersection
    (r : R) (p : ℕ) (x : Fin (p + 1) → Fin (N + 1)) :
    localizationProjMap R N r ''ᵁ
        Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x =
      Submission.Cech.cechIntersection
        (localizationStandardRestrictedOpen R N r) x := by
  rw [← localizationProjMap_preimage_standardIntersection R N r p x]
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact (localizationStandardRestrictedOpen_intersection R N r p x).symm

noncomputable def localizationImageStandardCechRestriction
    (r : R) (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}) :
    Submission.Cech.complex (standardOpen R N) F.obj ⟶
      Submission.Cech.complex (localizationStandardRestrictedOpen R N r) F.obj :=
  finCoverRestrictionComplexHom
    (standardOpen R N) (localizationStandardRestrictedOpen R N r)
    (localizationStandardRestrictedOpen_le R N r) F.obj

noncomputable def localizationRestrictedIntersectionSectionsIso
    (r : R) (d : ℤ) (p : ℕ)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Γ((twist R N d).restrict (localizationProjMap R N r),
        Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x) ≅
      (twist R N d).sheaf.obj.obj
        (op (Submission.Cech.cechIntersection
          (localizationStandardRestrictedOpen R N r) x)) :=
  (twist R N d).restrictAppIso (localizationProjMap R N r)
      (Submission.Cech.cechIntersection
        (standardOpen (Localization.Away r) N) x) ≪≫
    ((twist R N d).presheaf.mapIso
      (eqToIso (localizationProjMap_image_standardIntersection
        R N r p x)).op).symm

noncomputable def localizationRestrictedCechXIso
    (r : R) (d : ℤ) (p : ℕ) :
    (Submission.Cech.complex
      (localizationStandardRestrictedOpen R N r)
      (twist R N d).sheaf.obj).X p ≅
      (Submission.Cech.complex
        (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj).X p :=
  Submission.Cech.cechXDegreeIso
      (localizationStandardRestrictedOpen R N r)
      (twist R N d).sheaf.obj p ≪≫
    Limits.Pi.mapIso (fun x =>
      (localizationRestrictedIntersectionSectionsIso R N r d p x).symm) ≪≫
    (Submission.Cech.cechXDegreeIso
      (standardOpen (Localization.Away r) N)
      ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.obj p).symm

set_option maxHeartbeats 3000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationRestrictedCechXIso_hom_apply
    (r : R) (d : ℤ) (p : ℕ)
    (b : (Submission.Cech.complex
      (localizationStandardRestrictedOpen R N r)
      (twist R N d).sheaf.obj).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj p
        ((localizationRestrictedCechXIso R N r d p).hom b) x =
      ConcreteCategory.hom
        (localizationRestrictedIntersectionSectionsIso R N r d p x).inv
        (Submission.Cech.cechCochainEquiv
          (localizationStandardRestrictedOpen R N r)
          (twist R N d).sheaf.obj p b x) := by
  rw [Submission.Cech.cechCochainEquiv_apply]
  dsimp only [localizationRestrictedCechXIso, Iso.trans_hom]
  simp only [ConcreteCategory.comp_apply]
  rw [show (Submission.Cech.cechXDegreeIso
      (standardOpen (Localization.Away r) N)
      ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.obj p).symm.hom =
      (Submission.Cech.cechXDegreeIso
        (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj p).inv by rfl]
  let y := ConcreteCategory.hom
    (Limits.Pi.mapIso (fun y =>
      (localizationRestrictedIntersectionSectionsIso
        R N r d p y).symm)).hom
      ((Submission.Cech.cechXDegreeIso
        (localizationStandardRestrictedOpen R N r)
        (twist R N d).sheaf.obj p).hom b)
  have hcancel := (Submission.Cech.cechXDegreeIso
    (standardOpen (Localization.Away r) N)
    ((twist R N d).restrict
      (localizationProjMap R N r)).sheaf.obj p).inv_hom_id_apply y
  dsimp only [y] at hcancel
  calc
    _ = ConcreteCategory.hom
        (Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
          ((twist R N d).restrict
            (localizationProjMap R N r)).sheaf.obj.obj
              (op (Submission.Cech.cechIntersection
                (standardOpen (Localization.Away r) N) y))) x) y :=
      congrArg
        (ConcreteCategory.hom
          (Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
            ((twist R N d).restrict
              (localizationProjMap R N r)).sheaf.obj.obj
                (op (Submission.Cech.cechIntersection
                  (standardOpen (Localization.Away r) N) y))) x)) hcancel
    _ = _ := by
      dsimp only [y]
      change ConcreteCategory.hom
          ((Limits.Pi.mapIso (fun y =>
              (localizationRestrictedIntersectionSectionsIso
                R N r d p y).symm)).hom ≫
            Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
              ((twist R N d).restrict
                (localizationProjMap R N r)).sheaf.obj.obj
                  (op (Submission.Cech.cechIntersection
                    (standardOpen (Localization.Away r) N) y))) x)
          ((Submission.Cech.cechXDegreeIso
            (localizationStandardRestrictedOpen R N r)
            (twist R N d).sheaf.obj p).hom b) = _
      erw [Limits.Pi.mapIso_hom_π]
      rw [Submission.Cech.cechCochainEquiv_apply]
      rfl

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def localizationRestrictedCechIso
    (r : R) (d : ℤ) :
    Submission.Cech.complex
        (localizationStandardRestrictedOpen R N r)
        (twist R N d).sheaf.obj ≅
      Submission.Cech.complex
        (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj := by
  refine HomologicalComplex.Hom.isoOfComponents
    (localizationRestrictedCechXIso R N r d) ?_
  intro p q hpq
  rw [ComplexShape.up_Rel] at hpq
  subst q
  apply ConcreteCategory.hom_ext
  intro b
  apply (Submission.Cech.cechCochainEquiv
    (standardOpen (Localization.Away r) N)
    ((twist R N d).restrict
      (localizationProjMap R N r)).sheaf.obj (p + 1)).injective
  funext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [Submission.Cech.complex_d_components]
  rw [localizationRestrictedCechXIso_hom_apply]
  rw [Submission.Cech.complex_d_components]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  rw [localizationRestrictedCechXIso_hom_apply]
  congr 1

noncomputable def localizationRestrictedStandardCechRestriction
    (r : R) (d : ℤ) :
    standardCechComplex R N (twist R N d) ⟶
      Submission.Cech.complex (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj :=
  geometricStandardCechRestriction R N (Localization.Away r) d ≫
    Submission.Cech.complexMap (standardOpen (Localization.Away r) N)
      ((SheafOfModules.toSheaf
        (scheme (Localization.Away r) N).ringCatSheaf).map
          (localizationTwistIso R N r d).inv)

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationRestrictedStandardCechRestriction_apply
    (r : R) (d : ℤ) (p : ℕ)
    (b : (standardCechComplex R N (twist R N d)).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((twist R N d).restrict
          (localizationProjMap R N r)).sheaf.obj p
        ((localizationRestrictedStandardCechRestriction R N r d).f p b) x =
      ConcreteCategory.hom
        ((twist R N d).restrictAppIso
          (localizationProjMap R N r)
          (Submission.Cech.cechIntersection
            (standardOpen (Localization.Away r) N) x)).inv
        ((twist R N d).presheaf.map
          (homOfLE
            (localizationProjMap_image_le_of_le_preimage R N r
              (Submission.Cech.cechIntersection (standardOpen R N) x)
              (Submission.Cech.cechIntersection
                (standardOpen (Localization.Away r) N) x)
              (by
                rw [← localizationProjMap_preimage_standardIntersection
                  R N r p x]))).op
          (standardCechCochainAddEquiv R N d p b x)) := by
  rw [localizationRestrictedStandardCechRestriction]
  rw [HomologicalComplex.comp_f]
  rw [ConcreteCategory.comp_apply]
  dsimp only [Submission.Cech.complexMap]
  let g := ((SheafOfModules.toSheaf
    (scheme (Localization.Away r) N).ringCatSheaf).map
      (localizationTwistIso R N r d).inv).hom
  change Submission.Cech.cechCochainEquiv
      (standardOpen (Localization.Away r) N)
      ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.obj p
      (((CategoryTheory.cechComplexFunctor
        (standardOpen (Localization.Away r) N)).map g).f p
          ((geometricStandardCechRestriction R N
            (Localization.Away r) d).f p b)) x = _
  rw [cechCochainEquiv_complexMap (Localization.Away r) N g]
  change ConcreteCategory.hom
      (g.app (op (Submission.Cech.cechIntersection
        (standardOpen (Localization.Away r) N) x)))
      (standardCechCochainAddEquiv (Localization.Away r) N d p
        (geometricStandardCechRestrictionX R N
          (Localization.Away r) d p b) x) = _
  rw [geometricStandardCechRestrictionX_localization_apply]
  change ConcreteCategory.hom
      ((localizationTwistIso R N r d).inv.app
        (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x))
      (localizationTwistRestrictionOn R N r d
        (Submission.Cech.cechIntersection (standardOpen R N) x)
        (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x) _
        (standardCechCochainAddEquiv R N d p b x)) = _
  let V := Submission.Cech.cechIntersection
    (standardOpen (Localization.Away r) N) x
  let s := ConcreteCategory.hom
    ((twist R N d).restrictAppIso (localizationProjMap R N r) V).inv
      ((twist R N d).presheaf.map
        (homOfLE
          (localizationProjMap_image_le_of_le_preimage R N r
            (Submission.Cech.cechIntersection (standardOpen R N) x) V
            (by
              change Submission.Cech.cechIntersection
                (standardOpen (Localization.Away r) N) x ≤ _
              rw [← localizationProjMap_preimage_standardIntersection
                R N r p x]))).op
        (standardCechCochainAddEquiv R N d p b x))
  change ConcreteCategory.hom
      ((localizationTwistIso R N r d).inv.app V)
      (ConcreteCategory.hom
        ((localizationTwistIso R N r d).hom.app V) s) = s
  rw [← ConcreteCategory.comp_apply]
  have happ := congrArg (fun k => k.app V)
    (localizationTwistIso R N r d).hom_inv_id
  change (localizationTwistIso R N r d).hom.app V ≫
      (localizationTwistIso R N r d).inv.app V = 𝟙 _ at happ
  rw [happ]
  rfl

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationImageStandardCechRestriction_comp
    (r : R) (d : ℤ) :
    localizationImageStandardCechRestriction R N r (twist R N d).sheaf ≫
        (localizationRestrictedCechIso R N r d).hom =
      localizationRestrictedStandardCechRestriction R N r d := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro b
  apply (Submission.Cech.cechCochainEquiv
    (standardOpen (Localization.Away r) N)
    ((twist R N d).restrict
      (localizationProjMap R N r)).sheaf.obj p).injective
  funext x
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply]
  change Submission.Cech.cechCochainEquiv
      (standardOpen (Localization.Away r) N)
      ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.obj p
      ((localizationRestrictedCechXIso R N r d p).hom
        ((localizationImageStandardCechRestriction
          R N r (twist R N d).sheaf).f p b)) x = _
  rw [localizationRestrictedCechXIso_hom_apply]
  change ConcreteCategory.hom
      (localizationRestrictedIntersectionSectionsIso R N r d p x).inv
      (Submission.Cech.cechCochainEquiv
        (localizationStandardRestrictedOpen R N r)
        (twist R N d).sheaf.obj p
        (Submission.Cech.finCoverRestrict
          (standardOpen R N)
          (localizationStandardRestrictedOpen R N r)
          (localizationStandardRestrictedOpen_le R N r)
          (twist R N d).sheaf.obj p b) x) = _
  rw [Submission.Cech.finCoverRestrict_components]
  have hr := localizationRestrictedStandardCechRestriction_apply
    R N r d p b x
  calc
    _ = ConcreteCategory.hom
        ((twist R N d).restrictAppIso
          (localizationProjMap R N r)
          (Submission.Cech.cechIntersection
            (standardOpen (Localization.Away r) N) x)).inv
        ((twist R N d).presheaf.map
          (homOfLE
            (localizationProjMap_image_le_of_le_preimage R N r
              (Submission.Cech.cechIntersection (standardOpen R N) x)
              (Submission.Cech.cechIntersection
                (standardOpen (Localization.Away r) N) x)
              (by
                rw [← localizationProjMap_preimage_standardIntersection
                  R N r p x]))).op
          (standardCechCochainAddEquiv R N d p b x)) := by
      rfl
    _ = _ := hr.symm

noncomputable def localizationSheafRestrictionFunctor (r : R) :
    Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology
        (scheme (Localization.Away r) N)) AddCommGrpCat.{0} :=
  (toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict ⋙
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso
        (localizationProjIsoPrincipalOpen R N r).symm)).functor

noncomputable def localizationSheafRestrictionOpen
    (r : R) (V : (scheme (Localization.Away r) N).Opens) :
    (scheme R N).Opens :=
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  U.isOpenEmbedding.functor.obj
    ((Opens.map (Scheme.forgetToTop.mapIso e).inv).obj V)

lemma localizationSheafRestrictionOpen_eq_image
    (r : R) (V : (scheme (Localization.Away r) N).Opens) :
    localizationSheafRestrictionOpen R N r V =
      localizationProjMap R N r ''ᵁ V := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  change U.isOpenEmbedding.functor.obj
      ((Opens.map (Scheme.forgetToTop.mapIso e).inv).obj V) = _
  ext x
  rw [IsOpenMap.coe_functor_obj, Scheme.Hom.coe_image]
  simp only [Set.mem_image]
  change (∃ x₁ : U, e.inv x₁ ∈ V ∧ x₁.1 = x) ↔
    ∃ y, y ∈ V ∧ localizationProjMap R N r y = x
  let hfac := localizationProjIsoPrincipalOpen_hom_ι R N r
  constructor
  · rintro ⟨x₁, hx₁V, rfl⟩
    refine ⟨e.inv x₁, hx₁V, ?_⟩
    have hp := congrArg
      (fun k : scheme (Localization.Away r) N ⟶ scheme R N =>
        k.base (e.inv x₁)) hfac
    rw [← hp]
    change (e.hom (e.inv x₁)).1 = x₁.1
    rw [Scheme.inv_hom_apply]
  · rintro ⟨y, hyV, rfl⟩
    refine ⟨e.hom y, ?_, ?_⟩
    · simpa
    · have hp := congrArg
        (fun k : scheme (Localization.Away r) N ⟶ scheme R N =>
          k.base y) hfac
      change (e.hom y).1 = localizationProjMap R N r y
      exact hp

noncomputable def localizationSheafRestrictionSectionsIso
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (V : (scheme (Localization.Away r) N).Opens) :
    ((localizationSheafRestrictionFunctor R N r).obj F).obj.obj (op V) ≅
      F.obj.obj (op (localizationProjMap R N r ''ᵁ V)) := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  change ((Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso e.symm)).functor.obj
        (U.sheafRestrict.obj F)).obj.obj (op V) ≅ _
  erw [TopCat.Presheaf.pushforward_obj_obj]
  erw [TopologicalSpace.Opens.sheafRestrict_obj_obj_obj]
  change F.obj.obj (op (localizationSheafRestrictionOpen R N r V)) ≅ _
  exact F.obj.mapIso
    (eqToIso (localizationSheafRestrictionOpen_eq_image R N r V)).symm.op

lemma localizationSheafRestrictionSectionsIso_inv_eq
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (V : (scheme (Localization.Away r) N).Opens) :
    (localizationSheafRestrictionSectionsIso R N r F V).inv =
      (F.obj.mapIso (eqToIso
        (localizationSheafRestrictionOpen_eq_image R N r V)).symm.op).inv := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionSectionsIso_inv_naturality
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    {V W : (scheme (Localization.Away r) N).Opens} (h : V ⟶ W) :
    (localizationSheafRestrictionSectionsIso R N r F W).inv ≫
        ((localizationSheafRestrictionFunctor R N r).obj F).obj.map h.op =
      F.obj.map ((Scheme.Hom.opensFunctor
          (localizationProjMap R N r)).map h).op ≫
        (localizationSheafRestrictionSectionsIso R N r F V).inv := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  change (localizationSheafRestrictionSectionsIso R N r F W).inv ≫
      ((Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso e.symm)).functor.obj
          (U.sheafRestrict.obj F)).obj.map h.op = _
  erw [TopCat.Presheaf.pushforward_obj_map]
  erw [TopologicalSpace.Opens.sheafRestrict_obj_obj_map]
  rw [localizationSheafRestrictionSectionsIso_inv_eq,
    localizationSheafRestrictionSectionsIso_inv_eq]
  simp only [Functor.mapIso_inv]
  erw [← F.obj.map_comp, ← F.obj.map_comp]
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionSectionsIso_inv_map
    (r : R)
    {F G : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}}
    (g : F ⟶ G) (V : (scheme (Localization.Away r) N).Opens) :
    (localizationSheafRestrictionSectionsIso R N r F V).inv ≫
        ((localizationSheafRestrictionFunctor R N r).map g).hom.app (op V) =
      g.hom.app (op (localizationProjMap R N r ''ᵁ V)) ≫
        (localizationSheafRestrictionSectionsIso R N r G V).inv := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  change (localizationSheafRestrictionSectionsIso R N r F V).inv ≫
      ((Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso e.symm)).functor.map
          (U.sheafRestrict.map g)).hom.app (op V) = _
  erw [TopCat.Presheaf.pushforward_map_app]
  erw [TopologicalSpace.Opens.sheafRestrict_map_hom_app]
  rw [localizationSheafRestrictionSectionsIso_inv_eq,
    localizationSheafRestrictionSectionsIso_inv_eq]
  simp only [Functor.mapIso_inv]
  exact g.hom.naturality _

noncomputable def localizationSheafRestrictionIntersectionSectionsIso
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (p : ℕ) (x : Fin (p + 1) → Fin (N + 1)) :
    ((localizationSheafRestrictionFunctor R N r).obj F).obj.obj
        (op (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x)) ≅
      F.obj.obj (op (Submission.Cech.cechIntersection
        (localizationStandardRestrictedOpen R N r) x)) :=
  localizationSheafRestrictionSectionsIso R N r F
      (Submission.Cech.cechIntersection
        (standardOpen (Localization.Away r) N) x) ≪≫
    (F.obj.mapIso (eqToIso
      (localizationProjMap_image_standardIntersection R N r p x)).op).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionIntersectionSectionsIso_inv_map
    (r : R)
    {F G : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}}
    (g : F ⟶ G) (p : ℕ) (x : Fin (p + 1) → Fin (N + 1)) :
    (localizationSheafRestrictionIntersectionSectionsIso
        R N r F p x).inv ≫
      ((localizationSheafRestrictionFunctor R N r).map g).hom.app
        (op (Submission.Cech.cechIntersection
          (standardOpen (Localization.Away r) N) x)) =
    g.hom.app (op (Submission.Cech.cechIntersection
        (localizationStandardRestrictedOpen R N r) x)) ≫
      (localizationSheafRestrictionIntersectionSectionsIso
        R N r G p x).inv := by
  dsimp only [localizationSheafRestrictionIntersectionSectionsIso,
    Iso.trans_inv, Iso.symm_inv]
  simp only [Category.assoc]
  slice_lhs 2 3 => rw [localizationSheafRestrictionSectionsIso_inv_map]
  simp only [Functor.mapIso_hom]
  slice_lhs 1 2 => exact g.hom.naturality _
  rw [Category.assoc]

noncomputable def localizationSheafRestrictionCechXIso
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (p : ℕ) :
    (Submission.Cech.complex
      (localizationStandardRestrictedOpen R N r) F.obj).X p ≅
      (Submission.Cech.complex
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj).X p :=
  Submission.Cech.cechXDegreeIso
      (localizationStandardRestrictedOpen R N r) F.obj p ≪≫
    Limits.Pi.mapIso (fun x =>
      (localizationSheafRestrictionIntersectionSectionsIso
        R N r F p x).symm) ≪≫
    (Submission.Cech.cechXDegreeIso
      (standardOpen (Localization.Away r) N)
      ((localizationSheafRestrictionFunctor R N r).obj F).obj p).symm

set_option maxHeartbeats 3000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionCechXIso_hom_apply
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (p : ℕ)
    (b : (Submission.Cech.complex
      (localizationStandardRestrictedOpen R N r) F.obj).X p)
    (x : Fin (p + 1) → Fin (N + 1)) :
    Submission.Cech.cechCochainEquiv
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj p
        ((localizationSheafRestrictionCechXIso R N r F p).hom b) x =
      ConcreteCategory.hom
        (localizationSheafRestrictionIntersectionSectionsIso
          R N r F p x).inv
        (Submission.Cech.cechCochainEquiv
          (localizationStandardRestrictedOpen R N r) F.obj p b x) := by
  rw [Submission.Cech.cechCochainEquiv_apply]
  dsimp only [localizationSheafRestrictionCechXIso, Iso.trans_hom]
  simp only [ConcreteCategory.comp_apply]
  rw [show (Submission.Cech.cechXDegreeIso
      (standardOpen (Localization.Away r) N)
      ((localizationSheafRestrictionFunctor R N r).obj F).obj p).symm.hom =
      (Submission.Cech.cechXDegreeIso
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj p).inv by rfl]
  let y := ConcreteCategory.hom
    (Limits.Pi.mapIso (fun y =>
      (localizationSheafRestrictionIntersectionSectionsIso
        R N r F p y).symm)).hom
      ((Submission.Cech.cechXDegreeIso
        (localizationStandardRestrictedOpen R N r) F.obj p).hom b)
  have hcancel := (Submission.Cech.cechXDegreeIso
    (standardOpen (Localization.Away r) N)
    ((localizationSheafRestrictionFunctor R N r).obj F).obj p).inv_hom_id_apply y
  dsimp only [y] at hcancel
  calc
    _ = ConcreteCategory.hom
        (Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
          ((localizationSheafRestrictionFunctor R N r).obj F).obj.obj
            (op (Submission.Cech.cechIntersection
              (standardOpen (Localization.Away r) N) y))) x) y :=
      congrArg
        (ConcreteCategory.hom
          (Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
            ((localizationSheafRestrictionFunctor R N r).obj F).obj.obj
              (op (Submission.Cech.cechIntersection
                (standardOpen (Localization.Away r) N) y))) x)) hcancel
    _ = _ := by
      dsimp only [y]
      change ConcreteCategory.hom
          ((Limits.Pi.mapIso (fun y =>
              (localizationSheafRestrictionIntersectionSectionsIso
                R N r F p y).symm)).hom ≫
            Limits.Pi.π (fun y : Fin (p + 1) → Fin (N + 1) =>
              ((localizationSheafRestrictionFunctor R N r).obj F).obj.obj
                (op (Submission.Cech.cechIntersection
                  (standardOpen (Localization.Away r) N) y))) x)
          ((Submission.Cech.cechXDegreeIso
            (localizationStandardRestrictedOpen R N r) F.obj p).hom b) = _
      erw [Limits.Pi.mapIso_hom_π]
      rw [Submission.Cech.cechCochainEquiv_apply]
      rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionIntersectionSectionsIso_inv_naturality
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0})
    (p : ℕ) (x : Fin (p + 2) → Fin (N + 1)) (i : Fin (p + 2)) :
    (localizationSheafRestrictionIntersectionSectionsIso
        R N r F p (x ∘ (SimplexCategory.δ i).toOrderHom)).inv ≫
      ((localizationSheafRestrictionFunctor R N r).obj F).obj.map
        (Submission.Cech.cechFaceHom
          (standardOpen (Localization.Away r) N) x i).op =
    F.obj.map (Submission.Cech.cechFaceHom
        (localizationStandardRestrictedOpen R N r) x i).op ≫
      (localizationSheafRestrictionIntersectionSectionsIso
        R N r F (p + 1) x).inv := by
  dsimp only [localizationSheafRestrictionIntersectionSectionsIso,
    Iso.trans_inv, Iso.symm_inv]
  simp only [Category.assoc]
  slice_lhs 2 3 =>
    rw [localizationSheafRestrictionSectionsIso_inv_naturality]
  simp only [Functor.mapIso_hom]
  slice_lhs 1 2 => erw [← F.obj.map_comp]
  slice_rhs 1 2 => erw [← F.obj.map_comp]
  congr 1

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
noncomputable def localizationSheafRestrictionCechIso
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}) :
    Submission.Cech.complex
        (localizationStandardRestrictedOpen R N r) F.obj ≅
      Submission.Cech.complex
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj := by
  refine HomologicalComplex.Hom.isoOfComponents
    (localizationSheafRestrictionCechXIso R N r F) ?_
  intro p q hpq
  rw [ComplexShape.up_Rel] at hpq
  subst q
  apply ConcreteCategory.hom_ext
  intro b
  apply (Submission.Cech.cechCochainEquiv
    (standardOpen (Localization.Away r) N)
    ((localizationSheafRestrictionFunctor R N r).obj F).obj (p + 1)).injective
  funext x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  rw [Submission.Cech.complex_d_components]
  rw [localizationSheafRestrictionCechXIso_hom_apply]
  rw [Submission.Cech.complex_d_components]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_zsmul]
  rw [localizationSheafRestrictionCechXIso_hom_apply]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom
    (localizationSheafRestrictionIntersectionSectionsIso_inv_naturality
      R N r F p x i) _

noncomputable def localizationSheafRestrictionCechHom
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}) :
    Submission.Cech.complex (standardOpen R N) F.obj ⟶
      Submission.Cech.complex
        (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).obj F).obj :=
  localizationImageStandardCechRestriction R N r F ≫
    (localizationSheafRestrictionCechIso R N r F).hom

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionCechHom_naturality
    (r : R)
    {F G : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}}
    (g : F ⟶ G) :
    localizationSheafRestrictionCechHom R N r F ≫
        Submission.Cech.complexMap (standardOpen (Localization.Away r) N)
          ((localizationSheafRestrictionFunctor R N r).map g) =
      Submission.Cech.complexMap (standardOpen R N) g ≫
        localizationSheafRestrictionCechHom R N r G := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ConcreteCategory.hom_ext
  intro b
  apply (Submission.Cech.cechCochainEquiv
    (standardOpen (Localization.Away r) N)
    ((localizationSheafRestrictionFunctor R N r).obj G).obj p).injective
  funext x
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change Submission.Cech.cechCochainEquiv
      (standardOpen (Localization.Away r) N)
      ((localizationSheafRestrictionFunctor R N r).obj G).obj p
      ((Submission.Cech.complexMap (standardOpen (Localization.Away r) N)
        ((localizationSheafRestrictionFunctor R N r).map g)).f p
          ((localizationSheafRestrictionCechXIso R N r F p).hom
            ((localizationImageStandardCechRestriction R N r F).f p b))) x =
    Submission.Cech.cechCochainEquiv
      (standardOpen (Localization.Away r) N)
      ((localizationSheafRestrictionFunctor R N r).obj G).obj p
      ((localizationSheafRestrictionCechXIso R N r G p).hom
        ((localizationImageStandardCechRestriction R N r G).f p
          ((Submission.Cech.complexMap (standardOpen R N) g).f p b))) x
  erw [cechCochainEquiv_complexMap (Localization.Away r) N]
  rw [localizationSheafRestrictionCechXIso_hom_apply,
    localizationSheafRestrictionCechXIso_hom_apply]
  rw [← ConcreteCategory.comp_apply]
  rw [localizationSheafRestrictionIntersectionSectionsIso_inv_map]
  rw [ConcreteCategory.comp_apply]
  apply congrArg (ConcreteCategory.hom
    (localizationSheafRestrictionIntersectionSectionsIso
      R N r G p x).inv)
  change ConcreteCategory.hom
      (g.hom.app (op (Submission.Cech.cechIntersection
        (localizationStandardRestrictedOpen R N r) x)))
      (Submission.Cech.cechCochainEquiv
        (localizationStandardRestrictedOpen R N r) F.obj p
        (Submission.Cech.finCoverRestrict
          (standardOpen R N) (localizationStandardRestrictedOpen R N r)
          (localizationStandardRestrictedOpen_le R N r) F.obj p b) x) =
    Submission.Cech.cechCochainEquiv
      (localizationStandardRestrictedOpen R N r) G.obj p
      (Submission.Cech.finCoverRestrict
        (standardOpen R N) (localizationStandardRestrictedOpen R N r)
        (localizationStandardRestrictedOpen_le R N r) G.obj p
        ((Submission.Cech.complexMap (standardOpen R N) g).f p b)) x
  rw [Submission.Cech.finCoverRestrict_components,
    Submission.Cech.finCoverRestrict_components]
  erw [cechCochainEquiv_complexMap R N]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  apply ConcreteCategory.congr_hom
  simpa only [Category.assoc] using
    g.hom.naturality
      (Submission.Cech.cechIntersectionHomOfLE
        (localizationStandardRestrictedOpen_le R N r) x).op

noncomputable def localizationSheafRestrictionCechNatTrans (r : R) :
    Submission.Cech.sheafCechFunctor (standardOpen R N) ⟶
      localizationSheafRestrictionFunctor R N r ⋙
        Submission.Cech.sheafCechFunctor
          (standardOpen (Localization.Away r) N) where
  app F := localizationSheafRestrictionCechHom R N r F
  naturality _ _ g :=
    (localizationSheafRestrictionCechHom_naturality R N r g).symm

noncomputable def sheafHomEquivSectionsIso
    {T : Type} [TopologicalSpace T]
    (F : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) :
    (preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit (T := T)))).obj F ≅
      F.obj.obj (op ⊤) where
  hom := AddCommGrpCat.ofHom
    (Submission.Cech.homEquivSections F).toAddMonoidHom
  inv := AddCommGrpCat.ofHom
    (Submission.Cech.homEquivSections F).symm.toAddMonoidHom
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Submission.Cech.homEquivSections F).symm_apply_apply x
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Submission.Cech.homEquivSections F).apply_symm_apply x

lemma sheafHomEquivSectionsIso_naturality
    {T : Type} [TopologicalSpace T]
    {F G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}} (g : F ⟶ G) :
    (sheafHomEquivSectionsIso F).hom ≫ g.hom.app (.op ⊤) =
      ((preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit (T := T)))).map g) ≫
          (sheafHomEquivSectionsIso G).hom := by
  exact Submission.Cech.homEquivSections_naturality g

noncomputable def localizationSheafRestrictionGlobalSectionsMap
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}) :
    (preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit (T := scheme R N)))).obj F ⟶
      (preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit
          (T := scheme (Localization.Away r) N)))).obj
            ((localizationSheafRestrictionFunctor R N r).obj F) :=
  (sheafHomEquivSectionsIso F).hom ≫
    F.obj.map (homOfLE (show localizationProjMap R N r ''ᵁ
      (⊤ : (scheme (Localization.Away r) N).Opens) ≤ ⊤ from le_top)).op ≫
    (localizationSheafRestrictionSectionsIso R N r F ⊤).inv ≫
    (sheafHomEquivSectionsIso
      ((localizationSheafRestrictionFunctor R N r).obj F)).inv

lemma localizationSheafRestrictionGlobalSectionsMap_comp_homEquivSections
    (r : R)
    (F : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}) :
    localizationSheafRestrictionGlobalSectionsMap R N r F ≫
        (sheafHomEquivSectionsIso
          ((localizationSheafRestrictionFunctor R N r).obj F)).hom =
      (sheafHomEquivSectionsIso F).hom ≫
        F.obj.map (homOfLE (show localizationProjMap R N r ''ᵁ
          (⊤ : (scheme (Localization.Away r) N).Opens) ≤ ⊤ from le_top)).op ≫
        (localizationSheafRestrictionSectionsIso R N r F ⊤).inv := by
  dsimp [localizationSheafRestrictionGlobalSectionsMap]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [Iso.inv_hom_id]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationSheafRestrictionGlobalSectionsMap_naturality
    (r : R)
    {F G : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat.{0}}
    (g : F ⟶ G) :
    localizationSheafRestrictionGlobalSectionsMap R N r F ≫
        (preadditiveCoyoneda.obj
          (.op (Submission.Cech.sheafCohomologyUnit
            (T := scheme (Localization.Away r) N)))).map
              ((localizationSheafRestrictionFunctor R N r).map g) =
      (preadditiveCoyoneda.obj
          (.op (Submission.Cech.sheafCohomologyUnit
            (T := scheme R N)))).map g ≫
        localizationSheafRestrictionGlobalSectionsMap R N r G := by
  apply (cancel_mono
    (sheafHomEquivSectionsIso
      ((localizationSheafRestrictionFunctor R N r).obj G)).hom).1
  simp only [Category.assoc]
  rw [← sheafHomEquivSectionsIso_naturality]
  rw [← Category.assoc,
    localizationSheafRestrictionGlobalSectionsMap_comp_homEquivSections]
  rw [localizationSheafRestrictionGlobalSectionsMap_comp_homEquivSections]
  simp only [Category.assoc]
  rw [localizationSheafRestrictionSectionsIso_inv_map]
  slice_lhs 2 3 => exact g.hom.naturality _
  rw [Category.assoc]
  slice_lhs 1 2 => rw [sheafHomEquivSectionsIso_naturality]
  simp only [Category.assoc]

noncomputable def localizationGlobalSectionsNatTrans (r : R) :
    preadditiveCoyoneda.obj
        (.op (Submission.Cech.sheafCohomologyUnit (T := scheme R N))) ⟶
      localizationSheafRestrictionFunctor R N r ⋙
        preadditiveCoyoneda.obj
          (.op (Submission.Cech.sheafCohomologyUnit
            (T := scheme (Localization.Away r) N))) where
  app F := localizationSheafRestrictionGlobalSectionsMap R N r F
  naturality _ _ g :=
    (localizationSheafRestrictionGlobalSectionsMap_naturality R N r g).symm

noncomputable def localizationRestrictedTwistSheafIso
    (r : R) (d : ℤ) :
    ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf ≅
      (localizationSheafRestrictionFunctor R N r).obj
        (twist R N d).sheaf := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let M := twist R N d
  let MU := M.restrict U.ι
  let eModule : ((twist R N d).restrict
      (localizationProjMap R N r)).sheaf ≅
        (MU.restrict e.hom).sheaf :=
    (SheafOfModules.toSheaf
      (scheme (Localization.Away r) N).ringCatSheaf).mapIso
        (localizationTwistRestrictIso R N r d)
  let eRestrict : (MU.restrict e.hom).sheaf ≅
      (Submission.AffineAcyclicity.topSheafEquiv
        (Scheme.forgetToTop.mapIso e.symm)).functor.obj MU.sheaf :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MU
  let eOver : U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict U M
  exact eModule ≪≫ eRestrict ≪≫
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso e.symm)).functor.mapIso eOver.symm

noncomputable def localizationRestrictedCohomologyAddEquiv
    (r : R) (d : ℤ) (degree : ℕ) :
    ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.H degree ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  let e := localizationProjIsoPrincipalOpen R N r
  let F := (twist R N d).sheaf
  exact (Submission.AffineAcyclicity.sheafHCongr
      (localizationRestrictedTwistSheafIso R N r d) degree).trans
    ((Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
      (Scheme.forgetToTop.mapIso e.symm) (U.sheafRestrict.obj F)
        degree).symm.trans
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        U (F.over U) degree).symm)

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationRestrictedStandardCechRestriction_comp
    (r : R) (d : ℤ) :
    localizationRestrictedStandardCechRestriction R N r d ≫
        Submission.Cech.complexMap
          (standardOpen (Localization.Away r) N)
          ((SheafOfModules.toSheaf
            (scheme (Localization.Away r) N).ringCatSheaf).map
              (localizationTwistIso R N r d).hom) =
      geometricStandardCechRestriction R N (Localization.Away r) d := by
  rw [localizationRestrictedStandardCechRestriction, Category.assoc]
  rw [cechComplexMap_comp]
  rw [← (SheafOfModules.toSheaf
    (scheme (Localization.Away r) N).ringCatSheaf).map_comp]
  rw [Iso.inv_hom_id]
  rw [(SheafOfModules.toSheaf
    (scheme (Localization.Away r) N).ringCatSheaf).map_id]
  rw [cechComplexMap_id]
  exact Category.comp_id _

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem geometricStandardCechRestriction_to_restrictedCohomology
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (standardCechComplex R N (twist R N d)).homology degree) :
    standardCechAddEquivSheafH (Localization.Away r) N
        (twist (Localization.Away r) N d) degree
          (HomologicalComplex.homologyMap
            (geometricStandardCechRestriction R N (Localization.Away r) d)
              degree x) =
      Sheaf.H.map
        ((SheafOfModules.toSheaf
          (scheme (Localization.Away r) N).ringCatSheaf).map
            (localizationTwistIso R N r d).hom) degree
        (Submission.Cech.addEquivSheafH
          ((twist R N d).restrict (localizationProjMap R N r))
          (standardOpen (Localization.Away r) N)
          (iSup_standardOpen (Localization.Away r) N)
          (standardIntersectionsAffine (Localization.Away r) N) degree
          (HomologicalComplex.homologyMap
            (localizationRestrictedStandardCechRestriction R N r d)
              degree x)) := by
  rw [← localizationRestrictedStandardCechRestriction_comp]
  rw [HomologicalComplex.homologyMap_comp]
  exact Submission.Cech.addEquivSheafH_naturality
    (localizationTwistIso R N r d).hom
    (standardOpen (Localization.Away r) N)
    (iSup_standardOpen (Localization.Away r) N)
    (standardIntersectionsAffine (Localization.Away r) N) degree
    (HomologicalComplex.homologyMap
      (localizationRestrictedStandardCechRestriction R N r d) degree x)

noncomputable def localizationRestrictedTwistOverCohomologyAddEquiv
    (r : R) (d : ℤ) (degree : ℕ) :
    ((twist R N d).restrict
        (localizationProjMap R N r)).sheaf.H degree ≃+
      ((twist R N d).sheaf.over
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).H degree :=
  (Submission.AffineAcyclicity.sheafHCongr
    ((SheafOfModules.toSheaf
      (scheme (Localization.Away r) N).ringCatSheaf).mapIso
        (localizationTwistIso R N r d)) degree).trans
    (localizationTwistOverCohomologyAddEquiv R N r d degree)

set_option maxHeartbeats 5000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem localizationTwistOver_geometricStandardCechRestriction
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (x : (standardCechComplex R N (twist R N d)).homology degree) :
    localizationTwistOverCohomologyAddEquiv R N r d degree
      (standardCechAddEquivSheafH (Localization.Away r) N
        (twist (Localization.Away r) N d) degree
          (HomologicalComplex.homologyMap
            (geometricStandardCechRestriction R N (Localization.Away r) d)
              degree x)) =
    localizationRestrictedTwistOverCohomologyAddEquiv R N r d degree
      (Submission.Cech.addEquivSheafH
        ((twist R N d).restrict (localizationProjMap R N r))
        (standardOpen (Localization.Away r) N)
        (iSup_standardOpen (Localization.Away r) N)
        (standardIntersectionsAffine (Localization.Away r) N) degree
        (HomologicalComplex.homologyMap
          (localizationRestrictedStandardCechRestriction R N r d)
            degree x)) := by
  rw [geometricStandardCechRestriction_to_restrictedCohomology]
  rfl

lemma twistCechBaseChangeXLinearEquiv_one_tmul (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree) :
    letI := f.toAlgebra
    twistCechBaseChangeXLinearEquiv R N A f d degree ((1 : A) ⊗ₜ[R] b) =
      twistCechCoefficientMapX R N A f d degree b := by
  letI := f.toAlgebra
  apply (twistCechXDegreeIso A N d degree).toLinearEquiv.injective
  ext x e
  change (twistCechXDegreeIso A N d degree).hom
      (twistCechBaseChangeXLinearEquiv R N A f d degree
        ((1 : A) ⊗ₜ[R] b)) x e =
    (twistCechXDegreeIso A N d degree).hom
      (twistCechCoefficientMapX R N A f d degree b) x e
  rw [twistCechBaseChangeXLinearEquiv_tmul_coeff]
  rw [twistCechCoefficientMapX_coeff]
  simp

lemma twistCechBaseChangeXIso_hom_one_tmul (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree) :
    letI := f.toAlgebra
    (twistCechBaseChangeXIso R N A f d degree).hom ((1 : A) ⊗ₜ[R] b) =
      twistCechCoefficientMapX R N A f d degree b := by
  letI := f.toAlgebra
  exact twistCechBaseChangeXLinearEquiv_one_tmul R N A f d degree b


noncomputable def twistCechBaseChangeUnitComplexHom (d : ℤ) :
    twistCechComplexAddCommGrp R N d ⟶
      ((forget₂ (ModuleCat A) AddCommGrpCat.{0}).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj
          (twistCechBaseChangedComplex R N A f d) := by
  letI := f.toAlgebra
  dsimp only [twistCechBaseChangedComplex]
  refine
    { f := fun degree => AddCommGrpCat.ofHom
        { toFun := fun b => (1 : A) ⊗ₜ[R] b
          map_zero' := TensorProduct.tmul_zero _ (1 : A)
          map_add' := fun b c => TensorProduct.tmul_add (1 : A) b c }
      comm' := ?_ }
  intro p q hpq
  apply ConcreteCategory.hom_ext
  intro b
  change (LinearMap.baseChange A
      ((twistCechComplex R N d).d p q).hom) ((1 : A) ⊗ₜ[R] b) =
    (1 : A) ⊗ₜ[R] ((twistCechComplex R N d).d p q b)
  rw [LinearMap.baseChange_tmul]

lemma twistCechBaseChangeUnitComplexHom_f_apply (d : ℤ) (degree : ℕ)
    (b : (twistCechComplex R N d).X degree) :
    letI := f.toAlgebra
    (twistCechBaseChangeUnitComplexHom R N A f d).f degree b =
      (1 : A) ⊗ₜ[R] b := by
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechBaseChangeUnitComplexHom_comp_iso (d : ℤ) :
    letI := f.toAlgebra
    twistCechBaseChangeUnitComplexHom R N A f d ≫
        ((forget₂ (ModuleCat A) AddCommGrpCat.{0}).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
            (twistCechBaseChangeComplexIso R N A f d).hom =
      twistCechCoefficientComplexHom R N A f d := by
  letI := f.toAlgebra
  apply HomologicalComplex.Hom.ext
  funext degree
  apply ConcreteCategory.hom_ext
  intro b
  change (twistCechBaseChangeXIso R N A f d degree).hom
      ((1 : A) ⊗ₜ[R] b) =
    twistCechCoefficientMapX R N A f d degree b
  exact twistCechBaseChangeXIso_hom_one_tmul R N A f d degree b

noncomputable def awayToAwayRightAlgHomAssoc (r s t : R) :
    Localization.Away r →ₐ[R] Localization.Away ((r * s) * t) := by
  rw [mul_assoc]
  exact awayToAwayRightAlgHom R r (s * t)

lemma awayToAwayRightAlgHom_comp (r s t : R) :
    (awayToAwayRightAlgHom R (r * s) t).comp
        (awayToAwayRightAlgHom R r s) =
      awayToAwayRightAlgHomAssoc R r s t := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  apply RingHom.ext
  intro x
  change awayToAwayRightAlgHom R (r * s) t
      (awayToAwayRightAlgHom R r s (algebraMap R (Localization.Away r) x)) =
    awayToAwayRightAlgHomAssoc R r s t
      (algebraMap R (Localization.Away r) x)
  rw [(awayToAwayRightAlgHom R r s).commutes]
  rw [(awayToAwayRightAlgHom R (r * s) t).commutes]
  rw [(awayToAwayRightAlgHomAssoc R r s t).commutes]

noncomputable def awayMulOneAlgEquiv (r : R) :
    Localization.Away (r * 1) ≃ₐ[R] Localization.Away r :=
  AlgEquiv.cast (mul_one r)

lemma awayToAwayRightAlgHom_one (r : R) :
    (awayMulOneAlgEquiv R r).toAlgHom.comp
        (awayToAwayRightAlgHom R r 1) =
      AlgHom.id R (Localization.Away r) := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  apply RingHom.ext
  intro x
  change awayMulOneAlgEquiv R r
      (awayToAwayRightAlgHom R r 1
        (algebraMap R (Localization.Away r) x)) =
    algebraMap R (Localization.Away r) x
  rw [(awayToAwayRightAlgHom R r 1).commutes]
  exact (awayMulOneAlgEquiv R r).commutes x

section TensorTransport

variable (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra R A] [Algebra R B] [Algebra R C]

noncomputable def twistCohomologyTensorTransportLinearMap
    [IsNoetherianRing R] (g : A →ₐ[R] B) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (A ⊗[R] (twist R N d).sheaf.H degree) →ₗ[R]
      (B ⊗[R] (twist R N d).sheaf.H degree) := by
  letI := twistCohomologyModule R N d degree
  exact TensorProduct.map g.toLinearMap LinearMap.id

lemma twistCohomologyTensorTransportLinearMap_tmul
    [IsNoetherianRing R] (g : A →ₐ[R] B) (d : ℤ) (degree : ℕ)
    (a : A) (x : (twist R N d).sheaf.H degree) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyTensorTransportLinearMap R N A B g d degree
        (a ⊗ₜ[R] x) =
      g a ⊗ₜ[R] x := by
  rfl

lemma twistCohomologyTensorTransportLinearMap_id
    [IsNoetherianRing R] (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyTensorTransportLinearMap R N A A
        (AlgHom.id R A) d degree =
      LinearMap.id := by
  letI := twistCohomologyModule R N d degree
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma twistCohomologyTensorTransportLinearMap_comp
    [IsNoetherianRing R] (g : A →ₐ[R] B) (h : B →ₐ[R] C)
    (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyTensorTransportLinearMap R N A C
        (h.comp g) d degree =
      (twistCohomologyTensorTransportLinearMap R N B C h d degree).comp
        (twistCohomologyTensorTransportLinearMap R N A B g d degree) := by
  letI := twistCohomologyModule R N d degree
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add, LinearMap.comp_apply, hx, hy]

lemma twistCohomologyLocalizationTensorRestrictionLinearMap_eq_transport
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    twistCohomologyLocalizationTensorRestrictionLinearMap R N r s d degree =
      twistCohomologyTensorTransportLinearMap R N
        (Localization.Away r) (Localization.Away (r * s))
          (awayToAwayRightAlgHom R r s) d degree := by
  rfl

lemma twistCohomologyLocalizationTensorRestrictionLinearMap_comp
    [IsNoetherianRing R] (r s t : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (twistCohomologyLocalizationTensorRestrictionLinearMap
        R N (r * s) t d degree).comp
          (twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree) =
      twistCohomologyTensorTransportLinearMap R N
        (Localization.Away r) (Localization.Away ((r * s) * t))
          (awayToAwayRightAlgHomAssoc R r s t) d degree := by
  letI := twistCohomologyModule R N d degree
  rw [twistCohomologyLocalizationTensorRestrictionLinearMap_eq_transport]
  rw [twistCohomologyLocalizationTensorRestrictionLinearMap_eq_transport]
  rw [← twistCohomologyTensorTransportLinearMap_comp]
  rw [awayToAwayRightAlgHom_comp]

lemma twistCohomologyLocalizationTensorRestrictionLinearMap_one
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    (twistCohomologyTensorTransportLinearMap R N
      (Localization.Away (r * 1)) (Localization.Away r)
        (awayMulOneAlgEquiv R r).toAlgHom d degree).comp
      (twistCohomologyLocalizationTensorRestrictionLinearMap
        R N r 1 d degree) = LinearMap.id := by
  letI := twistCohomologyModule R N d degree
  rw [twistCohomologyLocalizationTensorRestrictionLinearMap_eq_transport]
  rw [← twistCohomologyTensorTransportLinearMap_comp]
  rw [awayToAwayRightAlgHom_one]
  rw [twistCohomologyTensorTransportLinearMap_id]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
lemma twistCohomologyLocalizationTensorRestrictionAddHom_eq_of_one_tmul
    [IsNoetherianRing R] (r s : R) (d : ℤ) (degree : ℕ)
    (h : letI := twistCohomologyModule R N d degree
      ∀ x : (twist R N d).sheaf.H degree,
        twistCohomologyLocalizationTensorRestrictionLinearMap
            R N r s d degree
              ((1 : Localization.Away r) ⊗ₜ[R] x) =
          twistCohomologyLocalizationPrincipalRestrictionAddHom
            R N r (r * s) (basePrincipalOpen_mul_le_left R r s)
              d degree ((1 : Localization.Away r) ⊗ₜ[R] x)) :
    letI := twistCohomologyModule R N d degree
    (twistCohomologyLocalizationTensorRestrictionLinearMap
      R N r s d degree).toAddMonoidHom =
      twistCohomologyLocalizationPrincipalRestrictionAddHom
        R N r (r * s) (basePrincipalOpen_mul_le_left R r s) d degree := by
  letI := twistCohomologyModule R N d degree
  apply AddMonoidHom.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
      change twistCohomologyLocalizationTensorRestrictionLinearMap
          R N r s d degree (a ⊗ₜ[R] x) = _
      have hsource : a ⊗ₜ[R] x =
          a • ((1 : Localization.Away r) ⊗ₜ[R] x) := by
        simpa using (TensorProduct.smul_tmul'
          (R := R) a (1 : Localization.Away r) x).symm
      have htarget : (awayToAwayRightAlgHom R r s) a ⊗ₜ[R] x =
          (awayToAwayRightAlgHom R r s) a •
            ((1 : Localization.Away (r * s)) ⊗ₜ[R] x) := by
        simpa using (TensorProduct.smul_tmul'
          (R := R) ((awayToAwayRightAlgHom R r s) a)
            (1 : Localization.Away (r * s)) x).symm
      rw [twistCohomologyLocalizationTensorRestrictionLinearMap_tmul]
      rw [hsource]
      rw [twistCohomologyLocalizationPrincipalRestrictionAddHom_smul]
      rw [← h]
      rw [twistCohomologyLocalizationTensorRestrictionLinearMap_tmul]
      simpa [awayToAwayRightAlgHom] using htarget
  | add x y hx hy => simp only [map_add, hx, hy]

end TensorTransport
noncomputable def localizationProjTransitionMap (r s : R) :
    scheme (Localization.Away (r * s)) N ⟶
      scheme (Localization.Away r) N := by
  let φ := awayToAwayRightAlgHom R r s
  letI : Algebra (Localization.Away r) (Localization.Away (r * s)) :=
    φ.toRingHom.toAlgebra
  exact Proj.map
    (coefficientGradedMap (Localization.Away r) N
      (Localization.Away (r * s)))
    (irrelevant_le_coefficientGradedMap (Localization.Away r) N
      (Localization.Away (r * s)))

lemma coefficientGradedMap_away_comp (r s : R) :
    let φ := awayToAwayRightAlgHom R r s
    letI : Algebra (Localization.Away r) (Localization.Away (r * s)) :=
      φ.toRingHom.toAlgebra
    (coefficientGradedMap (Localization.Away r) N
      (Localization.Away (r * s))).comp
        (coefficientGradedMap R N (Localization.Away r)) =
      coefficientGradedMap R N (Localization.Away (r * s)) := by
  let φ := awayToAwayRightAlgHom R r s
  letI : Algebra (Localization.Away r) (Localization.Away (r * s)) :=
    φ.toRingHom.toAlgebra
  letI : IsScalarTower R (Localization.Away r)
      (Localization.Away (r * s)) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map (algebraMap (Localization.Away r)
      (Localization.Away (r * s)))
      (MvPolynomial.map (algebraMap R (Localization.Away r)) p) =
    MvPolynomial.map (algebraMap R (Localization.Away (r * s))) p
  rw [MvPolynomial.map_map]
  rw [← IsScalarTower.algebraMap_eq R (Localization.Away r)
    (Localization.Away (r * s))]

set_option maxHeartbeats 2000000 in
lemma localizationProjTransitionMap_comp (r s : R) :
    localizationProjTransitionMap R N r s ≫ localizationProjMap R N r =
      localizationProjMap R N (r * s) := by
  let φ := awayToAwayRightAlgHom R r s
  letI : Algebra (Localization.Away r) (Localization.Away (r * s)) :=
    φ.toRingHom.toAlgebra
  dsimp only [localizationProjTransitionMap, localizationProjMap]
  rw [← Proj.map_comp]
  congr 1
  exact coefficientGradedMap_away_comp R N r s

lemma localizationProjMap_eq_transport {a b : R} (h : a = b) :
    localizationProjMap R N a =
      (eqToIso
        (congrArg (fun u => scheme (Localization.Away u) N) h)).hom ≫
        localizationProjMap R N b := by
  subst b
  simp

noncomputable def localizationProjTransitionAssocIso (r s t : R) :
    scheme (Localization.Away ((r * s) * t)) N ≅
      scheme (Localization.Away (r * (s * t))) N :=
  eqToIso (congrArg (fun u => scheme (Localization.Away u) N)
    (mul_assoc r s t))

noncomputable def localizationProjTransitionMulOneIso (r : R) :
    scheme (Localization.Away (r * 1)) N ≅
      scheme (Localization.Away r) N :=
  eqToIso (congrArg (fun u => scheme (Localization.Away u) N) (mul_one r))

lemma localizationProjTransitionMap_one (r : R) :
    localizationProjTransitionMap R N r 1 =
      (localizationProjTransitionMulOneIso R N r).hom := by
  apply (cancel_mono (localizationProjMap R N r)).1
  rw [localizationProjTransitionMap_comp]
  exact localizationProjMap_eq_transport R N (mul_one r)

lemma localizationProjTransitionMap_trans (r s t : R) :
    localizationProjTransitionMap R N (r * s) t ≫
        localizationProjTransitionMap R N r s =
      (localizationProjTransitionAssocIso R N r s t).hom ≫
        localizationProjTransitionMap R N r (s * t) := by
  apply (cancel_mono (localizationProjMap R N r)).1
  rw [Category.assoc, Category.assoc]
  rw [localizationProjTransitionMap_comp R N r s]
  rw [localizationProjTransitionMap_comp R N (r * s) t]
  rw [localizationProjTransitionMap_comp R N r (s * t)]
  exact localizationProjMap_eq_transport R N (mul_assoc r s t)


set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationProjIsoPrincipalOpen_transition (r s : R) :
    (localizationProjIsoPrincipalOpen R N (r * s)).hom ≫
        (scheme R N).homOfLE
          (((Opens.map (toSpec R N).base).map
            (homOfLE (basePrincipalOpen_mul_le_left R r s))).le) =
      localizationProjTransitionMap R N r s ≫
        (localizationProjIsoPrincipalOpen R N r).hom := by
  let U := toSpec R N ⁻¹ᵁ basePrincipalOpen R r
  apply (cancel_mono U.ι).1
  rw [Category.assoc, Scheme.homOfLE_ι]
  rw [localizationProjIsoPrincipalOpen_hom_ι]
  rw [Category.assoc, localizationProjIsoPrincipalOpen_hom_ι]
  exact (localizationProjTransitionMap_comp R N r s).symm

noncomputable instance localizationProjTransitionMap_isOpenImmersion
    (r s : R) : IsOpenImmersion (localizationProjTransitionMap R N r s) := by
  let e := localizationProjIsoPrincipalOpen R N r
  haveI : IsOpenImmersion
      (localizationProjTransitionMap R N r s ≫ e.hom) := by
    rw [← localizationProjIsoPrincipalOpen_transition R N r s]
    infer_instance
  exact IsOpenImmersion.of_comp (localizationProjTransitionMap R N r s) e.hom

noncomputable def localizationTwistTransitionIso (r s : R) (d : ℤ) :
    (twist (Localization.Away r) N d).restrict
        (localizationProjTransitionMap R N r s) ≅
      twist (Localization.Away (r * s)) N d :=
  ((Scheme.Modules.restrictFunctor (localizationProjTransitionMap R N r s)).mapIso
      (localizationTwistIso R N r d).symm) ≪≫
    ((Scheme.Modules.restrictFunctorComp
      (localizationProjTransitionMap R N r s)
      (localizationProjMap R N r)).app (twist R N d)).symm ≪≫
    ((Scheme.Modules.restrictFunctorCongr
      (localizationProjTransitionMap_comp R N r s)).app (twist R N d)) ≪≫
    localizationTwistIso R N (r * s) d

noncomputable abbrev twistPrincipalOpenCohomologyPresheafModule
    (r : R) (d : ℤ) (degree : ℕ) :
    Module (Localization.Away r)
      ((twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) (twist R N d) degree (basePrincipalOpen R r)
  exact Module.compHom
    ((twist R N d).sheaf.H' degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
        (basePrincipalOpenSectionsRingHom R r)

set_option maxHeartbeats 5000000 in
theorem twistCohomologyLocalizationPrincipalPresheafAddEquiv_smul
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ)
    (a : Localization.Away r) :
    letI := twistCohomologyModule R N d degree
    letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
    ∀ x : Localization.Away r ⊗[R] (twist R N d).sheaf.H degree,
      twistCohomologyLocalizationPrincipalPresheafAddEquiv R N r d degree
          (a • x) =
        a • twistCohomologyLocalizationPrincipalPresheafAddEquiv
          R N r d degree x := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyModule R N r d degree
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) (twist R N d) degree (basePrincipalOpen R r)
  letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
  intro x
  apply (Submission.SheafCohomology.hPrimeAddEquivOver
    (Opens.grothendieckTopology (scheme R N))
    (twist R N d).sheaf degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).injective
  simp only [twistCohomologyLocalizationPrincipalPresheafAddEquiv,
    AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  change twistCohomologyLocalizationPrincipalAddEquiv R N r d degree
      (a • x) =
    Submission.SheafCohomology.hPrimeAddEquivOver
      (Opens.grothendieckTopology (scheme R N))
      (twist R N d).sheaf degree
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
        (basePrincipalOpenSectionsRingHom R r a •
          (Submission.SheafCohomology.hPrimeAddEquivOver
            (Opens.grothendieckTopology (scheme R N))
            (twist R N d).sheaf degree
            (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)).symm
              (twistCohomologyLocalizationPrincipalAddEquiv
                R N r d degree x))
  rw [Submission.HigherDirectImage.hPrimeAddEquivOver_smul]
  rw [AddEquiv.apply_symm_apply]
  exact twistCohomologyLocalizationPrincipalAddEquiv_smul
    R N r d degree a x

noncomputable def twistCohomologyLocalizationPrincipalPresheafLinearEquiv
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistCohomologyModule R N d degree
    letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
    (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) ≃ₗ[
      Localization.Away r]
      (twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r) := by
  letI := twistCohomologyModule R N d degree
  letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
  exact (twistCohomologyLocalizationPrincipalPresheafAddEquiv
    R N r d degree).toLinearEquiv
      (twistCohomologyLocalizationPrincipalPresheafAddEquiv_smul
        R N r d degree)

set_option maxHeartbeats 5000000 in
noncomputable instance finite_twistPrincipalOpenCohomologyPresheaf
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
    Module.Finite (Localization.Away r)
      ((twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  letI := twistCohomologyModule R N d degree
  letI := finite_twistCohomology R N d degree
  letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
  letI : Module.Finite (Localization.Away r)
      (Localization.Away r ⊗[R] (twist R N d).sheaf.H degree) := by
    infer_instance
  exact Module.Finite.equiv
    (twistCohomologyLocalizationPrincipalPresheafLinearEquiv
      R N r d degree)

noncomputable instance finite_twistPrincipalOpenCohomologyPresheaf_native
    [IsNoetherianRing R] (r : R) (d : ℤ) (degree : ℕ) :
    letI := Submission.HigherDirectImage.cohomologyPresheafModule
      (toSpec R N) (twist R N d) degree (basePrincipalOpen R r)
    Module.Finite Γ(Spec (CommRingCat.of R), basePrincipalOpen R r)
      ((twist R N d).sheaf.H' degree
        (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) := by
  let H' := (twist R N d).sheaf.H' degree
    (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)
  let B := Γ(Spec (CommRingCat.of R), basePrincipalOpen R r)
  let A := Localization.Away r
  letI := Submission.HigherDirectImage.cohomologyPresheafModule
    (toSpec R N) (twist R N d) degree (basePrincipalOpen R r)
  letI := twistPrincipalOpenCohomologyPresheafModule R N r d degree
  letI := finite_twistPrincipalOpenCohomologyPresheaf R N r d degree
  have hfinite : Module.Finite A H' := inferInstance
  rw [Module.finite_def, Submodule.fg_def] at hfinite ⊢
  obtain ⟨S, hSfinite, hSspan⟩ := hfinite
  refine ⟨S, hSfinite, top_unique ?_⟩
  intro x hx
  have hxA : x ∈ Submodule.span A S := by
    rw [hSspan]
    trivial
  exact Submodule.span_induction
    (p := fun x _ => x ∈ Submodule.span B S)
    (fun x hx => Submodule.subset_span hx)
    (Submodule.span B S).zero_mem
    (fun _ _ _ _ hx hy => (Submodule.span B S).add_mem hx hy)
    (fun a x _ hx => by
      change basePrincipalOpenSectionsRingHom R r a • x ∈ Submodule.span B S
      exact (Submodule.span B S).smul_mem _ hx)
    hxA

section HomologyCoherence
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
variable {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
variable {E : Type u₃} [Category.{v₃} E] [HasZeroMorphisms E]
variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
variable (G : D ⥤ E) [G.PreservesZeroMorphisms]
variable (S : ShortComplex C)
variable [S.HasHomology] [(S.map F).HasHomology]
variable [hcomp : (S.map (F ⋙ G)).HasHomology]
variable [F.PreservesLeftHomologyOf S]
variable [G.PreservesLeftHomologyOf (S.map F)]
variable [(F ⋙ G).PreservesLeftHomologyOf S]
variable [Functor.PreservesMonomorphisms (F ⋙ G)]

omit [(S.map F).HasHomology] hcomp in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveMapCyclesIso_comp :
    S.mapCyclesIso (F ⋙ G) =
      (S.map F).mapCyclesIso G ≪≫ G.mapIso (S.mapCyclesIso F) := by
  ext
  rw [← cancel_mono ((F ⋙ G).map S.iCycles)]
  change (S.mapCyclesIso (F ⋙ G)).hom ≫ (F ⋙ G).map S.iCycles =
    (((S.map F).mapCyclesIso G).hom ≫
      G.map (S.mapCyclesIso F).hom) ≫ (F ⋙ G).map S.iCycles
  calc
    _ = (S.map (F ⋙ G)).iCycles :=
      ShortComplex.mapCyclesIso_hom_iCycles S (F ⋙ G)
    _ = ((S.map F).map G).iCycles := rfl
    _ = ((S.map F).mapCyclesIso G).hom ≫
        G.map (S.map F).iCycles :=
      (ShortComplex.mapCyclesIso_hom_iCycles (S.map F) G).symm
    _ = ((S.map F).mapCyclesIso G).hom ≫
        G.map ((S.mapCyclesIso F).hom ≫ F.map S.iCycles) := by
      congr 1
      rw [ShortComplex.mapCyclesIso_hom_iCycles]
    _ = (((S.map F).mapCyclesIso G).hom ≫
        G.map (S.mapCyclesIso F).hom) ≫
          (F ⋙ G).map S.iCycles := by
      rw [G.map_comp]
      change ((S.map F).mapCyclesIso G).hom ≫
          G.map (S.mapCyclesIso F).hom ≫ G.map (F.map S.iCycles) =
        (((S.map F).mapCyclesIso G).hom ≫
          G.map (S.mapCyclesIso F).hom) ≫ G.map (F.map S.iCycles)
      rw [Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveMapHomologyIso_homologyπ
    {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (S : ShortComplex C) [S.HasHomology] [(S.map F).HasHomology]
    [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.leftHomologyData
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  dsimp only [Iso.trans, Functor.mapIso, Iso.symm]
  rw [← Category.assoc]
  rw [ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]
  simp only [Category.assoc, ShortComplex.LeftHomologyData.map_π]
  rw [← F.map_comp]
  rw [ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
  rw [F.map_comp]

noncomputable def projectiveMapHomologyIsoSecond :
    (S.map (F ⋙ G)).homology ≅ G.obj (S.map F).homology := by
  letI : ((S.map F).map G).HasHomology := by
    rw [← ShortComplex.map_comp]
    exact hcomp
  change ((S.map F).map G).homology ≅ G.obj (S.map F).homology
  exact (S.map F).mapHomologyIso G

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveMapHomologyIso_comp :
    S.mapHomologyIso (F ⋙ G) =
      projectiveMapHomologyIsoSecond F G S ≪≫ G.mapIso (S.mapHomologyIso F) := by
  ext
  rw [← cancel_epi (S.map (F ⋙ G)).homologyπ]
  rw [projectiveMapHomologyIso_homologyπ (F ⋙ G) S]
  dsimp only [Iso.trans, Functor.mapIso]
  rw [← Category.assoc]
  rw [show (S.map (F ⋙ G)).homologyπ ≫
      (projectiveMapHomologyIsoSecond F G S).hom =
        ((S.map F).mapCyclesIso G).hom ≫
          G.map (S.map F).homologyπ by
    letI : ((S.map F).map G).HasHomology := by
      rw [← ShortComplex.map_comp]
      exact hcomp
    change ((S.map F).map G).homologyπ ≫
      ((S.map F).mapHomologyIso G).hom = _
    exact projectiveMapHomologyIso_homologyπ G (S.map F)]
  rw [Category.assoc]
  rw [← G.map_comp]
  rw [projectiveMapHomologyIso_homologyπ F S]
  rw [G.map_comp]
  rw [show (S.mapCyclesIso (F ⋙ G)).hom =
      (((S.map F).mapCyclesIso G ≪≫
        G.mapIso (S.mapCyclesIso F))).hom from
      congrArg Iso.hom (projectiveMapCyclesIso_comp F G S)]
  dsimp only [Iso.trans, Functor.mapIso]
  change (((S.map F).mapCyclesIso G).hom ≫
      G.map (S.mapCyclesIso F).hom) ≫ G.map (F.map S.homologyπ) = _
  rw [Category.assoc]
end HomologyCoherence

section HomologyIdentity
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (S : ShortComplex C) [S.HasHomology]
variable [(𝟭 C).PreservesLeftHomologyOf S]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in

noncomputable def projectiveMapCyclesIsoId : S.cycles ≅ S.cycles := by
  exact S.mapCyclesIso (𝟭 C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveMapCyclesIsoId_eq : projectiveMapCyclesIsoId S = Iso.refl _ := by
  ext
  change (S.mapCyclesIso (𝟭 C)).hom ≫ S.iCycles =
    (Iso.refl S.cycles).hom ≫ S.iCycles
  simpa using ShortComplex.mapCyclesIso_hom_iCycles S (𝟭 C)

noncomputable def projectiveMapHomologyIsoId : S.homology ≅ S.homology := by
  exact S.mapHomologyIso (𝟭 C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveMapHomologyIsoId_eq : projectiveMapHomologyIsoId S = Iso.refl _ := by
  ext
  change (projectiveMapHomologyIsoId S).hom = 𝟙 _
  apply (cancel_epi S.homologyπ).1
  have h := projectiveMapHomologyIso_homologyπ (𝟭 C) S
  change S.homologyπ ≫ (projectiveMapHomologyIsoId S).hom = _ at h
  rw [h]
  change (projectiveMapCyclesIsoId S).hom ≫ S.homologyπ =
    S.homologyπ ≫ 𝟙 _
  rw [show (projectiveMapCyclesIsoId S).hom = (Iso.refl S.cycles).hom from
    congrArg Iso.hom (projectiveMapCyclesIsoId_eq S)]
  simp
end HomologyIdentity

noncomputable def twistCechBaseChangeUnitModuleComplexHom (d : ℤ) :
    twistCechComplex R N d ⟶
      ((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f
        ).mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (twistCechComplex R N d) where
  f degree := (ModuleCat.extendRestrictScalarsAdj f).unit.app _
  comm' p q := by
    intro hpq
    exact (ModuleCat.extendRestrictScalarsAdj f).unit.naturality _

lemma twistCechBaseChangeUnitModuleComplexHom_f_apply (d : ℤ)
    (degree : ℕ) (b : (twistCechComplex R N d).X degree) :
    letI := f.toAlgebra
    (twistCechBaseChangeUnitModuleComplexHom R N A f d).f degree b =
      (1 : A) ⊗ₜ[R] b := by
  letI := f.toAlgebra
  exact ModuleCat.extendRestrictScalarsAdj_unit_app_apply f _ b

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechBaseChangeUnitModuleComplexHom_sc (d : ℤ) (degree : ℕ) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat R)
      (ComplexShape.up ℕ) degree).map
        (twistCechBaseChangeUnitModuleComplexHom R N A f d) =
      ((twistCechComplex R N d).sc degree).mapNatTrans
        (ModuleCat.extendRestrictScalarsAdj f).unit := by
  rfl

noncomputable def twistCechCoefficientModuleComplexHom (d : ℤ) :
    twistCechComplex R N d ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (twistCechComplex A N d) := by
  letI := f.toAlgebra
  exact twistCechBaseChangeUnitModuleComplexHom R N A f d ≫
    ((ModuleCat.restrictScalars f).mapHomologicalComplex
      (ComplexShape.up ℕ)).map
        (twistCechBaseChangeComplexIso R N A f d).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechCoefficientModuleComplexHom_forget (d : ℤ) :
    ((forget₂ (ModuleCat R) AddCommGrpCat).mapHomologicalComplex
      (ComplexShape.up ℕ)).map
        (twistCechCoefficientModuleComplexHom R N A f d) =
      twistCechCoefficientComplexHom R N A f d := by
  letI := f.toAlgebra
  rw [← twistCechBaseChangeUnitComplexHom_comp_iso R N A f d]
  rfl


set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma extendScalars_mapHomologyIso_inv_unit
    (hf : f.Flat) (S : ShortComplex (ModuleCat R)) [S.HasHomology] :
    let F := ModuleCat.extendScalars f
    let G := ModuleCat.restrictScalars f
    let τ := (ModuleCat.extendRestrictScalarsAdj f).unit
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    letI : (S.map (F ⋙ G)).HasHomology := by
      infer_instance
    τ.app S.homology ≫ G.map (S.mapHomologyIso F).inv =
      ShortComplex.homologyMap (S.mapNatTrans τ) ≫
        (projectiveMapHomologyIsoSecond F G S).hom := by
  let F := ModuleCat.extendScalars f
  let G := ModuleCat.restrictScalars f
  let τ := (ModuleCat.extendRestrictScalarsAdj f).unit
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : (S.map (F ⋙ G)).HasHomology := by infer_instance
  dsimp only
  have hnat := τ.app_homology S
  change τ.app S.homology =
    (projectiveMapHomologyIsoId S).inv ≫
      ShortComplex.homologyMap (S.mapNatTrans τ) ≫
        (S.mapHomologyIso (F ⋙ G)).hom at hnat
  rw [projectiveMapHomologyIsoId_eq] at hnat
  rw [projectiveMapHomologyIso_comp F G S] at hnat
  dsimp only [Iso.refl, Iso.trans, Functor.mapIso] at hnat
  simp only [Category.id_comp] at hnat
  rw [hnat]
  simp only [Category.assoc]
  rw [← G.map_comp]
  rw [Iso.hom_inv_id, G.map_id]
  simp
  change ShortComplex.homologyMap (S.mapNatTrans τ) ≫
      (projectiveMapHomologyIsoSecond F G S).hom =
    ShortComplex.homologyMap (S.mapNatTrans τ) ≫
      (projectiveMapHomologyIsoSecond F G S).hom
  rfl

set_option maxHeartbeats 2000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCechMapHomologyIso_inv_one_tmul
    (hf : f.Flat) (d : ℤ) (degree : ℕ)
    (x : (twistCechComplex R N d).homology degree) :
    letI := f.toAlgebra
    letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
    ConcreteCategory.hom
        (((twistCechComplex R N d).sc degree).mapHomologyIso
          (ModuleCat.extendScalars f)).inv
        ((1 : A) ⊗ₜ[R] x) =
      ConcreteCategory.hom
        (projectiveMapHomologyIsoSecond (ModuleCat.extendScalars f)
          (ModuleCat.restrictScalars f)
          ((twistCechComplex R N d).sc degree)).hom
        (HomologicalComplex.homologyMap
          (twistCechBaseChangeUnitModuleComplexHom R N A f d) degree x) := by
  letI := f.toAlgebra
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let S := (twistCechComplex R N d).sc degree
  have h := ConcreteCategory.congr_hom
    (extendScalars_mapHomologyIso_inv_unit R A f hf S) x
  simp only [ConcreteCategory.comp_apply] at h
  rw [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
  change ConcreteCategory.hom
      (S.mapHomologyIso (ModuleCat.extendScalars f)).inv
        ((1 : A) ⊗ₜ[R] x) =
    ConcreteCategory.hom
      (projectiveMapHomologyIsoSecond (ModuleCat.extendScalars f)
        (ModuleCat.restrictScalars f) S).hom
      (ShortComplex.homologyMap
        (S.mapNatTrans (ModuleCat.extendRestrictScalarsAdj f).unit) x) at h
  rw [← twistCechBaseChangeUnitModuleComplexHom_sc] at h
  exact h

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistCohomologyBaseChangeLinearEquiv_one_tmul
    [IsNoetherianRing R] [IsNoetherianRing A] (hf : f.Flat)
    (d : ℤ) (degree : ℕ) (x : (twist R N d).sheaf.H degree) :
    letI := f.toAlgebra
    letI := twistCohomologyModule R N d degree
    letI := twistCohomologyModule A N d degree
    twistCohomologyBaseChangeLinearEquiv R N A f hf d degree
        ((1 : A) ⊗ₜ[R] x) =
      twistCohomologyLinearEquiv A N d degree
        (ConcreteCategory.hom
          (((twistCechComplex A N d).sc degree).mapHomologyIso
            (ModuleCat.restrictScalars f)).hom
          (HomologicalComplex.homologyMap
            (twistCechCoefficientModuleComplexHom R N A f d) degree
            ((twistCohomologyLinearEquiv R N d degree).symm x))) := by
  letI := f.toAlgebra
  letI := twistCohomologyModule R N d degree
  letI := twistCohomologyModule A N d degree
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let y := (twistCohomologyLinearEquiv R N d degree).symm x
  change twistCohomologyLinearEquiv A N d degree
      (ConcreteCategory.hom
        (twistCechHomologyBaseChangeIso R N A f hf d degree).hom
        ((1 : A) ⊗ₜ[R] y)) = _
  congr 1
  dsimp only [twistCechHomologyBaseChangeIso, Iso.trans, Iso.symm]
  change ConcreteCategory.hom
      (((((twistCechComplex R N d).sc degree).mapHomologyIso
        (ModuleCat.extendScalars f)).symm ≪≫
          HomologicalComplex.homologyMapIso
            (twistCechBaseChangeComplexIso R N A f d) degree).hom)
      ((1 : A) ⊗ₜ[R] y) =
    ConcreteCategory.hom
      (((twistCechComplex A N d).sc degree).mapHomologyIso
        (ModuleCat.restrictScalars f)).hom
      (HomologicalComplex.homologyMap
        (twistCechCoefficientModuleComplexHom R N A f d) degree y)
  dsimp only [Iso.trans, Iso.symm]
  rw [ConcreteCategory.comp_apply]
  rw [twistCechMapHomologyIso_inv_one_tmul R N A f hf d degree y]
  dsimp only [twistCechCoefficientModuleComplexHom]
  rw [HomologicalComplex.homologyMap_comp]
  rw [ConcreteCategory.comp_apply]
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat A)
      (ComplexShape.up ℕ) degree).map
        (twistCechBaseChangeComplexIso R N A f d).hom)
    (ModuleCat.restrictScalars f)
  exact (ConcreteCategory.congr_hom hnat
    (ConcreteCategory.hom
      (HomologicalComplex.homologyMap
        (twistCechBaseChangeUnitModuleComplexHom R N A f d) degree) y)).symm

end
end Submission.ProjectiveSpace
