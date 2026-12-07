import Submission.ProjectiveGeneration
import Submission.ProjectiveMorphisms
import Mathlib.LinearAlgebra.TensorProduct.Free

open CategoryTheory AlgebraicGeometry TensorProduct

namespace Submission.ProjectiveBaseChange

noncomputable section

open Submission.ProjectiveSpace
open Submission.ProjectiveMorphisms

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {R A : Type} [CommRing R] [CommRing A]

lemma coordinateProduct_singleton (N : ℕ) (j : Fin (N + 1)) :
    coordinateProduct R N {j} = coordinate R N j := by
  have h : supportNatExponent N {j} = Finsupp.single j 1 := by
    ext i
    by_cases hi : i = j
    · subst i
      simp [supportNatExponent]
    · simp [supportNatExponent, hi]
  rw [coordinateProduct, coordinate, MvPolynomial.X, h]

noncomputable abbrev chartRing (R : Type) [CommRing R]
    (N : ℕ) (j : Fin (N + 1)) :=
  HomogeneousLocalization.Away (homogeneousPieces R N)
    (coordinateProduct R N {j})

noncomputable def chartBasis (R : Type) [CommRing R]
    (N : ℕ) (j : Fin (N + 1)) :
    Module.Basis (admissibleDegreeIndex N 0 {j}) R (chartRing R N j) :=
  Module.Basis.ofRepr (awayAdmissibleLinearEquiv R N {j})

noncomputable abbrev chartMap [Algebra R A]
    (N : ℕ) (j : Fin (N + 1)) :
    chartRing R N j →+* chartRing A N j :=
  coordinateAwayMap R N A {j}

noncomputable def chartBaseMap
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    R →+* chartRing R N j := by
  letI : Algebra R (chartRing R N j) :=
    coordinateAwayAlgebra R N {j}
  exact algebraMap R (chartRing R N j)

noncomputable def chartMapOfRingHom
    (N : ℕ) (j : Fin (N + 1)) (f : R →+* A) :
    chartRing R N j →+* chartRing A N j := by
  letI : Algebra R A := f.toAlgebra
  exact chartMap (R := R) (A := A) N j

lemma chartMap_admissibleMonomial
    [Algebra R A] (N : ℕ) (j : Fin (N + 1))
    (e : admissibleDegreeIndex N 0 {j}) :
    chartMap (R := R) (A := A) N j
        (admissibleMonomial R N {j} e) =
      admissibleMonomial A N {j} e := by
  apply (awayAdmissibleLinearEquiv A N {j}).injective
  rw [awayAdmissibleLinearEquiv_coefficientMap R N A]
  change Finsupp.mapRange (algebraMap R A) (map_zero (algebraMap R A))
      (awayToAdmissibleLinear R N {j}
        (admissibleMonomial R N {j} e)) =
    awayToAdmissibleLinear A N {j}
      (admissibleMonomial A N {j} e)
  rw [awayToAdmissibleLinear_admissibleMonomial,
    awayToAdmissibleLinear_admissibleMonomial]
  ext e'
  by_cases h : e = e'
  · subst e'
    simp
  · simp [h]

noncomputable def chartBaseChangeLinearEquiv
    [Algebra R A] (N : ℕ) (j : Fin (N + 1)) :
    (A ⊗[R] (chartRing R N j)) ≃ₗ[A] (chartRing A N j) :=
  (Algebra.TensorProduct.equivFinsuppOfBasis A (chartBasis R N j)).trans
    (awayAdmissibleLinearEquiv A N {j}).symm

lemma chartBaseChangeLinearEquiv_tmul_basis
    [Algebra R A] (N : ℕ) (j : Fin (N + 1))
    (a : A) (e : admissibleDegreeIndex N 0 {j}) :
    chartBaseChangeLinearEquiv (R := R) (A := A) N j
        (a ⊗ₜ[R] chartBasis R N j e) =
      a • admissibleMonomial A N {j} e := by
  simp [chartBaseChangeLinearEquiv, chartBasis,
    Module.Basis.coe_ofRepr, awayAdmissibleLinearEquiv,
    TensorProduct.finsuppScalarRight_apply_tmul,
    admissibleToAwayLinear_single]

section

variable [Algebra R A]

local instance chartRingAlgebra (N : ℕ) (j : Fin (N + 1)) :
    Algebra R (chartRing R N j) :=
  coordinateAwayAlgebra R N {j}

local instance targetRestrictedModule (N : ℕ) (j : Fin (N + 1)) :
    Module R (chartRing A N j) :=
  Module.compHom _ (algebraMap R A)

local instance targetRestrictedAlgebra (N : ℕ) (j : Fin (N + 1)) :
    Algebra R (chartRing A N j) :=
  coordinateAwayRestrictedAlgebra R N A {j}

local instance targetAlgebra (N : ℕ) (j : Fin (N + 1)) :
    Algebra A (chartRing A N j) :=
  coordinateAwayAlgebra A N {j}

local instance chartMapAlgebra (N : ℕ) (j : Fin (N + 1)) :
    Algebra (chartRing R N j) (chartRing A N j) :=
  (chartMap (R := R) (A := A) N j).toAlgebra

local instance targetScalarTower (N : ℕ) (j : Fin (N + 1)) :
    IsScalarTower R A (chartRing A N j) :=
  IsScalarTower.of_algebraMap_eq
    (R := R) (S := A) (A := chartRing A N j) (fun _ => rfl)

local instance chartScalarTower (N : ℕ) (j : Fin (N + 1)) :
    IsScalarTower R (chartRing R N j) (chartRing A N j) :=
  IsScalarTower.of_algebraMap_eq
    (R := R) (S := chartRing R N j) (A := chartRing A N j)
    (fun r => by
      change algebraMap R A r • (1 : chartRing A N j) =
        chartMap (R := R) (A := A) N j
          (r • (1 : chartRing R N j))
      have h := (coordinateAwayLinearMap R N A {j}).map_smul
        r (1 : chartRing R N j)
      change chartMap (R := R) (A := A) N j
          (r • (1 : chartRing R N j)) =
        r • chartMap (R := R) (A := A) N j
          (1 : chartRing R N j) at h
      rw [map_one] at h
      exact h.symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem chartAlgebraIsPushout
    (N : ℕ) (j : Fin (N + 1)) :
    Algebra.IsPushout R A (chartRing R N j) (chartRing A N j) := by
  let source := chartRing R N j
  let target := chartRing A N j
  let e := chartBaseChangeLinearEquiv (R := R) (A := A) N j
  let lhs : source →ₗ[R] target :=
    { toFun := fun z => e (1 ⊗ₜ[R] z)
      map_add' := by
        intro x y
        rw [TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro r z
        rw [TensorProduct.tmul_smul]
        simpa [Algebra.smul_def] using
          e.map_smul (algebraMap R A r) (1 ⊗ₜ[R] z) }
  let rhs : source →ₗ[R] target :=
    coordinateAwayLinearMap R N A {j}
  have hMaps : lhs = rhs := by
    apply (chartBasis R N j).ext
    intro i
    change e (1 ⊗ₜ[R] chartBasis R N j i) =
      chartMap (R := R) (A := A) N j (chartBasis R N j i)
    rw [chartBaseChangeLinearEquiv_tmul_basis]
    rw [one_smul]
    have hb :
        chartBasis R N j i = admissibleMonomial R N {j} i := by
      apply (awayAdmissibleLinearEquiv R N {j}).injective
      simp [chartBasis, Module.Basis.coe_ofRepr,
        awayAdmissibleLinearEquiv]
    rw [hb]
    exact (chartMap_admissibleMonomial N j i).symm
  refine ⟨IsBaseChange.of_equiv e ?_⟩
  intro z
  change lhs z = algebraMap source target z
  rw [LinearMap.congr_fun hMaps z]
  rfl

theorem chartRingIsPushoutOfAlgebra
    (N : ℕ) (j : Fin (N + 1)) :
    CategoryTheory.IsPushout
      (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R (chartRing R N j)))
      (CommRingCat.ofHom (algebraMap A (chartRing A N j)))
      (CommRingCat.ofHom
        (algebraMap (chartRing R N j) (chartRing A N j))) := by
  letI : Algebra.IsPushout R A (chartRing R N j) (chartRing A N j) :=
    chartAlgebraIsPushout N j
  exact CommRingCat.isPushout_iff_isPushout.mpr inferInstance

end

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem chartRingIsPushout
    (N : ℕ) (j : Fin (N + 1)) (f : R →+* A) :
    CategoryTheory.IsPushout
      (CommRingCat.ofHom f)
      (CommRingCat.ofHom (chartBaseMap R N j))
      (CommRingCat.ofHom (chartBaseMap A N j))
      (CommRingCat.ofHom (chartMapOfRingHom N j f)) := by
  letI : Algebra R A := f.toAlgebra
  change CategoryTheory.IsPushout
    (CommRingCat.ofHom f)
    (CommRingCat.ofHom (chartBaseMap R N j))
    (CommRingCat.ofHom (chartBaseMap A N j))
    (CommRingCat.ofHom (chartMapOfRingHom N j f))
  exact chartRingIsPushoutOfAlgebra N j

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem chartIsPullback
    (N : ℕ) (j : Fin (N + 1)) (f : R →+* A) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (chartBaseMap A N j)))
      (Spec.map (CommRingCat.ofHom
        (chartMapOfRingHom N j f)))
      (Spec.map (CommRingCat.ofHom f))
      (Spec.map (CommRingCat.ofHom
        (chartBaseMap R N j))) := by
  change IsPullback
    (Scheme.Spec.map (CommRingCat.ofHom (chartBaseMap A N j)).op)
    (Scheme.Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)).op)
    (Scheme.Spec.map (CommRingCat.ofHom f).op)
    (Scheme.Spec.map (CommRingCat.ofHom (chartBaseMap R N j)).op)
  exact IsPullback.map Scheme.Spec (chartRingIsPushout N j f).op.flip

lemma projectiveSpaceMap_preimage_standardOpen
    (N : ℕ) (f : R →+* A) (j : Fin (N + 1)) :
    projectiveSpaceMap N f ⁻¹ᵁ
        standardOpen R N j =
      standardOpen A N j := by
  letI : Algebra R A := f.toAlgebra
  change Proj.map
      (coefficientGradedMapHom N f)
      (irrelevant_le_coefficientGradedMapHom N f) ⁻¹ᵁ
      Proj.basicOpen (homogeneousPieces R N) (coordinate R N j) =
    Proj.basicOpen (homogeneousPieces A N) (coordinate A N j)
  rw [Proj.map_preimage_basicOpen]
  congr 1
  change coefficientGradedMap R N A (coordinate R N j) =
    coordinate A N j
  rw [← coordinateProduct_singleton (R := R) N j,
    coefficientGradedMap_coordinateProduct,
    coordinateProduct_singleton]

noncomputable def standardOpenIsoSpecChart
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (standardOpen R N j : Scheme) ≅ Spec (CommRingCat.of (chartRing R N j)) :=
  (scheme R N).isoOfEq (by
      change Proj.basicOpen (homogeneousPieces R N) (coordinate R N j) =
        Proj.basicOpen (homogeneousPieces R N)
          (coordinateProduct R N {j})
      rw [coordinateProduct_singleton]) ≪≫
    Proj.basicOpenIsoSpec (homogeneousPieces R N)
      (coordinateProduct R N {j})
      (coordinateProduct_mem R N {j})
      (by simp)

lemma chartBaseMap_eq_fromZero
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    chartBaseMap R N j =
      (HomogeneousLocalization.fromZeroRingHom
        (homogeneousPieces R N)
        (Submonoid.powers (coordinateProduct R N {j}))).comp
          (degreeZeroRingEquiv R N).toRingHom := by
  ext r
  have hl :
      chartBaseMap R N j r = baseToAway R N {j} r := by
    change r • (1 : chartRing R N j) = baseToAway R N {j} r
    simpa using (baseToAway_mul R N {j} r (1 : chartRing R N j)).symm
  have hr :
      ((HomogeneousLocalization.fromZeroRingHom
        (homogeneousPieces R N)
        (Submonoid.powers (coordinateProduct R N {j}))).comp
          (degreeZeroRingEquiv R N).toRingHom) r =
        baseToAway R N {j} r := by
    rfl
  exact congrArg HomogeneousLocalization.val (hl.trans hr.symm)

@[reassoc]
lemma standardOpenIsoSpecChart_inv_toSpec
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (standardOpenIsoSpecChart R N j).inv ≫
        (standardOpen R N j).ι ≫ toSpec R N =
      Spec.map (CommRingCat.ofHom (chartBaseMap R N j)) := by
  unfold standardOpenIsoSpecChart
  simp only [Iso.trans_inv, Category.assoc]
  rw [Scheme.isoOfEq_inv_ι_assoc]
  rw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  rw [toSpec, ← Category.assoc, Proj.awayι_toSpecZero]
  rw [← Spec.map_comp]
  rw [Spec.map_inj]
  change
    CommRingCat.ofHom (degreeZeroRingEquiv R N).toRingHom ≫
        CommRingCat.ofHom
          (HomogeneousLocalization.fromZeroRingHom
            (homogeneousPieces R N)
            (Submonoid.powers (coordinateProduct R N {j}))) =
      CommRingCat.ofHom (chartBaseMap R N j)
  calc
    _ = CommRingCat.ofHom
        ((HomogeneousLocalization.fromZeroRingHom
          (homogeneousPieces R N)
          (Submonoid.powers (coordinateProduct R N {j}))).comp
            (degreeZeroRingEquiv R N).toRingHom) :=
      (CommRingCat.ofHom_comp
        (degreeZeroRingEquiv R N).toRingHom
        (HomogeneousLocalization.fromZeroRingHom
          (homogeneousPieces R N)
          (Submonoid.powers (coordinateProduct R N {j})))).symm
    _ = CommRingCat.ofHom (chartBaseMap R N j) :=
      congrArg CommRingCat.ofHom (chartBaseMap_eq_fromZero R N j).symm

@[reassoc]
lemma standardOpenIsoSpecChart_hom_SpecMap
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (standardOpenIsoSpecChart R N j).hom ≫
        Spec.map (CommRingCat.ofHom (chartBaseMap R N j)) =
      (standardOpen R N j).ι ≫ toSpec R N := by
  apply (cancel_epi (standardOpenIsoSpecChart R N j).inv).1
  rw [Iso.inv_hom_id_assoc]
  simpa only [Category.assoc] using
    (standardOpenIsoSpecChart_inv_toSpec R N j).symm

@[reassoc]
lemma standardOpenIsoSpecChart_hom_awayι
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (standardOpenIsoSpecChart R N j).hom ≫
        Proj.awayι (homogeneousPieces R N)
          (coordinateProduct R N {j})
          (coordinateProduct_mem R N {j}) (by simp) =
      (standardOpen R N j).ι := by
  apply (cancel_epi (standardOpenIsoSpecChart R N j).inv).1
  rw [Iso.inv_hom_id_assoc]
  unfold standardOpenIsoSpecChart
  simp only [Iso.trans_inv, Category.assoc]
  rw [Scheme.isoOfEq_inv_ι]
  exact Proj.basicOpenIsoSpec_inv_ι
    (homogeneousPieces R N) (coordinateProduct R N {j})
      (coordinateProduct_mem R N {j}) (by simp)

@[reassoc]
lemma standardOpenIsoSpecChart_inv_ι
    (R : Type) [CommRing R] (N : ℕ) (j : Fin (N + 1)) :
    (standardOpenIsoSpecChart R N j).inv ≫
        (standardOpen R N j).ι =
      Proj.awayι (homogeneousPieces R N)
        (coordinateProduct R N {j})
        (coordinateProduct_mem R N {j}) (by simp) := by
  unfold standardOpenIsoSpecChart
  simp only [Iso.trans_inv, Category.assoc]
  rw [Scheme.isoOfEq_inv_ι]
  exact Proj.basicOpenIsoSpec_inv_ι
    (homogeneousPieces R N) (coordinateProduct R N {j})
      (coordinateProduct_mem R N {j}) (by simp)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma SpecMap_awayCongrRingEquiv_awayι
    {B σ : Type} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {p q : B} (h : p = q)
    {m : ℕ} (hp : p ∈ 𝒜 m) (hq : q ∈ 𝒜 m) (hm : 0 < m) :
    Spec.map (CommRingCat.ofHom (awayCongrRingEquiv 𝒜 h).toRingHom) ≫
        Proj.awayι 𝒜 p hp hm =
      Proj.awayι 𝒜 q hq hm := by
  subst q
  have hproof : hp = hq := Subsingleton.elim _ _
  subst hq
  have he :
      (awayCongrRingEquiv 𝒜 (rfl : p = p)).toRingHom =
        RingHom.id (HomogeneousLocalization.Away 𝒜 p) := by
    ext x
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective x
    simp [awayCongrRingEquiv]
  rw [he]
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma chartMap_awayι
    (N : ℕ) (j : Fin (N + 1)) (f : R →+* A) :
    Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)) ≫
        Proj.awayι (homogeneousPieces R N)
          (coordinateProduct R N {j})
          (coordinateProduct_mem R N {j}) (by simp) =
      Proj.awayι (homogeneousPieces A N)
          (coordinateProduct A N {j})
          (coordinateProduct_mem A N {j}) (by simp) ≫
        projectiveSpaceMap N f := by
  letI : Algebra R A := f.toAlgebra
  let graded := coefficientGradedMapHom N f
  let hgraded := irrelevant_le_coefficientGradedMapHom N f
  let s := coordinateProduct R N {j}
  have hraw := Proj.awayι_comp_map graded hgraded
    (show 0 < (1 : ℕ) by omega) s (coordinateProduct_mem R N {j})
  let hcoord := coefficientGradedMap_coordinateProduct R N A {j}
  let e := awayCongrRingEquiv (homogeneousPieces A N) hcoord
  have hcongr :
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫
          Proj.awayι (homogeneousPieces A N) (graded s)
            (graded.map_mem (coordinateProduct_mem R N {j})) (by simp) =
        Proj.awayι (homogeneousPieces A N) (coordinateProduct A N {j})
          (coordinateProduct_mem A N {j}) (by simp) := by
    exact SpecMap_awayCongrRingEquiv_awayι
      (homogeneousPieces A N) hcoord
        (graded.map_mem (coordinateProduct_mem R N {j}))
        (coordinateProduct_mem A N {j}) (by simp)
  rw [show chartMapOfRingHom N j f =
      e.toRingHom.comp
        (HomogeneousLocalization.Away.map graded s) by rfl]
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rw [Category.assoc, hraw.symm, ← Category.assoc, hcongr]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveSpaceMap_chart
    (N : ℕ) (j : Fin (N + 1)) (f : R →+* A) :
    ((scheme A N).isoOfEq
        (projectiveSpaceMap_preimage_standardOpen N f j)).hom ≫
        (standardOpenIsoSpecChart A N j).hom ≫
        Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)) =
      (projectiveSpaceMap N f ∣_ standardOpen R N j) ≫
        (standardOpenIsoSpecChart R N j).hom := by
  apply (cancel_mono (standardOpenIsoSpecChart R N j).inv).1
  apply (cancel_mono (standardOpen R N j).ι).1
  let hpre := projectiveSpaceMap_preimage_standardOpen N f j
  let sourceIso := (scheme A N).isoOfEq hpre
  let targetIso := standardOpenIsoSpecChart R N j
  calc
    _ = sourceIso.hom ≫
        (standardOpenIsoSpecChart A N j).hom ≫
        Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)) ≫
        Proj.awayι (homogeneousPieces R N)
          (coordinateProduct R N {j})
          (coordinateProduct_mem R N {j}) (by simp) := by
            simpa only [sourceIso, targetIso, hpre, Category.assoc] using
              congrArg
                (fun q => sourceIso.hom ≫
                  (standardOpenIsoSpecChart A N j).hom ≫
                  Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)) ≫ q)
                (standardOpenIsoSpecChart_inv_ι R N j)
    _ = sourceIso.hom ≫
        (standardOpenIsoSpecChart A N j).hom ≫
        Proj.awayι (homogeneousPieces A N)
          (coordinateProduct A N {j})
          (coordinateProduct_mem A N {j}) (by simp) ≫
        projectiveSpaceMap N f := by
          simpa only [sourceIso, hpre, Category.assoc] using
            congrArg
              (fun q => sourceIso.hom ≫
                (standardOpenIsoSpecChart A N j).hom ≫ q)
              (chartMap_awayι N j f)
    _ = sourceIso.hom ≫ (standardOpen A N j).ι ≫
        projectiveSpaceMap N f := by
          simpa only [sourceIso, hpre, Category.assoc] using
            congrArg (fun q => sourceIso.hom ≫ q ≫ projectiveSpaceMap N f)
              (standardOpenIsoSpecChart_hom_awayι A N j)
    _ = (projectiveSpaceMap N f ⁻¹ᵁ standardOpen R N j).ι ≫
        projectiveSpaceMap N f := by
          simpa only [sourceIso, hpre, Category.assoc] using
            congrArg (fun q => q ≫ projectiveSpaceMap N f)
              (Scheme.isoOfEq_hom_ι (scheme A N) hpre)
    _ = (projectiveSpaceMap N f ∣_ standardOpen R N j) ≫
        (standardOpen R N j).ι :=
          (morphismRestrict_ι (projectiveSpaceMap N f)
            (standardOpen R N j)).symm
    _ = ((projectiveSpaceMap N f ∣_ standardOpen R N j) ≫
          targetIso.hom) ≫ targetIso.inv ≫
            (standardOpen R N j).ι := by
              simp [targetIso, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
theorem projectiveSpaceMap_isPullback
    (N : ℕ) (f : R →+* A) :
    IsPullback
      (projectiveSpaceMap N f)
      (toSpec A N)
      (toSpec R N)
      (Spec.map (CommRingCat.ofHom f)) := by
  let U := standardOpen R N
  let 𝒰 := (scheme R N).openCoverOfIsOpenCover U
    (TopologicalSpace.IsOpenCover.mk (iSup_standardOpen R N))
  apply Scheme.isPullback_of_openCover _ _ _ _ 𝒰
  change ∀ j : Fin (N + 1), IsPullback _ _ _ _
  intro j
  let eA :
      Limits.pullback (projectiveSpaceMap N f) (U j).ι ≅
        Spec (CommRingCat.of (chartRing A N j)) :=
    pullbackRestrictIsoRestrict (projectiveSpaceMap N f) (U j) ≪≫
      (scheme A N).isoOfEq
        (projectiveSpaceMap_preimage_standardOpen N f j) ≪≫
      standardOpenIsoSpecChart A N j
  let eR :
      (U j : Scheme) ≅ Spec (CommRingCat.of (chartRing R N j)) :=
    standardOpenIsoSpecChart R N j
  refine .of_iso (chartIsPullback N j f).flip
    eA.symm eR.symm (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.symm_hom, Iso.eq_inv_comp]
    let p := pullbackRestrictIsoRestrict
      (projectiveSpaceMap N f) (standardOpen R N j)
    let sourceIso := (scheme A N).isoOfEq
      (projectiveSpaceMap_preimage_standardOpen N f j)
    let targetIso := standardOpenIsoSpecChart R N j
    change p.hom ≫ sourceIso.hom ≫
        (standardOpenIsoSpecChart A N j).hom ≫
        Spec.map (CommRingCat.ofHom (chartMapOfRingHom N j f)) ≫
        targetIso.inv =
      Limits.pullback.snd
        (projectiveSpaceMap N f) (standardOpen R N j).ι
    have hchart := projectiveSpaceMap_chart N j f
    have hcongr := congrArg
      (fun q => p.hom ≫ q ≫ targetIso.inv) hchart
    calc
      _ = p.hom ≫
          ((projectiveSpaceMap N f ∣_ standardOpen R N j) ≫
            targetIso.hom) ≫ targetIso.inv := by
              simpa only [p, sourceIso, targetIso, Category.assoc] using hcongr
      _ = p.hom ≫
          (projectiveSpaceMap N f ∣_ standardOpen R N j) := by
            simp [Category.assoc]
      _ = Limits.pullback.snd
          (projectiveSpaceMap N f) (standardOpen R N j).ι :=
            pullbackRestrictIsoRestrict_hom_morphismRestrict _ _
  · simp only [Iso.symm_hom, Iso.eq_inv_comp]
    let p := pullbackRestrictIsoRestrict
      (projectiveSpaceMap N f) (standardOpen R N j)
    let sourceIso := (scheme A N).isoOfEq
      (projectiveSpaceMap_preimage_standardOpen N f j)
    change p.hom ≫ sourceIso.hom ≫
        (standardOpenIsoSpecChart A N j).hom ≫
        Spec.map (CommRingCat.ofHom (chartBaseMap A N j)) =
      Limits.pullback.fst
        (projectiveSpaceMap N f) (standardOpen R N j).ι ≫ toSpec A N
    have hbase := standardOpenIsoSpecChart_hom_SpecMap A N j
    have hcongr := congrArg
      (fun q => p.hom ≫ sourceIso.hom ≫ q) hbase
    calc
      _ = p.hom ≫ sourceIso.hom ≫
          (standardOpen A N j).ι ≫ toSpec A N := by
            simpa only [p, sourceIso, Category.assoc] using hcongr
      _ = p.hom ≫
          (projectiveSpaceMap N f ⁻¹ᵁ standardOpen R N j).ι ≫
            toSpec A N := by
              simpa only [p, sourceIso, Category.assoc] using
                congrArg (fun q => p.hom ≫ q ≫ toSpec A N)
                  (Scheme.isoOfEq_hom_ι (scheme A N)
                    (projectiveSpaceMap_preimage_standardOpen N f j))
      _ = Limits.pullback.fst
            (projectiveSpaceMap N f) (standardOpen R N j).ι ≫
          toSpec A N :=
            pullbackRestrictIsoRestrict_hom_ι_assoc _ _ _
  · dsimp [eR, 𝒰, U]
    simpa only [Category.comp_id] using
      (standardOpenIsoSpecChart_inv_toSpec R N j).symm
  · simp

end

end Submission.ProjectiveBaseChange
