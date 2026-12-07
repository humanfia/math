import Submission.Tower.Cohomology.ActualIdeleClassCyclicHOne
import Submission.External.CFT.AlgebraicNumberTheory.Idele.ClassGroup.TowerBaseChange
import Submission.Tower.Cohomology.HOneInflationRestrictionVanishing
import Submission.Tower.FiniteTopologicalRank

/-!
# Degree-one vanishing for actual idèle classes of finite p-extensions

This module transports the lower subgroup and upper invariant terms through
actual intermediate-field idèle-class groups, then applies
inflation--restriction and cyclic norm-index vanishing by well-founded
induction on the Galois-group cardinality.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open RelativeIdeleGroup.Cohomology
open CyclicCohomology.ProfiniteCohomology.Herbrand

set_option linter.style.haveILetI false

attribute [local instance 1000]
  relativeAdeleRingIntermediateAlgebra

noncomputable section

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

local instance actualIdeleClass_towerRelativeIdeleGroup_commGroup
    (S : Subgroup (L ≃ₐ[K] L)) :
    CommGroup
      (TowerRelativeIdeleGroup K
        (IntermediateField.fixedField S) L) :=
  inferInstance

local instance actualIdeleClass_towerClassGroup_commGroup
    (S : Subgroup (L ≃ₐ[K] L)) :
    CommGroup
      (TowerRelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S) L) :=
  inferInstance

noncomputable def actualIdeleClassLowerClassEquiv
    (S : Subgroup (L ≃ₐ[K] L)) :
    RelativeIdeleGroup.ClassGroup K L ≃*
      RelativeIdeleGroup.ClassGroup (IntermediateField.fixedField S) L :=
  (TowerRelativeIdeleGroup.classGroupEquiv
      K (IntermediateField.fixedField S) L).symm.trans
    (towerRelativeIdeleClassBaseChangeMulEquiv
      K (IntermediateField.fixedField S) L)

omit [IsGalois K L] in
theorem actualIdeleClassLowerClassEquiv_smul
    (S : Subgroup (L ≃ₐ[K] L))
    (s : S) (x : RelativeIdeleGroup.ClassGroup K L) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction
      (IntermediateField.fixedField S) L
    actualIdeleClassLowerClassEquiv S (s.1 • x) =
      IntermediateField.subgroupEquivAlgEquiv S s •
        actualIdeleClassLowerClassEquiv S x := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  have hs :
      (IntermediateField.subgroupEquivAlgEquiv S s).restrictScalars K =
        s.1 := by
    ext y
    rfl
  simpa [actualIdeleClassLowerClassEquiv, hs] using
    (towerRelativeIdeleClassBaseChangeMulEquiv_smul
      K (IntermediateField.fixedField S) L
        (IntermediateField.subgroupEquivAlgEquiv S s) x)

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
theorem actualRelativeAdeleEmbedding_unflatten
    (S : Subgroup (L ≃ₐ[K] L))
    (a : RelativeAdeleRing K (IntermediateField.fixedField S)) :
    towerRelativeAdeleUnflatten K (IntermediateField.fixedField S) L
        (RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a) =
      a ⊗ₜ[IntermediateField.fixedField S] (1 : L) := by
  have hflatten :
      towerRelativeAdeleFlatten K (IntermediateField.fixedField S) L
          (towerRelativeAdeleUnflatten K
            (IntermediateField.fixedField S) L
            (RelativeIdeleGroup.adeleEmbedding
              (IsScalarTower.toAlgHom K
                (IntermediateField.fixedField S) L) a)) =
        RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a :=
    (towerRelativeAdeleRingEquiv K
      (IntermediateField.fixedField S) L).apply_symm_apply
        (RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a)
  apply
    (towerRelativeAdeleRingEquiv K
      (IntermediateField.fixedField S) L).injective
  change
    towerRelativeAdeleFlatten K (IntermediateField.fixedField S) L
        (towerRelativeAdeleUnflatten K
          (IntermediateField.fixedField S) L
          (RelativeIdeleGroup.adeleEmbedding
            (IsScalarTower.toAlgHom K
              (IntermediateField.fixedField S) L) a)) =
      towerRelativeAdeleFlatten K (IntermediateField.fixedField S) L
        (a ⊗ₜ[IntermediateField.fixedField S] (1 : L))
  rw [hflatten]
  rw [towerRelativeAdeleFlatten_tmul]
  simp only [map_one, mul_one]
  rfl

omit [NumberField L] [FiniteDimensional K L] [IsGalois K L] in
theorem actualRelativeIdeleEmbedding_unflatten
    (S : Subgroup (L ≃ₐ[K] L))
    (a : RelativeIdeleGroup K (IntermediateField.fixedField S)) :
    (towerRelativeIdeleEquiv K
      (IntermediateField.fixedField S) L).symm
        (RelativeIdeleGroup.ideleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a) =
      (Units.map
        (Algebra.TensorProduct.includeLeft
          (R := IntermediateField.fixedField S)
          (S := IntermediateField.fixedField S)
          (A := RelativeAdeleRing K (IntermediateField.fixedField S))
          (B := L)).toRingHom a :
        TowerRelativeIdeleGroup K
          (IntermediateField.fixedField S) L) := by
  apply Units.ext
  exact actualRelativeAdeleEmbedding_unflatten S
    (a : RelativeAdeleRing K (IntermediateField.fixedField S))

omit [IsGalois K L] in
theorem actualRelativeIdeleClassEmbedding_towerBaseChange
    (S : Subgroup (L ≃ₐ[K] L))
    (c : RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S)) :
    actualIdeleClassLowerClassEquiv S
        (RelativeIdeleGroup.classEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) c) =
      RelativeIdeleGroup.classInclusion
        (IntermediateField.fixedField S) L
        (relativeIdeleClassBaseChangeMulEquiv
          (K := K) (L := IntermediateField.fixedField S) c) := by
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup
          (IntermediateField.fixedField S) L)
        (towerRelativeIdeleBaseChangeMulEquiv K
          (IntermediateField.fixedField S) L
          ((towerRelativeIdeleEquiv K
            (IntermediateField.fixedField S) L).symm
            (RelativeIdeleGroup.ideleEmbedding
              (IsScalarTower.toAlgHom K
                (IntermediateField.fixedField S) L) a))) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup
          (IntermediateField.fixedField S) L)
        (RelativeIdeleGroup.inclusion
          (IntermediateField.fixedField S) L
          (relativeIdeleBaseChangeMulEquiv
            (K := K) (L := IntermediateField.fixedField S) a))
  apply congrArg
    (QuotientGroup.mk'
      (RelativeIdeleGroup.principalSubgroup
        (IntermediateField.fixedField S) L))
  rw [actualRelativeIdeleEmbedding_unflatten S a]
  exact towerRelativeIdeleBaseChangeMulEquiv_includeLeft
    K (IntermediateField.fixedField S) L a

omit [NumberField L] in
theorem actualRelativeAdeleEmbedding_conjugation
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal]
    (σ : L ≃ₐ[K] L)
    (a : RelativeAdeleRing K (IntermediateField.fixedField S)) :
    RelativeIdeleGroup.adeleEmbedding
        (IsScalarTower.toAlgHom K
          (IntermediateField.fixedField S) L)
        (RelativeIdeleGroup.conjugation K
          (IntermediateField.fixedField S)
          (IsGalois.normalAutEquivQuotient S
            (QuotientGroup.mk' S σ)) a) =
      RelativeIdeleGroup.conjugation K L σ
        (RelativeIdeleGroup.adeleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
      simp only [RelativeIdeleGroup.conjugation_tmul,
        RelativeIdeleGroup.adeleEmbedding,
        RelativeIdeleGroup.scalarEmbedding_tmul]
      congr 1
      change
        algebraMap (IntermediateField.fixedField S) L
            ((AlgEquiv.restrictNormalHom
              (IntermediateField.fixedField S) σ) x) =
          σ (algebraMap (IntermediateField.fixedField S) L x)
      exact AlgEquiv.restrictNormal_commutes σ
        (IntermediateField.fixedField S) x
  | add x y hx hy =>
      simp only [map_add, hx, hy]

omit [NumberField L] in
theorem actualRelativeIdeleEmbedding_conjugation
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal]
    (σ : L ≃ₐ[K] L)
    (a : RelativeIdeleGroup K (IntermediateField.fixedField S)) :
    RelativeIdeleGroup.ideleEmbedding
        (IsScalarTower.toAlgHom K
          (IntermediateField.fixedField S) L)
        ((IsGalois.normalAutEquivQuotient S
          (QuotientGroup.mk' S σ)) • a) =
      σ •
        RelativeIdeleGroup.ideleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a := by
  apply Units.ext
  exact actualRelativeAdeleEmbedding_conjugation S σ
    (a : RelativeAdeleRing K (IntermediateField.fixedField S))

omit [NumberField L] in
theorem actualRelativeIdeleClassEmbedding_conjugation
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal]
    (σ : L ≃ₐ[K] L)
    (c : RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S)) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction K
      (IntermediateField.fixedField S)
    RelativeIdeleGroup.classEmbedding
        (IsScalarTower.toAlgHom K
          (IntermediateField.fixedField S) L)
        ((IsGalois.normalAutEquivQuotient S
          (QuotientGroup.mk' S σ)) • c) =
      σ • RelativeIdeleGroup.classEmbedding
        (IsScalarTower.toAlgHom K
          (IntermediateField.fixedField S) L) c := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K
    (IntermediateField.fixedField S)
  refine QuotientGroup.induction_on c ?_
  intro a
  change
    QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (RelativeIdeleGroup.ideleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L)
          ((IsGalois.normalAutEquivQuotient S
            (QuotientGroup.mk' S σ)) • a)) =
      QuotientGroup.mk'
        (RelativeIdeleGroup.principalSubgroup K L)
        (σ • RelativeIdeleGroup.ideleEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) a)
  rw [actualRelativeIdeleEmbedding_conjugation S σ a]

noncomputable def actualIdeleClassLowerHOneIso
    (S : Subgroup (L ≃ₐ[K] L)) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction
      (IntermediateField.fixedField S) L
    let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L)
    let Lower := Rep.ofMulDistribMulAction
      (L ≃ₐ[IntermediateField.fixedField S] L)
      (RelativeIdeleGroup.ClassGroup (IntermediateField.fixedField S) L)
    groupCohomology (Rep.res S.subtype Full) 1 ≅
      groupCohomology Lower 1 := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  let Lower := Rep.ofMulDistribMulAction
    (L ≃ₐ[IntermediateField.fixedField S] L)
    (RelativeIdeleGroup.ClassGroup (IntermediateField.fixedField S) L)
  let eMul := actualIdeleClassLowerClassEquiv S
  let eLin := (MulEquiv.toAdditive eMul).toIntLinearEquiv
    (modM := (Rep.res S.subtype Full).hV2)
    (modM₂ := Lower.hV2)
  apply groupCohomology.mapIso
    (IntermediateField.subgroupEquivAlgEquiv S) eLin
  intro s
  apply DFunLike.ext _ _
  intro x
  change eLin ((Rep.res S.subtype Full).ρ s x) =
    Lower.ρ (IntermediateField.subgroupEquivAlgEquiv S s) (eLin x)
  exact congrArg Additive.ofMul
    (actualIdeleClassLowerClassEquiv_smul S s x.toMul)

noncomputable def actualIdeleClassLowerFixedClassEquiv
    (S : Subgroup (L ≃ₐ[K] L)) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction
      (IntermediateField.fixedField S) L
    fixedSubgroup S (RelativeIdeleGroup.ClassGroup K L) ≃*
      fixedSubgroup
        (L ≃ₐ[IntermediateField.fixedField S] L)
        (RelativeIdeleGroup.ClassGroup
          (IntermediateField.fixedField S) L) := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  let e := actualIdeleClassLowerClassEquiv S
  let eQ := IntermediateField.subgroupEquivAlgEquiv S
  refine
    { toFun := fun x => ⟨e x.1, ?_⟩
      invFun := fun y => ⟨e.symm y.1, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_ }
  · intro tau
    let s : S := eQ.symm tau
    calc
      tau • e x.1 = eQ s • e x.1 := by
        rw [eQ.apply_symm_apply]
      _ = e (s.1 • x.1) :=
        (actualIdeleClassLowerClassEquiv_smul S s x.1).symm
      _ = e x.1 := congrArg e (x.2 s)
  · intro s
    apply e.injective
    calc
      e (s.1 • e.symm y.1) = eQ s • e (e.symm y.1) :=
        actualIdeleClassLowerClassEquiv_smul S s (e.symm y.1)
      _ = eQ s • y.1 := by rw [e.apply_symm_apply]
      _ = y.1 := y.2 (eQ s)
      _ = e (e.symm y.1) := (e.apply_symm_apply y.1).symm
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  · intro y
    apply Subtype.ext
    exact e.apply_symm_apply y.1
  · intro x y
    apply Subtype.ext
    exact e.map_mul x.1 y.1

noncomputable def actualIdeleClassUpperClassEquiv
    (S : Subgroup (L ≃ₐ[K] L)) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction
      (IntermediateField.fixedField S) L
    RelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S) ≃*
      fixedSubgroup S (RelativeIdeleGroup.ClassGroup K L) := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  exact
    (relativeIdeleClassBaseChangeMulEquiv
      (K := K) (L := IntermediateField.fixedField S)).trans
      ((baseIdeleClassEquivFixed
        (IntermediateField.fixedField S) L).trans
        (actualIdeleClassLowerFixedClassEquiv S).symm)

theorem actualIdeleClassUpperClassEquiv_coe
    (S : Subgroup (L ≃ₐ[K] L))
    (c : RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S)) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction
      (IntermediateField.fixedField S) L
    ((actualIdeleClassUpperClassEquiv S c :
        fixedSubgroup S (RelativeIdeleGroup.ClassGroup K L)) :
      RelativeIdeleGroup.ClassGroup K L) =
      RelativeIdeleGroup.classEmbedding
        (IsScalarTower.toAlgHom K
          (IntermediateField.fixedField S) L) c := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  apply (actualIdeleClassLowerClassEquiv S).injective
  rw [actualRelativeIdeleClassEmbedding_towerBaseChange S c]
  simp [actualIdeleClassUpperClassEquiv, actualIdeleClassLowerFixedClassEquiv,
    baseIdeleClassEquivFixed_coe]

noncomputable def actualIdeleClassUpperFixedAddEquiv
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal] :
    letI := ideleClassMulDistribMulAction K L
    let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L)
    (Full.quotientToInvariants S).V ≃+
      Additive (RelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S)) := by
  letI := ideleClassMulDistribMulAction K L
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  let e := actualIdeleClassUpperClassEquiv S
  refine
    { toFun := fun x =>
        Additive.ofMul (e.symm ⟨x.1.toMul, ?_⟩)
      invFun := fun y =>
        ⟨Additive.ofMul (e y.toMul).1, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro s
    exact congrArg Additive.toMul (x.2 s)
  · intro s
    exact congrArg Additive.ofMul ((e y.toMul).2 s)
  · intro x
    apply Subtype.ext
    exact congrArg Additive.ofMul
      (congrArg Subtype.val (e.apply_symm_apply ⟨x.1.toMul, by
        intro s
        exact congrArg Additive.toMul (x.2 s)⟩))
  · intro y
    exact congrArg Additive.ofMul (e.symm_apply_apply y.toMul)
  · intro x y
    exact congrArg Additive.ofMul
      (e.symm.map_mul
        ⟨x.1.toMul, fun s => congrArg Additive.toMul (x.2 s)⟩
        ⟨y.1.toMul, fun s => congrArg Additive.toMul (y.2 s)⟩)

theorem actualIdeleClassUpperFixedAddEquiv_symm_comm_mk
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal]
    (σ : L ≃ₐ[K] L)
    (c : Additive (RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S))) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction K
      (IntermediateField.fixedField S)
    let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L)
    let Upper := Rep.ofMulDistribMulAction
      (IntermediateField.fixedField S ≃ₐ[K]
        IntermediateField.fixedField S)
      (RelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S))
    (actualIdeleClassUpperFixedAddEquiv S).symm
        (Upper.ρ
          (IsGalois.normalAutEquivQuotient S
            (QuotientGroup.mk' S σ)) c) =
      (Full.quotientToInvariants S).ρ
        (QuotientGroup.mk' S σ)
        ((actualIdeleClassUpperFixedAddEquiv S).symm c) := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K
    (IntermediateField.fixedField S)
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  let Upper := Rep.ofMulDistribMulAction
    (IntermediateField.fixedField S ≃ₐ[K]
      IntermediateField.fixedField S)
    (RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S))
  apply Subtype.ext
  change
    Additive.ofMul
        ((actualIdeleClassUpperClassEquiv S
          (IsGalois.normalAutEquivQuotient S
            (QuotientGroup.mk' S σ) • c.toMul)).1) =
      Additive.ofMul
        (σ • (actualIdeleClassUpperClassEquiv S c.toMul).1)
  apply congrArg Additive.ofMul
  calc
    (actualIdeleClassUpperClassEquiv S
        (IsGalois.normalAutEquivQuotient S
          (QuotientGroup.mk' S σ) • c.toMul)).1 =
        RelativeIdeleGroup.classEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L)
          (IsGalois.normalAutEquivQuotient S
            (QuotientGroup.mk' S σ) • c.toMul) :=
      actualIdeleClassUpperClassEquiv_coe S _
    _ = σ • RelativeIdeleGroup.classEmbedding
          (IsScalarTower.toAlgHom K
            (IntermediateField.fixedField S) L) c.toMul :=
      actualRelativeIdeleClassEmbedding_conjugation S σ c.toMul
    _ = σ • (actualIdeleClassUpperClassEquiv S c.toMul).1 := by
      rw [actualIdeleClassUpperClassEquiv_coe S c.toMul]

theorem actualIdeleClassUpperFixedAddEquiv_symm_comm
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal]
    (q : (L ≃ₐ[K] L) ⧸ S)
    (c : Additive (RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S))) :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction K
      (IntermediateField.fixedField S)
    let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L)
    let Upper := Rep.ofMulDistribMulAction
      (IntermediateField.fixedField S ≃ₐ[K]
        IntermediateField.fixedField S)
      (RelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S))
    (actualIdeleClassUpperFixedAddEquiv S).symm
        (Upper.ρ (IsGalois.normalAutEquivQuotient S q) c) =
      (Full.quotientToInvariants S).ρ q
        ((actualIdeleClassUpperFixedAddEquiv S).symm c) := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K
    (IntermediateField.fixedField S)
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  let Upper := Rep.ofMulDistribMulAction
    (IntermediateField.fixedField S ≃ₐ[K]
      IntermediateField.fixedField S)
    (RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S))
  refine QuotientGroup.induction_on q ?_
  intro σ
  exact actualIdeleClassUpperFixedAddEquiv_symm_comm_mk S σ c

noncomputable def actualIdeleClassUpperHOneIso
    (S : Subgroup (L ≃ₐ[K] L)) [S.Normal] :
    letI := ideleClassMulDistribMulAction K L
    letI := ideleClassMulDistribMulAction K
      (IntermediateField.fixedField S)
    let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
      (RelativeIdeleGroup.ClassGroup K L)
    let Upper := Rep.ofMulDistribMulAction
      (IntermediateField.fixedField S ≃ₐ[K]
        IntermediateField.fixedField S)
      (RelativeIdeleGroup.ClassGroup K
        (IntermediateField.fixedField S))
    groupCohomology (Full.quotientToInvariants S) 1 ≅
      groupCohomology Upper 1 := by
  letI := ideleClassMulDistribMulAction K L
  letI := ideleClassMulDistribMulAction K
    (IntermediateField.fixedField S)
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  let Upper := Rep.ofMulDistribMulAction
    (IntermediateField.fixedField S ≃ₐ[K]
      IntermediateField.fixedField S)
    (RelativeIdeleGroup.ClassGroup K
      (IntermediateField.fixedField S))
  let e := (actualIdeleClassUpperFixedAddEquiv S).symm.toIntLinearEquiv
    (modM := Upper.hV2)
    (modM₂ := (Full.quotientToInvariants S).hV2)
  let eH : groupCohomology Upper 1 ≅
      groupCohomology (Full.quotientToInvariants S) 1 := by
    apply groupCohomology.mapIso
      (IsGalois.normalAutEquivQuotient S).symm e
    intro τ
    apply DFunLike.ext _ _
    intro c
    change (actualIdeleClassUpperFixedAddEquiv S).symm
        (Upper.ρ τ c) =
      (Full.quotientToInvariants S).ρ
        ((IsGalois.normalAutEquivQuotient S).symm τ)
        ((actualIdeleClassUpperFixedAddEquiv S).symm c)
    simpa using
      (actualIdeleClassUpperFixedAddEquiv_symm_comm S
        ((IsGalois.normalAutEquivQuotient S).symm τ) c)
  exact eH.symm

theorem actualRelativeIdeleClass_hOne_isZero_isCyclic
    (hcyclic : IsCyclic (L ≃ₐ[K] L)) :
    letI := ideleClassMulDistribMulAction K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) 1) := by
  letI := ideleClassMulDistribMulAction K L
  letI : IsCyclic (L ≃ₐ[K] L) := hcyclic
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  exact actualRelativeIdeleClass_hOne_isZero_cyclic σ hσ

private theorem actualIdeleClass_subgroup_card_lt_of_ne_top
    {Q : Type*} [Group Q] [Finite Q]
    (S : Subgroup Q) (hS : S ≠ ⊤) :
    Nat.card S < Nat.card Q := by
  letI := Fintype.ofFinite Q
  letI := Fintype.ofFinite S
  simpa only [Nat.card_eq_fintype_card] using
    (Fintype.card_lt_of_injective_not_surjective
      S.subtype S.subtype_injective (by
        intro hsurj
        apply hS
        rw [eq_top_iff]
        intro q _
        obtain ⟨s, hs⟩ := hsurj q
        rw [← hs]
        exact s.property))

end

noncomputable section

theorem actualRelativeIdeleClass_hOne_isZero_pGroup
    (K L : Type)
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (p : ℕ) [Fact p.Prime]
    (hP : IsPGroup p (L ≃ₐ[K] L)) :
    letI := ideleClassMulDistribMulAction K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
        (RelativeIdeleGroup.ClassGroup K L)) 1) := by
  classical
  letI : Finite (L ≃ₐ[K] L) := inferInstance
  letI := ideleClassMulDistribMulAction K L
  by_cases hcyclic : IsCyclic (L ≃ₐ[K] L)
  · exact actualRelativeIdeleClass_hOne_isZero_isCyclic hcyclic
  have hnotSubsingleton : ¬ Subsingleton (L ≃ₐ[K] L) := by
    intro hsub
    letI : Subsingleton (L ≃ₐ[K] L) := hsub
    exact hcyclic inferInstance
  letI : Nontrivial (L ≃ₐ[K] L) :=
    not_subsingleton_iff_nontrivial.mp hnotSubsingleton
  obtain ⟨S, hScoatom, _⟩ :=
    FiniteTopologicalRank.finite_group_exists_coatom_over
      (⊥ : Subgroup (L ≃ₐ[K] L)) (by exact bot_lt_top)
  letI hSnormal : S.Normal :=
    FiniteTopologicalRank.IsPGroup.coatom_normal p hP S hScoatom
  have hSneTop : S ≠ ⊤ := hScoatom.1
  letI := ideleClassMulDistribMulAction K
    (IntermediateField.fixedField S)
  letI := ideleClassMulDistribMulAction
    (IntermediateField.fixedField S) L
  have hLowerP : IsPGroup p
      (L ≃ₐ[IntermediateField.fixedField S] L) :=
    (hP.to_subgroup S).of_equiv
      (IntermediateField.subgroupEquivAlgEquiv S)
  have hLowerCard :
      Nat.card (L ≃ₐ[IntermediateField.fixedField S] L) <
        Nat.card (L ≃ₐ[K] L) := by
    calc
      Nat.card (L ≃ₐ[IntermediateField.fixedField S] L) =
          Nat.card S :=
        Nat.card_congr
          (IntermediateField.subgroupEquivAlgEquiv S).symm.toEquiv
      _ < Nat.card (L ≃ₐ[K] L) :=
        actualIdeleClass_subgroup_card_lt_of_ne_top S hSneTop
  have hUpperCard : Nat.card ((L ≃ₐ[K] L) ⧸ S) = p := by
    exact (Subgroup.index_eq_card S).symm.trans
      (FiniteTopologicalRank.IsPGroup.coatom_index_eq_p
        p hP S hScoatom)
  have hUpperCyclic : IsCyclic ((L ≃ₐ[K] L) ⧸ S) :=
    isCyclic_of_prime_card hUpperCard
  have hActualUpperCyclic : IsCyclic
      (IntermediateField.fixedField S ≃ₐ[K]
        IntermediateField.fixedField S) :=
    (IsGalois.normalAutEquivQuotient S).isCyclic.1 hUpperCyclic
  have hUpper : IsZero (groupCohomology
      (Rep.ofMulDistribMulAction
        (IntermediateField.fixedField S ≃ₐ[K]
          IntermediateField.fixedField S)
        (RelativeIdeleGroup.ClassGroup K
          (IntermediateField.fixedField S))) 1) :=
    actualRelativeIdeleClass_hOne_isZero_isCyclic
      (K := K) (L := IntermediateField.fixedField S)
      hActualUpperCyclic
  have hLower : IsZero (groupCohomology
      (Rep.ofMulDistribMulAction
        (L ≃ₐ[IntermediateField.fixedField S] L)
        (RelativeIdeleGroup.ClassGroup
          (IntermediateField.fixedField S) L)) 1) :=
    actualRelativeIdeleClass_hOne_isZero_pGroup
      (IntermediateField.fixedField S) L p hLowerP
  let Full := Rep.ofMulDistribMulAction (L ≃ₐ[K] L)
    (RelativeIdeleGroup.ClassGroup K L)
  have hquotient : IsZero
      (groupCohomology (Full.quotientToInvariants S) 1) :=
    hUpper.of_iso (actualIdeleClassUpperHOneIso S)
  have hsubgroup : IsZero
      (groupCohomology (Rep.res S.subtype Full) 1) :=
    hLower.of_iso (actualIdeleClassLowerHOneIso S)
  exact hOne_isZero_of_normal Full S hquotient hsubgroup
termination_by Nat.card (L ≃ₐ[K] L)
decreasing_by assumption

end

end Submission.Tower.Cohomology
