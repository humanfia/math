import Submission.Tower.Cohomology.FiniteStageUnitNorms
import Mathlib.Algebra.Group.Action.Units
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# Units in the maximal unramified pro-three tower

This file realizes the unit module occurring in the Wingberg route as the
units of the integral closure of `ℤ` in `maximalUnramifiedProPF F 3`.
The Krull Galois action preserves integral elements, hence acts on this unit
group.  Every tower unit and its inverse lie in one finite normal stage, so
this concrete group is the directed union of the finite-stage unit groups.

No class-field theory, principalization, or global duality is used here.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- The maximal everywhere-unramified pro-three field used throughout the
tower construction. -/
noncomputable abbrev TowerField := maximalUnramifiedProPF F 3

/-- The integral closure of `ℤ` in the full (generally infinite) tower. -/
abbrev TowerIntegers := 𝓞 (TowerField F)

/-- The multiplicative group of integral units in the full tower. -/
abbrev TowerUnitGroup := (TowerIntegers F)ˣ

/-- The Galois group of the full tower. -/
abbrev TowerGaloisGroup := MaxUnramifiedProPGaloisGroup F 3

/-- Forget a tower unit first to its integral value and then to its field
value. -/
noncomputable def towerUnitFieldMap : TowerUnitGroup F →* TowerField F :=
  (SubringClass.subtype (integralClosure ℤ (TowerField F))).toMonoidHom.comp
    (Units.coeHom (TowerIntegers F))

@[simp]
theorem towerUnitFieldMap_apply (u : TowerUnitGroup F) :
    towerUnitFieldMap F u = (u.val : TowerField F) :=
  rfl

theorem towerUnitFieldMap_injective :
    Function.Injective (towerUnitFieldMap F) := by
  intro u v huv
  apply Units.ext
  apply RingOfIntegers.ext
  exact huv

/-- Inclusion of a finite-stage unit group into the full tower-unit group. -/
noncomputable def stageUnitMap
    (L : FiniteStageUnitNorms.Stage F) :
    FiniteStageUnitNorms.UnitGroup L.field →* TowerUnitGroup F :=
  Units.map
    (RingOfIntegers.mapRingHom
      (L.field.val : L.field →+* TowerField F)).toMonoidHom

@[simp]
theorem stageUnitMap_coe
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    (((stageUnitMap F L u : TowerUnitGroup F) : TowerIntegers F) :
        TowerField F) = (u : L.field) :=
  rfl

@[simp]
theorem towerUnitFieldMap_stageUnitMap
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    towerUnitFieldMap F (stageUnitMap F L u) = (u.val : L.field) :=
  rfl

/-- The inclusion of finite-stage units is injective. -/
theorem stageUnitMap_injective
    (L : FiniteStageUnitNorms.Stage F) :
    Function.Injective (stageUnitMap F L) := by
  apply Units.map_injective
  intro x y hxy
  apply RingOfIntegers.ext
  apply Subtype.val_injective
  exact congrArg
    (fun z : TowerIntegers F ↦ (z : TowerField F)) hxy

/-- Inclusion of unit groups along an inclusion of finite tower stages. -/
noncomputable def stageUnitInclusion
    {L M : FiniteStageUnitNorms.Stage F} (hLM : L.field ≤ M.field) :
    FiniteStageUnitNorms.UnitGroup L.field →*
      FiniteStageUnitNorms.UnitGroup M.field :=
  Units.map
    (RingOfIntegers.mapRingHom
      (IntermediateField.inclusion hLM).toRingHom).toMonoidHom

@[simp]
theorem stageUnitInclusion_coe
    {L M : FiniteStageUnitNorms.Stage F} (hLM : L.field ≤ M.field)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    ((stageUnitInclusion F hLM u).val : M.field) =
      IntermediateField.inclusion hLM (u.val : L.field) :=
  rfl

/-- Stage inclusions are injective. -/
theorem stageUnitInclusion_injective
    {L M : FiniteStageUnitNorms.Stage F} (hLM : L.field ≤ M.field) :
    Function.Injective (stageUnitInclusion F hLM) := by
  apply Units.map_injective
  intro x y hxy
  apply RingOfIntegers.ext
  apply (IntermediateField.inclusion hLM).injective
  exact congrArg
    (fun z : integralClosure ℤ M.field ↦ (z : M.field)) hxy

/-- Inclusion through a larger finite stage agrees with direct inclusion
into the full tower. -/
theorem stageUnitMap_comp_stageUnitInclusion
    {L M : FiniteStageUnitNorms.Stage F} (hLM : L.field ≤ M.field) :
    (stageUnitMap F M).comp (stageUnitInclusion F hLM) =
      stageUnitMap F L := by
  apply MonoidHom.ext
  intro u
  apply Units.ext
  apply RingOfIntegers.ext
  rfl

/-- Every unit of the infinite tower, together with its inverse, descends to
one finite normal intermediate field.  Thus the full tower-unit group is the
directed union of the finite-stage unit groups. -/
theorem exists_stageUnit_preimage (u : TowerUnitGroup F) :
    ∃ (L : FiniteStageUnitNorms.Stage F)
      (uL : FiniteStageUnitNorms.UnitGroup L.field),
      stageUnitMap F L uL = u := by
  classical
  let Kinf := TowerField F
  letI : Normal F Kinf := by
    exact MaxUnramifiedProPGaloisGroup.normal_maximalUnramifiedProPF F 3
  let x : Kinf := ((u : TowerIntegers F) : Kinf)
  let y : Kinf := (((u⁻¹ : TowerUnitGroup F) : TowerIntegers F) : Kinf)
  let E : IntermediateField F Kinf := IntermediateField.adjoin F ({x, y} : Set Kinf)
  letI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      Algebra.IsIntegral.isIntegral z
  let Lfield : IntermediateField F Kinf :=
    IntermediateField.normalClosure F E Kinf
  letI : FiniteDimensional F Lfield :=
    normalClosure.is_finiteDimensional F E Kinf
  letI : Normal F Lfield := normalClosure.normal F E Kinf
  let L : FiniteStageUnitNorms.Stage F :=
    { field := Lfield
      finiteDimensional := inferInstance
      normal := inferInstance }
  letI : FiniteDimensional F L.field := L.finiteDimensional
  letI : NumberField L.field := NumberField.of_module_finite F L.field
  have hxE : x ∈ E := by
    dsimp only [E]
    exact IntermediateField.subset_adjoin F ({x, y} : Set Kinf)
      (Set.mem_insert x {y})
  have hyE : y ∈ E := by
    dsimp only [E]
    exact IntermediateField.subset_adjoin F ({x, y} : Set Kinf)
      (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hxL : x ∈ L.field :=
    IntermediateField.le_normalClosure E hxE
  have hyL : y ∈ L.field :=
    IntermediateField.le_normalClosure E hyE
  let xL : L.field := ⟨x, hxL⟩
  let yL : L.field := ⟨y, hyL⟩
  have hxInt : IsIntegral ℤ xL := by
    apply (isIntegral_algHom_iff
      (L.field.val.restrictScalars ℤ) Subtype.val_injective).mp
    exact u.val.property
  have hyInt : IsIntegral ℤ yL := by
    apply (isIntegral_algHom_iff
      (L.field.val.restrictScalars ℤ) Subtype.val_injective).mp
    exact u.inv.property
  let xO : 𝓞 L.field := ⟨xL, hxInt⟩
  let yO : 𝓞 L.field := ⟨yL, hyInt⟩
  have hxy : xO * yO = 1 := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    dsimp only [xO, yO, xL, yL, x, y, Kinf]
    exact congrArg
      (fun z : TowerIntegers F ↦ (z : TowerField F)) u.val_inv
  have hyx : yO * xO = 1 := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    dsimp only [xO, yO, xL, yL, x, y, Kinf]
    exact congrArg
      (fun z : TowerIntegers F ↦ (z : TowerField F)) u.inv_val
  let uL : FiniteStageUnitNorms.UnitGroup L.field :=
    ⟨xO, yO, hxy, hyx⟩
  refine ⟨L, uL, ?_⟩
  apply Units.ext
  apply RingOfIntegers.ext
  rfl

/-- Every finite collection of tower units is contained in one common finite
normal stage. -/
theorem exists_stageUnit_preimages (S : Finset (TowerUnitGroup F)) :
    ∃ L : FiniteStageUnitNorms.Stage F,
      ∀ u ∈ S, ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨FiniteStageUnitNorms.Stage.bot F, ?_⟩
      intro u hu
      simp at hu
  | @insert u S hu ih =>
      obtain ⟨Lu, uLu, huLu⟩ := exists_stageUnit_preimage F u
      obtain ⟨LS, hLS⟩ := ih
      let L := FiniteStageUnitNorms.Stage.sup F Lu LS
      refine ⟨L, ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with hvu | hvS
      · subst v
        refine ⟨stageUnitInclusion F
          (FiniteStageUnitNorms.Stage.le_sup_left F Lu LS) uLu, ?_⟩
        have hcomp := congrArg
          (fun f : FiniteStageUnitNorms.UnitGroup Lu.field →*
              TowerUnitGroup F ↦ f uLu)
          (stageUnitMap_comp_stageUnitInclusion F
            (FiniteStageUnitNorms.Stage.le_sup_left F Lu LS))
        have hcomp' :
            stageUnitMap F (FiniteStageUnitNorms.Stage.sup F Lu LS)
                (stageUnitInclusion F
                  (FiniteStageUnitNorms.Stage.le_sup_left F Lu LS) uLu) =
              stageUnitMap F Lu uLu := by
          simpa only [MonoidHom.coe_comp, Function.comp_apply] using hcomp
        exact hcomp'.trans huLu
      · obtain ⟨vLS, hvLS⟩ := hLS v hvS
        refine ⟨stageUnitInclusion F
          (FiniteStageUnitNorms.Stage.le_sup_right F Lu LS) vLS, ?_⟩
        have hcomp := congrArg
          (fun f : FiniteStageUnitNorms.UnitGroup LS.field →*
              TowerUnitGroup F ↦ f vLS)
          (stageUnitMap_comp_stageUnitInclusion F
            (FiniteStageUnitNorms.Stage.le_sup_right F Lu LS))
        have hcomp' :
            stageUnitMap F (FiniteStageUnitNorms.Stage.sup F Lu LS)
                (stageUnitInclusion F
                  (FiniteStageUnitNorms.Stage.le_sup_right F Lu LS) vLS) =
              stageUnitMap F LS vLS := by
          simpa only [MonoidHom.coe_comp, Function.comp_apply] using hcomp
        exact hcomp'.trans hvLS

/-- The field-automorphism action on integral elements induces the expected
action by group automorphisms on tower units. -/
noncomputable instance towerUnitGroupMulDistribMulAction :
    MulDistribMulAction (TowerGaloisGroup F) (TowerUnitGroup F) :=
  Units.mulDistribMulActionRight

/-- Inclusion of base-field units into the full tower. -/
noncomputable def baseUnitMap :
    FiniteStageUnitNorms.UnitGroup F →* TowerUnitGroup F :=
  Units.map
    (RingOfIntegers.mapRingHom
      (algebraMap F (TowerField F))).toMonoidHom

@[simp]
theorem baseUnitMap_coe (u : FiniteStageUnitNorms.UnitGroup F) :
    ((baseUnitMap F u).val : TowerField F) =
      algebraMap F (TowerField F) (u.val : F) :=
  rfl

@[simp]
theorem towerUnitFieldMap_baseUnitMap
    (u : FiniteStageUnitNorms.UnitGroup F) :
    towerUnitFieldMap F (baseUnitMap F u) =
      algebraMap F (TowerField F) (u.val : F) :=
  rfl

@[simp]
theorem unitNormToBase_field_coe
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    ((FiniteStageUnitNorms.unitNormToBase F L u).val : F) =
      Algebra.norm F (u.val : L.field) :=
  rfl

theorem baseUnitMap_injective : Function.Injective (baseUnitMap F) := by
  apply Units.map_injective
  intro x y hxy
  apply RingOfIntegers.ext
  apply (algebraMap F (TowerField F)).injective
  exact congrArg (fun z : TowerIntegers F ↦ (z : TowerField F)) hxy

/-- Base-field units are fixed by every tower automorphism. -/
theorem baseUnitMap_mem_fixedPoints
    (u : FiniteStageUnitNorms.UnitGroup F) :
    baseUnitMap F u ∈
      FixedPoints.subgroup (TowerGaloisGroup F)
        (TowerUnitGroup F) := by
  intro σ
  apply Units.ext
  apply RingOfIntegers.ext
  exact σ.commutes (u.val : F)

/-- The base-unit inclusion, with codomain restricted to the fixed tower
units. -/
noncomputable def baseUnitToFixed :
    FiniteStageUnitNorms.UnitGroup F →*
      FixedPoints.subgroup (TowerGaloisGroup F)
        (TowerUnitGroup F) :=
  (baseUnitMap F).codRestrict
    (FixedPoints.subgroup (TowerGaloisGroup F) (TowerUnitGroup F))
    (baseUnitMap_mem_fixedPoints F)

theorem baseUnitToFixed_injective : Function.Injective (baseUnitToFixed F) :=
  fun _ _ h ↦ baseUnitMap_injective F (congrArg Subtype.val h)

/-- Every tower unit fixed by the full Galois group comes uniquely from a
base-field unit. -/
theorem baseUnitToFixed_surjective :
    Function.Surjective (baseUnitToFixed F) := by
  classical
  letI : Normal F (TowerField F) := by
    exact MaxUnramifiedProPGaloisGroup.normal_maximalUnramifiedProPF F 3
  letI : IsGalois F (TowerField F) := by
    rw [isGalois_iff]
    exact ⟨inferInstance, inferInstance⟩
  intro w
  let x : TowerField F := (w.val.val : TowerField F)
  let y : TowerField F := (w.val.inv : TowerField F)
  have hxfix : ∀ σ : TowerGaloisGroup F, σ x = x := by
    intro σ
    change σ • x = x
    exact congrArg
      (fun z : TowerUnitGroup F ↦ (z.val : TowerField F)) (w.property σ)
  have hyfix : ∀ σ : TowerGaloisGroup F, σ y = y := by
    intro σ
    have hinv : σ • w.val⁻¹ = w.val⁻¹ := by
      rw [smul_inv', w.property σ]
    change σ • y = y
    exact congrArg
      (fun z : TowerUnitGroup F ↦ (z.val : TowerField F)) hinv
  obtain ⟨a, ha⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hxfix
  obtain ⟨b, hb⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hyfix
  have haInt : IsIntegral ℤ a := by
    apply (isIntegral_algHom_iff
      (algebraMap F (TowerField F)).toIntAlgHom
      (algebraMap F (TowerField F)).injective).mp
    change IsIntegral ℤ (algebraMap F (TowerField F) a)
    rw [ha]
    exact w.val.val.property
  have hbInt : IsIntegral ℤ b := by
    apply (isIntegral_algHom_iff
      (algebraMap F (TowerField F)).toIntAlgHom
      (algebraMap F (TowerField F)).injective).mp
    change IsIntegral ℤ (algebraMap F (TowerField F) b)
    rw [hb]
    exact w.val.inv.property
  let aO : integralClosure ℤ F := ⟨a, haInt⟩
  let bO : integralClosure ℤ F := ⟨b, hbInt⟩
  have hab : aO * bO = 1 := by
    apply RingOfIntegers.ext
    change a * b = 1
    apply (algebraMap F (TowerField F)).injective
    rw [map_mul, map_one, ha, hb]
    simpa only [x, y, map_mul, map_one] using congrArg
      (fun z : TowerIntegers F ↦ (z : TowerField F)) w.val.val_inv
  have hba : bO * aO = 1 := by
    apply RingOfIntegers.ext
    change b * a = 1
    apply (algebraMap F (TowerField F)).injective
    rw [map_mul, map_one, ha, hb]
    simpa only [x, y, map_mul, map_one] using congrArg
      (fun z : TowerIntegers F ↦ (z : TowerField F)) w.val.inv_val
  let uF : FiniteStageUnitNorms.UnitGroup F :=
    ⟨aO, bO, hab, hba⟩
  refine ⟨uF, ?_⟩
  apply Subtype.ext
  apply Units.ext
  apply RingOfIntegers.ext
  exact ha

/-- Base units are multiplicatively equivalent to the fixed points of the
full tower-unit action. -/
noncomputable def baseUnitFixedEquiv :
    FiniteStageUnitNorms.UnitGroup F ≃*
      FixedPoints.subgroup (TowerGaloisGroup F) (TowerUnitGroup F) :=
  MulEquiv.ofBijective (baseUnitToFixed F)
    ⟨baseUnitToFixed_injective F, baseUnitToFixed_surjective F⟩

/-- The action of a tower automorphism restricted to a normal finite stage,
viewed on the unit group of that stage. -/
noncomputable def restrictedStageUnitMap
    (L : FiniteStageUnitNorms.Stage F) (σ : TowerGaloisGroup F) :
    FiniteStageUnitNorms.UnitGroup L.field →*
      FiniteStageUnitNorms.UnitGroup L.field :=
  Units.map
    (RingOfIntegers.mapRingHom
      (AlgEquiv.restrictNormalHom L.field σ).toRingHom).toMonoidHom

@[simp]
theorem restrictedStageUnitMap_coe
    (L : FiniteStageUnitNorms.Stage F) (σ : TowerGaloisGroup F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    ((restrictedStageUnitMap F L σ u).val : L.field) =
      AlgEquiv.restrictNormalHom L.field σ (u.val : L.field) :=
  rfl

/-- The finite-stage embeddings are equivariant for the restricted Galois
action. -/
theorem smul_stageUnitMap
    (L : FiniteStageUnitNorms.Stage F) (σ : TowerGaloisGroup F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    σ • stageUnitMap F L u =
      stageUnitMap F L (restrictedStageUnitMap F L σ u) := by
  apply Units.ext
  apply RingOfIntegers.ext
  exact (AlgEquiv.restrictNormal_commutes σ L.field (u.val : L.field)).symm

/-- A finite-stage Galois automorphism acting on that stage's units. -/
noncomputable def stageAutomorphismUnitMap
    (L : FiniteStageUnitNorms.Stage F) (sigma : L.field ≃ₐ[F] L.field) :
    FiniteStageUnitNorms.UnitGroup L.field →*
      FiniteStageUnitNorms.UnitGroup L.field :=
  Units.map
    (RingOfIntegers.mapRingHom sigma.toRingHom).toMonoidHom

@[simp]
theorem stageAutomorphismUnitMap_coe
    (L : FiniteStageUnitNorms.Stage F) (sigma : L.field ≃ₐ[F] L.field)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    ((stageAutomorphismUnitMap F L sigma u).val : L.field) =
      sigma (u.val : L.field) :=
  rfl

/-- The finite Galois orbit product in the full tower is the embedded
ring-of-integers norm to the base. -/
theorem baseUnitMap_unitNormToBase_eq_prod_stageAutomorphisms
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    baseUnitMap F (FiniteStageUnitNorms.unitNormToBase F L u) =
      ∏ sigma : L.field ≃ₐ[F] L.field,
        stageUnitMap F L (stageAutomorphismUnitMap F L sigma u) := by
  apply towerUnitFieldMap_injective F
  rw [map_prod]
  simp only [towerUnitFieldMap_baseUnitMap, unitNormToBase_field_coe,
    towerUnitFieldMap_stageUnitMap, stageAutomorphismUnitMap_coe]
  have hnorm := Algebra.norm_eq_prod_automorphisms F (u.val : L.field)
  calc
    algebraMap F (TowerField F) (Algebra.norm F (u.val : L.field)) =
        (L.field.val : L.field →+* TowerField F)
          (algebraMap F L.field (Algebra.norm F (u.val : L.field))) := by
      exact IsScalarTower.algebraMap_apply F L.field (TowerField F) _
    _ = (L.field.val : L.field →+* TowerField F)
          (∏ sigma : L.field ≃ₐ[F] L.field, sigma (u.val : L.field)) :=
      congrArg (L.field.val : L.field →+* TowerField F) hnorm
    _ = ∏ sigma : L.field ≃ₐ[F] L.field,
          (sigma (u.val : L.field) : TowerField F) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro sigma _
      rfl

/-- Tower units carry the discrete topology used for continuous profinite
cohomology. -/
instance towerUnitGroupTopologicalSpace : TopologicalSpace (TowerUnitGroup F) :=
  ⊥

instance towerUnitGroupDiscreteTopology : DiscreteTopology (TowerUnitGroup F) :=
  ⟨rfl⟩

/-- A continuous family of tower units parametrized by a compact space has
finite image, hence all its values descend to one common finite normal stage.
This applies in particular to every continuous inhomogeneous cochain on the
profinite Galois group. -/
theorem exists_stageUnit_preimages_continuousMap
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ContinuousMap X (TowerUnitGroup F)) :
    ∃ L : FiniteStageUnitNorms.Stage F,
      ∀ x : X, ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f x := by
  classical
  have hrange : (Set.range f).Finite :=
    (isCompact_range f.continuous).finite_of_discrete
  obtain ⟨L, hL⟩ :=
    exists_stageUnit_preimages F hrange.toFinset
  refine ⟨L, fun x ↦ hL (f x) ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, rfl⟩

/-- The Krull action on the tower-unit group is continuous when the unit
group is discrete.  Elementwise, this is because the stabilizer of a unit
contains (indeed equals the pullback of) the open stabilizer of its field
value. -/
noncomputable instance towerUnitGroupContinuousSMul :
    ContinuousSMul (TowerGaloisGroup F) (TowerUnitGroup F) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro u
  have hopen : IsOpen
      (MulAction.stabilizer (TowerGaloisGroup F)
        (((u : TowerIntegers F) : TowerField F)) :
          Set (TowerGaloisGroup F)) :=
    stabilizer_isOpen_of_isIntegral
      (((u : TowerIntegers F) : TowerField F))
  convert hopen using 1
  ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact congrArg
      (fun w : TowerUnitGroup F ↦
        (((w : TowerIntegers F) : TowerField F))) h
  · intro h
    apply Units.ext
    apply RingOfIntegers.ext
    exact h

end Submission.Tower.TowerUnits
