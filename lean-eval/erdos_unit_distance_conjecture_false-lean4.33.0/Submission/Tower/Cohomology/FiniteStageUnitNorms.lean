import Submission.Tower.MaxUnramifiedProPGaloisGroupExtras
import Submission.Tower.ShafarevichUnits
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Unit norms at finite stages of the unramified pro-three tower

This file constructs the elementary inverse-system input in the Wingberg
route to the Shafarevich--Koch relation bound.  A stage is a finite normal
intermediate field of the maximal unramified pro-three extension.  Field
norms give compatible maps on unit groups and, after quotienting by cubes,
an antitone family of norm images in the base unit group modulo cubes.

No global duality or class-field-theory identification is assumed here.
-/

namespace Submission.Tower.FiniteStageUnitNorms

open NumberField
open scoped NumberField

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

local instance intModuleFreeUnits :
    Module ℤ (ShafarevichUnits.FreeUnits F) :=
  AddCommGroup.toIntModule (ShafarevichUnits.FreeUnits F)

/-- A finite Galois subextension of the maximal unramified pro-three
extension.  Membership in `maximalUnramifiedProPF F 3` supplies the
unramified and pro-three context; only finiteness and normality are needed
for the norm construction in this file. -/
structure Stage where
  field : IntermediateField F (maximalUnramifiedProPF F 3)
  finiteDimensional : FiniteDimensional F field
  normal : Normal F field

namespace Stage

instance (L : Stage F) : FiniteDimensional F L.field :=
  L.finiteDimensional

instance (L : Stage F) : Normal F L.field :=
  L.normal

instance (L : Stage F) : IsGalois F L.field := by
  rw [isGalois_iff]
  exact ⟨inferInstance, inferInstance⟩

instance (L : Stage F) : NumberField L.field :=
  NumberField.of_module_finite F L.field

/-- The base field, realized as the bottom intermediate field, is a finite
Galois stage. -/
noncomputable def bot : Stage F where
  field := ⊥
  finiteDimensional := inferInstance
  normal := inferInstance

/-- The compositum of two finite Galois stages is another finite Galois
stage. -/
noncomputable def sup (L M : Stage F) : Stage F where
  field := L.field ⊔ M.field
  finiteDimensional :=
    IntermediateField.finiteDimensional_sup (E1 := L.field) (E2 := M.field)
  normal := IntermediateField.normal_sup (E := L.field) (E' := M.field)

theorem le_sup_left (L M : Stage F) : L.field ≤ (sup F L M).field :=
  _root_.le_sup_left

theorem le_sup_right (L M : Stage F) : M.field ≤ (sup F L M).field :=
  _root_.le_sup_right

/-- Any two stages admit a common finite Galois overfield in the tower. -/
theorem exists_common_extension (L M : Stage F) :
    ∃ N : Stage F, L.field ≤ N.field ∧ M.field ≤ N.field :=
  ⟨sup F L M, le_sup_left F L M, le_sup_right F L M⟩

end Stage

/-- Unit group of the ring of integers. -/
abbrev UnitGroup (K : Type*) [Field K] [NumberField K] := (𝓞 K)ˣ

/-- The subgroup of cubes in the unit group. -/
abbrev unitCubes (K : Type*) [Field K] [NumberField K] :
    Subgroup (UnitGroup K) :=
  (powMonoidHom (α := UnitGroup K) 3).range

/-- Units modulo cubes. -/
abbrev UnitsModCube (K : Type*) [Field K] [NumberField K] :=
  UnitGroup K ⧸ unitCubes K

/-- Quotients of the commutative unit group are commutative, hence every
subgroup of `UnitsModCube` is normal.  Mathlib's general automatic normality
instance is phrased through `IsMulCommutative`, which is not synthesized for
quotient groups, so we expose this elementary instance directly. -/
instance unitsModCube_subgroup_normal
    (K : Type*) [Field K] [NumberField K]
    (H : Subgroup (UnitsModCube K)) : H.Normal :=
  ⟨by
    intro n hn g
    rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩

/-- The norm on units associated to an inclusion of finite stages. -/
noncomputable def unitNorm {L M : Stage F} (hLM : L.field ≤ M.field) :
    UnitGroup M.field →* UnitGroup L.field := by
  let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
  letI : Algebra L.field M.field := iLM.toAlgebra
  letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
  exact Units.map (RingOfIntegers.norm L.field)

@[simp]
theorem unitNorm_coe {L M : Stage F} (hLM : L.field ≤ M.field)
    (u : UnitGroup M.field) :
    let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
    letI : Algebra L.field M.field := iLM.toAlgebra
    letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
    ((unitNorm F hLM u : UnitGroup L.field) : 𝓞 L.field) =
      RingOfIntegers.norm L.field (u : 𝓞 M.field) :=
  rfl

/-- The norm on units from a finite stage to the base field. -/
noncomputable def unitNormToBase (L : Stage F) :
    UnitGroup L.field →* UnitGroup F :=
  Units.map (RingOfIntegers.norm F)

@[simp]
theorem unitNormToBase_coe (L : Stage F) (u : UnitGroup L.field) :
    ((unitNormToBase F L u : UnitGroup F) : 𝓞 F) =
      RingOfIntegers.norm F (u : 𝓞 L.field) :=
  rfl

/-- A unit norm sends cubes to cubes, so it descends to units modulo cubes. -/
theorem unitCubes_le_comap_unitNorm {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    unitCubes M.field ≤ (unitCubes L.field).comap (unitNorm F hLM) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨unitNorm F hLM u, by simp⟩

/-- The transition norm on unit groups modulo cubes. -/
noncomputable def modCubeNorm {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    UnitsModCube M.field →* UnitsModCube L.field :=
  QuotientGroup.map (unitCubes M.field) (unitCubes L.field)
    (unitNorm F hLM) (unitCubes_le_comap_unitNorm F hLM)

@[simp]
theorem modCubeNorm_mk {L M : Stage F}
    (hLM : L.field ≤ M.field) (u : UnitGroup M.field) :
    modCubeNorm F hLM (QuotientGroup.mk' (unitCubes M.field) u) =
      QuotientGroup.mk' (unitCubes L.field) (unitNorm F hLM u) :=
  rfl

/-- The base norm sends cubes to cubes. -/
theorem unitCubes_le_comap_unitNormToBase (L : Stage F) :
    unitCubes L.field ≤ (unitCubes F).comap (unitNormToBase F L) := by
  rintro _ ⟨u, rfl⟩
  exact ⟨unitNormToBase F L u, by simp⟩

/-- The norm from a stage to the base on units modulo cubes. -/
noncomputable def modCubeNormToBase (L : Stage F) :
    UnitsModCube L.field →* UnitsModCube F :=
  QuotientGroup.map (unitCubes L.field) (unitCubes F)
    (unitNormToBase F L) (unitCubes_le_comap_unitNormToBase F L)

@[simp]
theorem modCubeNormToBase_mk (L : Stage F) (u : UnitGroup L.field) :
    modCubeNormToBase F L (QuotientGroup.mk' (unitCubes L.field) u) =
      QuotientGroup.mk' (unitCubes F) (unitNormToBase F L u) :=
  rfl

/-- Transitivity of the ring-of-integers norm, restricted to units. -/
theorem unitNormToBase_comp_unitNorm {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    (unitNormToBase F L).comp (unitNorm F hLM) = unitNormToBase F M := by
  let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
  letI : Algebra L.field M.field := iLM.toAlgebra
  letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
  letI : FiniteDimensional L.field M.field :=
    FiniteDimensional.right F L.field M.field
  apply MonoidHom.ext
  intro u
  apply Units.ext
  change
    RingOfIntegers.norm F (RingOfIntegers.norm L.field (u : 𝓞 M.field)) =
      RingOfIntegers.norm F (u : 𝓞 M.field)
  exact RingOfIntegers.norm_norm F L.field (u : 𝓞 M.field)

/-- Norm transitivity after passing to units modulo cubes. -/
theorem modCubeNormToBase_comp_modCubeNorm {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    (modCubeNormToBase F L).comp (modCubeNorm F hLM) =
      modCubeNormToBase F M := by
  apply MonoidHom.ext
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (unitCubes M.field) q
  simp only [MonoidHom.coe_comp, Function.comp_apply, modCubeNorm_mk,
    modCubeNormToBase_mk]
  exact congrArg (QuotientGroup.mk' (unitCubes F))
    (congrArg (fun f : UnitGroup M.field →* UnitGroup F ↦ f u)
      (unitNormToBase_comp_unitNorm F hLM))

/-- The image in the base unit group modulo cubes of norms from a stage. -/
noncomputable def normImage (L : Stage F) : Subgroup (UnitsModCube F) :=
  (modCubeNormToBase F L).range

/-- Norm images decrease as the finite stage increases. -/
theorem normImage_antitone {L M : Stage F} (hLM : L.field ≤ M.field) :
    normImage F M ≤ normImage F L := by
  rintro x ⟨q, rfl⟩
  refine ⟨modCubeNorm F hLM q, ?_⟩
  have hcomp := congrArg
    (fun f : UnitsModCube M.field →* UnitsModCube F ↦ f q)
    (modCubeNormToBase_comp_modCubeNorm F hLM)
  exact hcomp

/-- The base unit group modulo the norms from a fixed finite stage. -/
abbrev NormQuotient (L : Stage F) :=
  UnitsModCube F ⧸ normImage F L

/-- If `L ⊆ M`, the descending inclusion of norm images induces the
surjective transition `E_F/U_M → E_F/U_L`. -/
noncomputable def normQuotientTransition {L M : Stage F}
    (hLM : L.field ≤ M.field) : NormQuotient F M →* NormQuotient F L := by
  refine QuotientGroup.map (normImage F M) (normImage F L)
    (MonoidHom.id (UnitsModCube F)) ?_
  simpa using normImage_antitone F hLM

@[simp]
theorem normQuotientTransition_mk {L M : Stage F}
    (hLM : L.field ≤ M.field) (u : UnitsModCube F) :
    normQuotientTransition F hLM (QuotientGroup.mk' (normImage F M) u) =
      QuotientGroup.mk' (normImage F L) u :=
  rfl

theorem normQuotientTransition_surjective {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    Function.Surjective (normQuotientTransition F hLM) := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (normImage F L) q
  exact ⟨QuotientGroup.mk' (normImage F M) u, rfl⟩

/-- The quotient transitions compose in the direction forced by norm
transitivity. -/
theorem normQuotientTransition_comp {L M N : Stage F}
    (hLM : L.field ≤ M.field) (hMN : M.field ≤ N.field) :
    (normQuotientTransition F hLM).comp
        (normQuotientTransition F hMN) =
      normQuotientTransition F (hLM.trans hMN) := by
  apply MonoidHom.ext
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (normImage F N) q
  rfl

/-- Universal mod-three unit norms: the intersection of the finite-stage
norm images. -/
noncomputable def universalNorms : Subgroup (UnitsModCube F) :=
  ⨅ L : Stage F, normImage F L

theorem universalNorms_le_normImage (L : Stage F) :
    universalNorms F ≤ normImage F L :=
  iInf_le _ L

/-- The unit quotient that occurs as the left term of the dual Bockstein
sequence after Wingberg duality. -/
abbrev UniversalNormQuotient :=
  UnitsModCube F ⧸ universalNorms F

/-- Projection from the universal-norm quotient to a finite-stage norm
quotient. -/
noncomputable def universalToStage (L : Stage F) :
    UniversalNormQuotient F →* NormQuotient F L := by
  refine QuotientGroup.map (universalNorms F) (normImage F L)
    (MonoidHom.id (UnitsModCube F)) ?_
  simpa using universalNorms_le_normImage F L

@[simp]
theorem universalToStage_mk (L : Stage F) (u : UnitsModCube F) :
    universalToStage F L (QuotientGroup.mk' (universalNorms F) u) =
      QuotientGroup.mk' (normImage F L) u :=
  rfl

/-- The universal projections form a cone over the correctly oriented
finite-stage quotient system. -/
theorem normQuotientTransition_comp_universalToStage {L M : Stage F}
    (hLM : L.field ≤ M.field) :
    (normQuotientTransition F hLM).comp (universalToStage F M) =
      universalToStage F L := by
  apply MonoidHom.ext
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (universalNorms F) q
  rfl

theorem universalToStage_surjective (L : Stage F) :
    Function.Surjective (universalToStage F L) := by
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (normImage F L) q
  exact ⟨QuotientGroup.mk' (universalNorms F) u, rfl⟩

/-- In a finite base unit group modulo cubes, the directed descending family
of norm images stabilizes at one finite Galois stage. -/
theorem exists_normImage_eq_universalNorms [Finite (UnitsModCube F)] :
    ∃ L : Stage F, normImage F L = universalNorms F := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ L : Stage F, Nat.card (normImage F L) = n
  have hP : ∃ n, P n :=
    ⟨Nat.card (normImage F (Stage.bot F)), Stage.bot F, rfl⟩
  obtain ⟨L, hLcard⟩ := Nat.find_spec hP
  refine ⟨L, le_antisymm ?_ (universalNorms_le_normImage F L)⟩
  refine le_iInf fun M ↦ ?_
  obtain ⟨N, hLN, hMN⟩ := Stage.exists_common_extension F L M
  have hNL : normImage F N ≤ normImage F L :=
    normImage_antitone F hLN
  have hNM : normImage F N ≤ normImage F M :=
    normImage_antitone F hMN
  have hminN : Nat.find hP ≤ Nat.card (normImage F N) :=
    Nat.find_min' hP ⟨N, rfl⟩
  have hcardLN : Nat.card (normImage F L) ≤ Nat.card (normImage F N) := by
    rw [hLcard]
    exact hminN
  have hcarrier :
      (normImage F N : Set (UnitsModCube F)) = normImage F L := by
    exact (Set.toFinite (normImage F L : Set (UnitsModCube F))).eq_of_subset_of_card_le
      hNL hcardLN
  have hNL_eq : normImage F N = normImage F L :=
    SetLike.coe_injective hcarrier
  rw [← hNL_eq]
  exact hNM

/-- Odd degree makes every torsion unit a cube in the calculation already
proved in `ShafarevichUnits`; hence the base unit group modulo cubes is
finite. -/
theorem unitsModCube_finite_of_odd_finrank
    (hodd : Odd (Module.finrank ℚ F)) : Finite (UnitsModCube F) :=
  Finite.of_injective
    (ShafarevichUnits.unitCubeQuotientEquivModN F hodd).toEquiv
    (ShafarevichUnits.unitCubeQuotientEquivModN F hodd).injective

/-- For every odd-degree base field, the universal mod-three unit norms are
already the norm image from one finite Galois stage. -/
theorem exists_normImage_eq_universalNorms_of_odd_finrank
    (hodd : Odd (Module.finrank ℚ F)) :
    ∃ L : Stage F, normImage F L = universalNorms F := by
  let _ : Finite (UnitsModCube F) := unitsModCube_finite_of_odd_finrank F hodd
  exact exists_normImage_eq_universalNorms F

/-- In the totally real cubic case used by the construction, the universal
unit-norm quotient has at most nine elements. -/
theorem universalNormQuotient_natCard_le_nine
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card (UniversalNormQuotient F) ≤ 9 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) := unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (UniversalNormQuotient F) := inferInstance
  calc
    Nat.card (UniversalNormQuotient F) ≤ Nat.card (UnitsModCube F) :=
      Nat.card_le_card_of_surjective
        (QuotientGroup.mk' (universalNorms F))
        (QuotientGroup.mk'_surjective (universalNorms F))
    _ = 9 :=
      ShafarevichUnits.cubicTotallyReal_unitCubeQuotient_natCard_eq_nine
        F hcubic

end Submission.Tower.FiniteStageUnitNorms
