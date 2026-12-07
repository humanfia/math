import Submission.Tower.Cohomology.FiniteStageUnitNorms
import Submission.Tower.Cohomology.ContinuousUnitH1ThreeTorsion
import Submission.Tower.ShafarevichKummerBound
import Mathlib.Algebra.Exact.Sequence
import Mathlib.LinearAlgebra.Prod

open NumberField
open scoped NumberField

namespace Submission.Tower.WingbergNumericalBridge

open ShafarevichKummerBound
open FiniteStageUnitNorms
open TowerUnits

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

theorem universalNormQuotient_mul_comm
    (x y : UniversalNormQuotient F) : x * y = y * x := by
  induction x using Quotient.inductionOn' with
  | _ a =>
      induction y using Quotient.inductionOn' with
      | _ b =>
          apply congrArg (QuotientGroup.mk' (universalNorms F))
          exact mul_comm (a : UnitsModCube F) b

noncomputable instance universalNormQuotientConsistentCommGroup :
    CommGroup (UniversalNormQuotient F) :=
  { QuotientGroup.Quotient.group (universalNorms F) with
    mul_comm := universalNormQuotient_mul_comm F }

noncomputable abbrev UniversalNormQuotientAdd :=
  Additive (UniversalNormQuotient F)

theorem unitsModCube_pow_three (x : UnitsModCube F) : x ^ 3 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (unitCubes F) x
  apply (QuotientGroup.eq_one_iff (N := unitCubes F) (u ^ 3)).mpr
  exact ⟨u, rfl⟩

theorem universalNormQuotient_pow_three
    (x : UniversalNormQuotient F) : x ^ 3 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (universalNorms F) x
  rw [← map_pow]
  exact congrArg (QuotientGroup.mk' (universalNorms F))
    (unitsModCube_pow_three F u)

noncomputable instance universalNormQuotientAddModule :
    Module (ZMod 3) (UniversalNormQuotientAdd F) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    exact universalNormQuotient_pow_three F x.toMul

theorem universalNormQuotientAdd_finrank_le_two
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) ≤ 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (UniversalNormQuotient F) := inferInstance
  let _ : Module.Finite (ZMod 3) (UniversalNormQuotientAdd F) :=
    Module.Finite.of_finite
  have hcard : Nat.card (UniversalNormQuotientAdd F) ≤ 9 := by
    exact universalNormQuotient_natCard_le_nine F hcubic
  have hcard_eq :
      Nat.card (UniversalNormQuotientAdd F) =
        3 ^ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) := by
    simpa using
      (Module.natCard_eq_pow_finrank
        (K := ZMod 3) (V := UniversalNormQuotientAdd F))
  have hpow :
      3 ^ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) ≤
        3 ^ 2 := by
    calc
      3 ^ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) =
          Nat.card (UniversalNormQuotientAdd F) := hcard_eq.symm
      _ ≤ 9 := hcard
      _ = 3 ^ 2 := by norm_num
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow

section LinearAlgebra

variable {k : Type*} [Field k]
variable {U R T : Type*}
variable [AddCommGroup U] [Module k U]
variable [AddCommGroup R] [Module k R]
variable [AddCommGroup T] [Module k T]

/-- Linear duality reverses a short exact sequence of vector spaces.  This
isolates the formal dualization used after the integral Bockstein sequence. -/
theorem exact_dualMap_of_exact
    (f : U →ₗ[k] R) (g : R →ₗ[k] T)
    (hexact : Function.Exact f g) :
    Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    hexact.linearMap_ker_eq]

/-- In a dual short exact sequence, the first map is injective whenever the
original last map is surjective. -/
theorem dualMap_injective_of_surjective
    (g : R →ₗ[k] T) (hsurj : Function.Surjective g) :
    Function.Injective g.dualMap :=
  LinearMap.dualMap_injective_of_surjective hsurj

/-- In a dual short exact sequence, the last map is surjective whenever the
original first map is injective. -/
theorem dualMap_surjective_of_injective
    (f : U →ₗ[k] R) (hinj : Function.Injective f) :
    Function.Surjective f.dualMap :=
  LinearMap.dualMap_surjective_of_injective hinj

theorem finiteDimensional_middle_of_exact_surjective
    [FiniteDimensional k U] [FiniteDimensional k T]
    (f : U →ₗ[k] R) (g : R →ₗ[k] T)
    (hexact : Function.Exact f g) (hsurj : Function.Surjective g) :
    FiniteDimensional k R := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  let q : U × T →ₗ[k] R := f.coprod s
  apply FiniteDimensional.of_surjective q
  intro r
  have hs_apply (t : T) : g (s t) = t := by
    exact LinearMap.congr_fun hs t
  have hker : r - s (g r) ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sub, hs_apply, sub_self]
  rw [hexact.linearMap_ker_eq] at hker
  obtain ⟨u, hu⟩ := hker
  refine ⟨(u, g r), ?_⟩
  change f u + s (g r) = r
  rw [hu]
  abel

theorem finrank_middle_le_of_exact_surjective
    [FiniteDimensional k U] [FiniteDimensional k T]
    (f : U →ₗ[k] R) (g : R →ₗ[k] T)
    (hexact : Function.Exact f g) (hsurj : Function.Surjective g) :
    Module.finrank k R ≤ Module.finrank k U + Module.finrank k T := by
  let _ : FiniteDimensional k R :=
    finiteDimensional_middle_of_exact_surjective f g hexact hsurj
  calc
    Module.finrank k R =
        Module.finrank k (LinearMap.range g) +
          Module.finrank k (LinearMap.ker g) :=
      (LinearMap.finrank_range_add_finrank_ker g).symm
    _ = Module.finrank k T +
        Module.finrank k (LinearMap.range f) := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
        hexact.linearMap_ker_eq]
    _ ≤ Module.finrank k T + Module.finrank k U :=
      Nat.add_le_add_left (LinearMap.finrank_range_le f) _
    _ = Module.finrank k U + Module.finrank k T := Nat.add_comm _ _

end LinearAlgebra

/-- The concrete three-term exact sequence furnished by the
Wingberg--Bockstein argument. -/
structure WingbergBocksteinData
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  unitToRelationDual :
    UniversalNormQuotientAdd F →ₗ[ZMod 3]
      RelationDual (MaxUnramifiedProPGaloisGroup F 3)
  relationDualToUnitH1 :
    RelationDual (MaxUnramifiedProPGaloisGroup F 3) →ₗ[ZMod 3]
      ContinuousUnitH1ThreeTorsionAdd F hcubic
  unitToRelationDual_injective : Function.Injective unitToRelationDual
  exact : Function.Exact unitToRelationDual relationDualToUnitH1
  relationDualToUnitH1_surjective :
    Function.Surjective relationDualToUnitH1

/-- The exact global-duality input, restricted to the totally real cubic
fields needed by the fixed construction. -/
def CubicWingbergBocksteinExact : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (WingbergBocksteinData F hcubic)

theorem relation_bound_of_wingbergBocksteinData
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (D : WingbergBocksteinData F hcubic) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (UniversalNormQuotient F) := inferInstance
  let _ : FiniteDimensional (ZMod 3) (UniversalNormQuotientAdd F) :=
    Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 3)
      (ContinuousUnitH1ThreeTorsionAdd F hcubic) :=
    Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 3)
      (RelationDual (MaxUnramifiedProPGaloisGroup F 3)) :=
    finiteDimensional_middle_of_exact_surjective
      D.unitToRelationDual D.relationDualToUnitH1 D.exact
        D.relationDualToUnitH1_surjective
  have hrelationsFinite : FiniteDimensional (ZMod 3)
      (Relations (MaxUnramifiedProPGaloisGroup F 3)) :=
    (Module.finite_dual_iff (ZMod 3)).mp inferInstance
  let _ : FiniteDimensional (ZMod 3)
      (Relations (MaxUnramifiedProPGaloisGroup F 3)) := hrelationsFinite
  constructor
  · exact hrelationsFinite
  · change Module.finrank (ZMod 3)
        (Relations (MaxUnramifiedProPGaloisGroup F 3)) ≤
      Nat.clog 3 (NumberField.classNumber F) + 2
    calc
      Module.finrank (ZMod 3)
          (Relations (MaxUnramifiedProPGaloisGroup F 3)) =
          Module.finrank (ZMod 3)
            (RelationDual (MaxUnramifiedProPGaloisGroup F 3)) :=
        (Subspace.dual_finrank_eq
          (K := ZMod 3)
          (V := Relations
            (MaxUnramifiedProPGaloisGroup F 3))).symm
      _ ≤ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) +
          Module.finrank (ZMod 3)
            (ContinuousUnitH1ThreeTorsionAdd F hcubic) :=
        finrank_middle_le_of_exact_surjective
          D.unitToRelationDual D.relationDualToUnitH1 D.exact
            D.relationDualToUnitH1_surjective
      _ ≤ 2 + Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) :=
        Nat.add_le_add
          (universalNormQuotientAdd_finrank_le_two F hcubic)
          (continuousUnitH1ThreeTorsion_finrank_le_classThreeTorsion
            F hcubic)
      _ ≤ 2 + Nat.clog 3 (NumberField.classNumber F) :=
        Nat.add_le_add_left
          (classThreeTorsion_finrank_le_clog_classNumber F) 2
      _ = Nat.clog 3 (NumberField.classNumber F) + 2 := Nat.add_comm _ _

theorem relation_bound_of_cubicWingbergBocksteinExact
    (hwingberg : CubicWingbergBocksteinExact)
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) :
    H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3) ∧
      relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
        Nat.clog 3 (NumberField.classNumber F) + 2 := by
  obtain ⟨D⟩ := hwingberg F hcubic
  exact relation_bound_of_wingbergBocksteinData F hcubic D

end Submission.Tower.WingbergNumericalBridge
