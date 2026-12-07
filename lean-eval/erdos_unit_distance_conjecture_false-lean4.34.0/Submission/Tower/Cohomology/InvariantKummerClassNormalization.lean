import Submission.Tower.Cohomology.InvariantKummerNormalization

/-!
# Ideal-class normalization of invariant Kummer radicands

For each ideal class, choose one nonzero fractional-ideal representative.  A
descended Kummer divisor can then be divided by a principal base-field factor
so that its descended ideal is literally the chosen representative, not just
an ideal in the same class.  Therefore two normalized radicands with the same
ideal-class color have quotient with trivial descended base ideal.
-/

namespace Submission.Tower.Cohomology

open NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable (K E : Type) [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

/-- Every ideal class has a nonzero fractional-ideal representative. -/
theorem fractionalIdeal_classGroup_mk_surjective :
    Function.Surjective
      (ClassGroup.mk K :
        (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ →*
          ClassGroup (NumberField.RingOfIntegers K)) := by
  intro C
  refine ClassGroup.induction
    (R := NumberField.RingOfIntegers K) K ?_ C
  intro I
  exact ⟨I, rfl⟩

/-- A fixed nonzero fractional-ideal representative of each ideal class. -/
noncomputable def kummerClassIdealRepresentative
    (C : ClassGroup (NumberField.RingOfIntegers K)) :
    (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ :=
  Classical.choose (fractionalIdeal_classGroup_mk_surjective K C)

@[simp]
theorem kummerClassIdealRepresentative_spec
    (C : ClassGroup (NumberField.RingOfIntegers K)) :
    ClassGroup.mk K (kummerClassIdealRepresentative K C) = C :=
  Classical.choose_spec (fractionalIdeal_classGroup_mk_surjective K C)

/-- The ideal-class color of the descended divisor of a radicand. -/
noncomputable def unramifiedKummerBaseIdealClass (a : Eˣ) :
    ClassGroup (NumberField.RingOfIntegers K) :=
  ClassGroup.mk K (unramifiedKummerBaseIdealHom K E a)

/-- The principal fractional ideal comparing a descended divisor with the
fixed representative of its ideal class. -/
noncomputable def unramifiedKummerNormalizingIdealRatio (a : Eˣ) :
    (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ :=
  unramifiedKummerBaseIdealHom K E a *
    (kummerClassIdealRepresentative K
      (unramifiedKummerBaseIdealClass K E a))⁻¹

theorem unramifiedKummerNormalizingIdealRatio_class_eq_one (a : Eˣ) :
    ClassGroup.mk K (unramifiedKummerNormalizingIdealRatio K E a) = 1 := by
  simp [unramifiedKummerNormalizingIdealRatio,
    unramifiedKummerBaseIdealClass]

/-- The normalizing ideal ratio has a nonzero base-field generator. -/
theorem exists_unramifiedKummerNormalizingUnit (a : Eˣ) :
    ∃ x : Kˣ,
      unramifiedKummerNormalizingIdealRatio K E a =
        toPrincipalIdeal (NumberField.RingOfIntegers K) K x := by
  have hprincipal :
      (((unramifiedKummerNormalizingIdealRatio K E a :
          (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ) :
        FractionalIdeal (NumberField.RingOfIntegers K)⁰ K) :
        Submodule (NumberField.RingOfIntegers K) K).IsPrincipal :=
    ClassGroup.mk_eq_one_iff.mp
      (unramifiedKummerNormalizingIdealRatio_class_eq_one K E a)
  obtain ⟨b, hb⟩ :=
    @Submodule.IsPrincipal.principal
      (NumberField.RingOfIntegers K) K _ _ _ _ hprincipal
  have hI :
      ((unramifiedKummerNormalizingIdealRatio K E a :
          (FractionalIdeal (NumberField.RingOfIntegers K)⁰ K)ˣ) :
        FractionalIdeal (NumberField.RingOfIntegers K)⁰ K) =
      FractionalIdeal.spanSingleton
        (NumberField.RingOfIntegers K)⁰ b := by
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [FractionalIdeal.coe_spanSingleton] using hb
  have hb0 : b ≠ 0 := by
    intro hb0
    apply (unramifiedKummerNormalizingIdealRatio K E a).ne_zero
    rw [hI, hb0, FractionalIdeal.spanSingleton_zero]
  let x : Kˣ := Units.mk0 b hb0
  refine ⟨x, ?_⟩
  apply Units.ext
  simpa [x, coe_toPrincipalIdeal] using hI

/-- A chosen base-field generator of the principal normalizing ideal ratio. -/
noncomputable def unramifiedKummerNormalizingUnit (a : Eˣ) : Kˣ :=
  Classical.choose (exists_unramifiedKummerNormalizingUnit K E a)

@[simp]
theorem unramifiedKummerNormalizingUnit_spec (a : Eˣ) :
    unramifiedKummerNormalizingIdealRatio K E a =
      toPrincipalIdeal (NumberField.RingOfIntegers K) K
        (unramifiedKummerNormalizingUnit K E a) :=
  Classical.choose_spec (exists_unramifiedKummerNormalizingUnit K E a)

/-- Divide a radicand by the chosen base-field principal factor. -/
noncomputable def unramifiedKummerClassNormalizedRadicand (a : Eˣ) : Eˣ :=
  a / Units.map (algebraMap K E).toMonoidHom
    (unramifiedKummerNormalizingUnit K E a)

/-- The bundled descended ideal of an embedded base-field unit is its
principal ideal. -/
theorem unramifiedKummerBaseIdealHom_map_baseUnit
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (x : Kˣ) :
    unramifiedKummerBaseIdealHom K E
        (Units.map (algebraMap K E).toMonoidHom x) =
      toPrincipalIdeal (NumberField.RingOfIntegers K) K x := by
  apply Units.ext
  exact unramifiedKummerBaseIdeal_map_baseUnit K E hunram x

/-- Class normalization makes the descended base ideal literally equal to
the fixed representative of its class. -/
theorem unramifiedKummerClassNormalizedRadicand_baseIdeal
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (a : Eˣ) :
    unramifiedKummerBaseIdealHom K E
        (unramifiedKummerClassNormalizedRadicand K E a) =
      kummerClassIdealRepresentative K
        (unramifiedKummerBaseIdealClass K E a) := by
  rw [unramifiedKummerClassNormalizedRadicand, map_div,
    unramifiedKummerBaseIdealHom_map_baseUnit K E hunram,
    ← unramifiedKummerNormalizingUnit_spec K E]
  simp [unramifiedKummerNormalizingIdealRatio]

/-- Two class-normalized radicands of the same ideal-class color have
quotient with trivial descended base ideal. -/
theorem unramifiedKummerClassNormalizedRadicand_div_baseIdeal_eq_one
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (a b : Eˣ)
    (hclass : unramifiedKummerBaseIdealClass K E a =
      unramifiedKummerBaseIdealClass K E b) :
    unramifiedKummerBaseIdealHom K E
        (unramifiedKummerClassNormalizedRadicand K E a /
          unramifiedKummerClassNormalizedRadicand K E b) = 1 := by
  rw [map_div,
    unramifiedKummerClassNormalizedRadicand_baseIdeal K E hunram,
    unramifiedKummerClassNormalizedRadicand_baseIdeal K E hunram,
    hclass]
  exact div_self' _

/-- If the descended base ideal is trivial, divisor descent expresses the
entire principal divisor of the radicand as a cube upstairs. -/
theorem spanSingleton_is_cube_of_unramifiedKummerBaseIdealHom_eq_one
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (a : Eˣ)
    (hinv : ∀ sigma : E ≃ₐ[K] E, ∃ b : Eˣ,
      Units.map sigma a / a = b ^ 3)
    (hbase : unramifiedKummerBaseIdealHom K E a = 1) :
    ∃ J : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 =
        FractionalIdeal.spanSingleton
          (NumberField.RingOfIntegers E)⁰ (a : E) := by
  have hbase' : unramifiedKummerBaseIdeal K E a = 1 := by
    exact congrArg Units.val hbase
  refine ⟨unramifiedKummerResidualIdeal K E a,
    unramifiedKummerResidualIdeal_ne_zero K E a, ?_⟩
  have h := unramifiedKummer_extendedBase_mul_residual_cube
    K E hunram a hinv
  rw [hbase', map_one, one_mul] at h
  exact h

end Submission.Tower.Cohomology
