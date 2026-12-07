/-
This file isolates the linear-algebraic last step in the totally-real cubic
Shafarevich bound.  It does not assume the bound itself.  The main route needs
only a Kummer-to-dual-H2 surjection: the class 3-rank is bounded coarsely by
the upper base-3 logarithm of the whole class number.  An optional Artin-map
lemma records how the usual sharper generator-rank comparison would follow.
-/

import Submission.Tower.UnramifiedKummer
import Submission.Tower.BurnsideBasis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Submission.Tower.ShafarevichKummerBound

open CategoryTheory
open scoped NumberField

noncomputable section KummerControl

local instance (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Module (ZMod 3) (UnramifiedKummer.kummerThreeAdd R K) :=
  UnramifiedKummer.kummerThreeAdd.module R K

abbrev Relations
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  continuousCohomology 2 (trivialZModpRep 3 G)

abbrev RelationDual
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  Module.Dual (ZMod 3) (Relations G)

/-- The linear-algebraic core of the Kummer relation estimate, with an
arbitrary natural upper bound `b` for the class-group `3`-rank. -/
theorem cubicTotallyReal_relation_bound_of_kummer_control_bound
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (b : ℕ)
    (hclass :
      Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤
        b)
    (kummerToRelations :
      UnramifiedKummer.kummerThreeAdd (𝓞 F) F →ₗ[ZMod 3]
        RelationDual G)
    (hkummer : Function.Surjective kummerToRelations) :
    H2Finite 3 G ∧ relationRank 3 G ≤ b + 2 := by
  have hcard :
      Nat.card (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) =
        3 ^ (2 + Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F))) := by
    calc
      Nat.card (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) =
          Nat.card (UnramifiedKummer.kummerQuotient
            (R := 𝓞 F) (K := F) 3) :=
        Nat.card_congr Additive.toMul
      _ = _ :=
        UnramifiedKummer.cubicTotallyReal_kummer_natCard_eq_pow F hcubic
  let _ : Finite (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ : FiniteDimensional (ZMod 3)
      (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) :=
    Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 3) (RelationDual G) :=
    FiniteDimensional.of_surjective kummerToRelations hkummer
  have hrelationsFinite : FiniteDimensional (ZMod 3) (Relations G) :=
    (Module.finite_dual_iff (ZMod 3)).mp inferInstance
  let _ : FiniteDimensional (ZMod 3) (Relations G) := hrelationsFinite
  constructor
  · exact hrelationsFinite
  · have hsurjRank :
        Module.finrank (ZMod 3) (RelationDual G) ≤
          Module.finrank (ZMod 3)
            (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) :=
      LinearMap.finrank_le_finrank_of_surjective hkummer
    change Module.finrank (ZMod 3) (Relations G) ≤ b + 2
    calc
      Module.finrank (ZMod 3) (Relations G) =
          Module.finrank (ZMod 3) (RelationDual G) :=
        (Subspace.dual_finrank_eq (K := ZMod 3)
          (V := Relations G)).symm
      _ ≤ Module.finrank (ZMod 3)
          (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) := hsurjRank
      _ = 2 + Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) :=
        UnramifiedKummer.cubicTotallyReal_kummer_finrank F hcubic
      _ ≤ 2 + b := Nat.add_le_add_left hclass 2
      _ = b + 2 := Nat.add_comm _ _

/-- Once global duality supplies a quotient of the checked Kummer group onto
the dual relation space, and Artin reciprocity bounds the class `3`-rank by
the generator rank, all finiteness and dimension bookkeeping in the cubic
Shafarevich estimate is elementary linear algebra. -/
theorem cubicTotallyReal_relation_bound_of_kummer_control
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hclass :
      Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤
        generatorRank G)
    (kummerToRelations :
      UnramifiedKummer.kummerThreeAdd (𝓞 F) F →ₗ[ZMod 3]
        RelationDual G)
    (hkummer : Function.Surjective kummerToRelations) :
    H2Finite 3 G ∧ relationRank 3 G ≤ generatorRank G + 2 :=
  cubicTotallyReal_relation_bound_of_kummer_control_bound F hcubic G
    (generatorRank G) hclass kummerToRelations hkummer

/-- A numerical upper bound on the whole class number bounds the dimension
of its `3`-torsion.  This elementary alternative to Artin reciprocity is
useful when a coarse discriminant bound already leaves a quadratic
Golod--Shafarevich margin. -/
theorem classThreeTorsion_finrank_le_of_classNumber_le_pow
    (F : Type) [Field F] [NumberField F] (b : ℕ)
    (hclassNumber : NumberField.classNumber F ≤ 3 ^ b) :
    Module.finrank (ZMod 3)
        (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤ b := by
  have htorsion :
      Nat.card (UnramifiedKummer.classNTorsion (R := 𝓞 F) 3) ≤
        NumberField.classNumber F := by
    rw [NumberField.classNumber, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun x : UnramifiedKummer.classNTorsion (R := 𝓞 F) 3 ↦
        (x : ClassGroup (𝓞 F))) Subtype.val_injective
  have hpow :
      3 ^ Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤ 3 ^ b := by
    rw [← UnramifiedKummer.classThreeTorsion_natCard_eq_pow_finrank F]
    exact htorsion.trans hclassNumber
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow

/-- Canonical form of the coarse class-rank bound, using Mathlib's upper
natural logarithm (the least exponent whose power dominates the input). -/
theorem classThreeTorsion_finrank_le_clog_classNumber
    (F : Type) [Field F] [NumberField F] :
    Module.finrank (ZMod 3)
        (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤
      Nat.clog 3 (NumberField.classNumber F) :=
  classThreeTorsion_finrank_le_of_classNumber_le_pow F _
    (Nat.le_pow_clog (by decide) _)

/-- The Kummer-to-dual-`H²` surjection together with a coarse power bound on
the class number gives a relation bound independent of global Artin
reciprocity. -/
theorem cubicTotallyReal_relation_bound_of_kummer_and_classNumber
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (b : ℕ) (hclassNumber : NumberField.classNumber F ≤ 3 ^ b)
    (kummerToRelations :
      UnramifiedKummer.kummerThreeAdd (𝓞 F) F →ₗ[ZMod 3]
        RelationDual G)
    (hkummer : Function.Surjective kummerToRelations) :
    H2Finite 3 G ∧ relationRank 3 G ≤ b + 2 :=
  cubicTotallyReal_relation_bound_of_kummer_control_bound F hcubic G b
    (classThreeTorsion_finrank_le_of_classNumber_le_pow F b hclassNumber)
    kummerToRelations hkummer

/-- Thus the sole arithmetic/cohomological map still needed for the coarse
Golod--Shafarevich route gives the explicit absolute relation bound
`clog 3 (classNumber F) + 2`; no Artin-reciprocity comparison with
`generatorRank` is used. -/
theorem cubicTotallyReal_relation_bound_of_kummer_clog
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (kummerToRelations :
      UnramifiedKummer.kummerThreeAdd (𝓞 F) F →ₗ[ZMod 3]
        RelationDual G)
    (hkummer : Function.Surjective kummerToRelations) :
    H2Finite 3 G ∧ relationRank 3 G ≤
      Nat.clog 3 (NumberField.classNumber F) + 2 :=
  cubicTotallyReal_relation_bound_of_kummer_control_bound F hcubic G _
    (classThreeTorsion_finrank_le_clog_classNumber F)
    kummerToRelations hkummer

/-- The same coarse Shafarevich bound in the natural orientation supplied by
global duality.  Namely, an injection from the relation space into the dual of
the unramified Kummer group dualizes to the surjection used above.  The Kummer
group is finite-dimensional by the checked cardinality formula, so its
canonical evaluation map onto the double dual is surjective. -/
theorem cubicTotallyReal_relation_bound_of_kummer_duality_injection
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (relationsToKummerDual :
      Relations G →ₗ[ZMod 3]
        Module.Dual (ZMod 3)
          (UnramifiedKummer.kummerThreeAdd (𝓞 F) F))
    (hduality : Function.Injective relationsToKummerDual) :
    H2Finite 3 G ∧ relationRank 3 G ≤
      Nat.clog 3 (NumberField.classNumber F) + 2 := by
  have hcard :
      Nat.card (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) =
        3 ^ (2 + Module.finrank (ZMod 3)
          (UnramifiedKummer.classThreeTorsionAdd (𝓞 F))) := by
    calc
      Nat.card (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) =
          Nat.card (UnramifiedKummer.kummerQuotient
            (R := 𝓞 F) (K := F) 3) :=
        Nat.card_congr Additive.toMul
      _ = _ :=
        UnramifiedKummer.cubicTotallyReal_kummer_natCard_eq_pow F hcubic
  let _ : Finite (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ : FiniteDimensional (ZMod 3)
      (UnramifiedKummer.kummerThreeAdd (𝓞 F) F) :=
    Module.Finite.of_finite
  let kummerToRelations :
      UnramifiedKummer.kummerThreeAdd (𝓞 F) F →ₗ[ZMod 3]
        RelationDual G :=
    relationsToKummerDual.dualMap.comp
      (Module.Dual.eval (ZMod 3)
        (UnramifiedKummer.kummerThreeAdd (𝓞 F) F))
  have hkummer : Function.Surjective kummerToRelations :=
    (LinearMap.dualMap_surjective_of_injective hduality).comp
      (Module.bijective_dual_eval (ZMod 3)
        (UnramifiedKummer.kummerThreeAdd (𝓞 F) F)).surjective
  exact cubicTotallyReal_relation_bound_of_kummer_clog F hcubic G
    kummerToRelations hkummer

end KummerControl

noncomputable section ArtinControl

local instance (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Module (ZMod 3) (UnramifiedKummer.classCubeQuotientAdd R) :=
  UnramifiedKummer.classCubeQuotientAdd.module R

/-- A continuous Artin quotient from a finitely generated pro-`3` group onto
the ideal class group modulo cubes bounds the class-group `3`-rank by the
topological generator rank.  This packages the purely group-theoretic half
of the Artin-reciprocity input needed by
`cubicTotallyReal_relation_bound_of_kummer_control`. -/
theorem classThreeTorsion_finrank_le_generatorRank_of_artin
    (F : Type) [Field F] [NumberField F]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup 3 G)
    [TopologicalSpace
      (UnramifiedKummer.classCubeQuotientAdd (𝓞 F))]
    [DiscreteTopology
      (UnramifiedKummer.classCubeQuotientAdd (𝓞 F))]
    (artin : G →* Multiplicative
      (UnramifiedKummer.classCubeQuotientAdd (𝓞 F)))
    (hartinSurjective : Function.Surjective artin)
    (hartinContinuous : Continuous artin) :
    Module.finrank (ZMod 3)
        (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) ≤
      generatorRank G := by
  rw [← UnramifiedKummer.classCubeQuotient_finrank_eq_classThreeTorsion F]
  exact burnside_basis G 3 hG _
    (UnramifiedKummer.classCubeQuotientAdd (𝓞 F)) rfl artin
    hartinSurjective hartinContinuous

end ArtinControl

end Submission.Tower.ShafarevichKummerBound
