import Submission.Tower.Cohomology.FiniteStageSharpNumericalEndpoint
import Submission.Tower.Cohomology.WingbergNumericalBridge
import Submission.Tower.FiniteStageBridges

/-!
# Finite inflation images from the universal unit-norm pairing

The arithmetic part of Wingberg duality can be isolated stagewise as a
surjection from the universal unit-norm quotient onto the dual of each stable
inflation image.  This file proves the remaining linear-algebraic consequence:
such surjections give the uniform rank-two bound required by the exact-target
finite-stage reduction.
-/

set_option linter.style.haveILetI false

namespace Submission.Tower.FiniteStageUnitNormEndpoint

open NumberField
open DegreeTwoFiniteQuotientRank
open FiniteStageSharpNumericalEndpoint
open FiniteStageUnitNorms
open RationalEndpointCoordinates
open WingbergNumericalBridge

variable (F : Type) [Field F] [NumberField F]

/-- The finite-family form of the remaining Wingberg pairing: every stable
degree-two inflation image has its full dual represented by universal unit
norms.  No assertion is made about the whole finite-stage cohomology group. -/
noncomputable def FiniteInflationUnitNormControl : Prop :=
  let G := MaxUnramifiedProPGaloisGroup F 3
  ∀ N : OpenNormalSubgroup G,
    ∃ pairing : UniversalNormQuotientAdd F →ₗ[ZMod 3]
        Module.Dual (ZMod 3)
          (LinearMap.range (ratModIntThreeTorsionInflation G N)),
      Function.Surjective pairing

/-- An injective global degree-two endpoint map gives the surjective
finite-family pairing by choosing a linear retraction and restricting
functionals to each inflation image. -/
theorem finiteInflationUnitNormControl_of_degreeTwoInjection
    (endpoint :
      Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
        UniversalNormQuotientAdd F)
    (hendpoint : Function.Injective endpoint) :
    FiniteInflationUnitNormControl F := by
  intro N
  let V := RatModIntCohomologyThreeTorsion
    (MaxUnramifiedProPGaloisGroup F 3) 2
  let R := LinearMap.range
    (ratModIntThreeTorsionInflation
      (MaxUnramifiedProPGaloisGroup F 3) N)
  have hker : LinearMap.ker endpoint = ⊥ :=
    LinearMap.ker_eq_bot.mpr hendpoint
  let retract : UniversalNormQuotientAdd F →ₗ[ZMod 3]
      Module.Dual (ZMod 3) V := endpoint.leftInverse
  have hretract : Function.Surjective retract := by
    intro φ
    refine ⟨endpoint φ, ?_⟩
    exact endpoint.leftInverse_apply_of_inj hker φ
  let restrictToRange : Module.Dual (ZMod 3) V →ₗ[ZMod 3]
      Module.Dual (ZMod 3) R := R.dualRestrict
  have hrestrict : Function.Surjective restrictToRange :=
    Subspace.dualRestrict_surjective (W := R)
  refine ⟨restrictToRange.comp retract, ?_⟩
  exact hrestrict.comp hretract

/-- A surjective universal-unit-norm pairing bounds every stable inflation
image by two dimensions over `F₃`. -/
theorem finiteQuotientDegreeTwoInflationRankBound_of_unitNormControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (hcontrol : FiniteInflationUnitNormControl F) :
    FiniteQuotientDegreeTwoInflationRankBound
      (MaxUnramifiedProPGaloisGroup F 3) 2 := by
  intro N
  obtain ⟨pairing, hpairing⟩ := hcontrol N
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (UniversalNormQuotient F) := inferInstance
  let _ : FiniteDimensional (ZMod 3) (UniversalNormQuotientAdd F) :=
    Module.Finite.of_finite
  let R := LinearMap.range
    (ratModIntThreeTorsionInflation
      (MaxUnramifiedProPGaloisGroup F 3) N)
  let _ : FiniteDimensional (ZMod 3) (Module.Dual (ZMod 3) R) :=
    FiniteDimensional.of_surjective pairing hpairing
  let _ : FiniteDimensional (ZMod 3) R :=
    (Module.finite_dual_iff (ZMod 3)).mp inferInstance
  rw [← Module.finrank_eq_rank]
  exact_mod_cast calc
    Module.finrank (ZMod 3) R =
        Module.finrank (ZMod 3) (Module.Dual (ZMod 3) R) :=
      (Subspace.dual_finrank_eq (K := ZMod 3) (V := R)).symm
    _ ≤ Module.finrank (ZMod 3) (UniversalNormQuotientAdd F) :=
      LinearMap.finrank_le_finrank_of_surjective hpairing
    _ ≤ 2 := universalNormQuotientAdd_finrank_le_two F hcubic

/-! ## A formulation using only one finite field-norm stage -/

/-- A fixed-stage unit-norm quotient is commutative. -/
theorem normQuotient_mul_comm (L : Stage F)
    (x y : NormQuotient F L) : x * y = y * x := by
  induction x using Quotient.inductionOn' with
  | _ a =>
      induction y using Quotient.inductionOn' with
      | _ b =>
          apply congrArg (QuotientGroup.mk' (normImage F L))
          exact mul_comm (a : UnitsModCube F) b

noncomputable instance normQuotientConsistentCommGroup (L : Stage F) :
    CommGroup (NormQuotient F L) :=
  { QuotientGroup.Quotient.group (normImage F L) with
    mul_comm := normQuotient_mul_comm F L }

/-- Additive notation for base units modulo norms from one finite stage. -/
noncomputable abbrev FiniteStageNormQuotientAdd (L : Stage F) :=
  Additive (NormQuotient F L)

theorem normQuotient_pow_three (L : Stage F)
    (x : NormQuotient F L) : x ^ 3 = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (normImage F L) x
  rw [← map_pow]
  exact congrArg (QuotientGroup.mk' (normImage F L))
    (unitsModCube_pow_three F u)

noncomputable instance finiteStageNormQuotientAddModule (L : Stage F) :
    Module (ZMod 3) (FiniteStageNormQuotientAdd F L) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    exact normQuotient_pow_three F L x.toMul

/-- Equality of the fixed-stage and universal norm subgroups gives the
corresponding linear equivalence of their mod-three quotients. -/
noncomputable def finiteStageNormQuotientUniversalLinearEquiv
    (L : Stage F) (h : normImage F L = universalNorms F) :
    FiniteStageNormQuotientAdd F L ≃ₗ[ZMod 3]
      UniversalNormQuotientAdd F :=
  let e : NormQuotient F L ≃* UniversalNormQuotient F :=
    QuotientGroup.quotientMulEquivOfEq h
  LinearEquiv.ofBijective
    (e.toAdditive.toAddMonoidHom.toZModLinearMap 3) e.toAdditive.bijective

/-- Every fixed-stage norm quotient has dimension at most the rank-two base
unit group in the totally real cubic case. -/
theorem finiteStageNormQuotientAdd_finrank_le_two
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) (L : Stage F) :
    Module.finrank (ZMod 3) (FiniteStageNormQuotientAdd F L) ≤ 2 := by
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (NormQuotient F L) := inferInstance
  let _ : Module.Finite (ZMod 3) (FiniteStageNormQuotientAdd F L) :=
    Module.Finite.of_finite
  have hcard : Nat.card (FiniteStageNormQuotientAdd F L) ≤ 9 := by
    calc
      Nat.card (FiniteStageNormQuotientAdd F L) =
          Nat.card (NormQuotient F L) :=
        Nat.card_congr Additive.toMul
      _ ≤ Nat.card (UnitsModCube F) :=
        Nat.card_le_card_of_surjective
          (QuotientGroup.mk' (normImage F L))
          (QuotientGroup.mk'_surjective (normImage F L))
      _ = 9 :=
        ShafarevichUnits.cubicTotallyReal_unitCubeQuotient_natCard_eq_nine
          F hcubic
  have hcard_eq :
      Nat.card (FiniteStageNormQuotientAdd F L) =
        3 ^ Module.finrank (ZMod 3) (FiniteStageNormQuotientAdd F L) := by
    simpa using
      (Module.natCard_eq_pow_finrank
        (K := ZMod 3) (V := FiniteStageNormQuotientAdd F L))
  have hpow :
      3 ^ Module.finrank (ZMod 3) (FiniteStageNormQuotientAdd F L) ≤
        3 ^ 2 := by
    calc
      3 ^ Module.finrank (ZMod 3) (FiniteStageNormQuotientAdd F L) =
          Nat.card (FiniteStageNormQuotientAdd F L) := hcard_eq.symm
      _ ≤ 9 := hcard
      _ = 3 ^ 2 := by norm_num
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hpow

/-- The fixed field of an open normal subgroup is a finite normal stage of
the maximal unramified pro-three tower. -/
noncomputable def fixedStageOfOpenNormal
    (N : OpenNormalSubgroup (MaxUnramifiedProPGaloisGroup F 3)) : Stage F := by
  let K := maximalUnramifiedProPF F 3
  letI : IsGalois F K :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  have hfiniteGalois :
      FiniteDimensional F
          (IntermediateField.fixedField
            (N : Subgroup (MaxUnramifiedProPGaloisGroup F 3))) ∧
        IsGalois F
          (IntermediateField.fixedField
            (N : Subgroup (MaxUnramifiedProPGaloisGroup F 3))) := by
    simpa [K, MaxUnramifiedProPGaloisGroup] using
      (fixedField_openNormal_finiteGalois F K N)
  exact
    { field := IntermediateField.fixedField
        (N : Subgroup (MaxUnramifiedProPGaloisGroup F 3))
      finiteDimensional := hfiniteGalois.1
      normal := hfiniteGalois.2.to_normal }

/-- Entirely finite-field version of the stable pairing.  The chosen stage
refines the fixed field of the cohomological quotient, and its unit-norm
quotient surjects onto the dual of the stable inflation image. -/
noncomputable def FiniteFieldStageInflationUnitNormControl : Prop :=
  let G := MaxUnramifiedProPGaloisGroup F 3
  ∀ N : OpenNormalSubgroup G,
    ∃ L : Stage F,
      (fixedStageOfOpenNormal F N).field ≤ L.field ∧
        ∃ pairing : FiniteStageNormQuotientAdd F L →ₗ[ZMod 3]
            Module.Dual (ZMod 3)
              (LinearMap.range (ratModIntThreeTorsionInflation G N)),
          Function.Surjective pairing

/-- An injective global degree-two endpoint map implies the finite-stage
pairing interface.  Stabilization chooses a stage at which the universal norm
subgroup is attained; taking its compositum with the quotient fixed field
preserves that equality.  A linear retraction of the endpoint injection and
restriction of functionals to the inflation image then give the required
surjection. -/
theorem finiteFieldStageInflationUnitNormControl_of_degreeTwoInjection
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (endpoint :
      Module.Dual (ZMod 3)
          (RatModIntCohomologyThreeTorsion
            (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
        UniversalNormQuotientAdd F)
    (hendpoint : Function.Injective endpoint) :
    FiniteFieldStageInflationUnitNormControl F := by
  intro N
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  obtain ⟨L₀, hL₀⟩ := exists_normImage_eq_universalNorms F
  let F_N := fixedStageOfOpenNormal F N
  let L := Stage.sup F F_N L₀
  have hfixed : F_N.field ≤ L.field := by
    exact Stage.le_sup_left F F_N L₀
  have hL₀L : L₀.field ≤ L.field := by
    exact Stage.le_sup_right F F_N L₀
  have hnorm : normImage F L = universalNorms F := by
    apply le_antisymm
    · exact (normImage_antitone F hL₀L).trans_eq hL₀
    · exact universalNorms_le_normImage F L
  let V := RatModIntCohomologyThreeTorsion
    (MaxUnramifiedProPGaloisGroup F 3) 2
  let R := LinearMap.range
    (ratModIntThreeTorsionInflation
      (MaxUnramifiedProPGaloisGroup F 3) N)
  have hker : LinearMap.ker endpoint = ⊥ :=
    LinearMap.ker_eq_bot.mpr hendpoint
  let retract : UniversalNormQuotientAdd F →ₗ[ZMod 3]
      Module.Dual (ZMod 3) V := endpoint.leftInverse
  have hretract : Function.Surjective retract := by
    intro φ
    refine ⟨endpoint φ, ?_⟩
    exact endpoint.leftInverse_apply_of_inj hker φ
  let restrictToRange : Module.Dual (ZMod 3) V →ₗ[ZMod 3]
      Module.Dual (ZMod 3) R := R.dualRestrict
  have hrestrict : Function.Surjective restrictToRange := by
    exact Subspace.dualRestrict_surjective (W := R)
  let universalPairing : UniversalNormQuotientAdd F →ₗ[ZMod 3]
      Module.Dual (ZMod 3) R := restrictToRange.comp retract
  have huniversalPairing : Function.Surjective universalPairing :=
    hrestrict.comp hretract
  let e := finiteStageNormQuotientUniversalLinearEquiv F L hnorm
  let pairing : FiniteStageNormQuotientAdd F L →ₗ[ZMod 3]
      Module.Dual (ZMod 3) R := universalPairing.comp e.toLinearMap
  refine ⟨L, hfixed, pairing, ?_⟩
  exact huniversalPairing.comp e.surjective

/-- The finite-field stage pairing alone supplies the uniform rank-two
inflation-image bound. -/
theorem finiteQuotientDegreeTwoInflationRankBound_of_finiteStageUnitNormControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3)
    (hcontrol : FiniteFieldStageInflationUnitNormControl F) :
    FiniteQuotientDegreeTwoInflationRankBound
      (MaxUnramifiedProPGaloisGroup F 3) 2 := by
  intro N
  obtain ⟨L, _hfixed, pairing, hpairing⟩ := hcontrol N
  have hodd : Odd (Module.finrank ℚ F) := by
    rw [hcubic]
    decide
  let _ : Finite (UnitsModCube F) :=
    unitsModCube_finite_of_odd_finrank F hodd
  let _ : Finite (NormQuotient F L) := inferInstance
  let _ : FiniteDimensional (ZMod 3) (FiniteStageNormQuotientAdd F L) :=
    Module.Finite.of_finite
  let R := LinearMap.range
    (ratModIntThreeTorsionInflation
      (MaxUnramifiedProPGaloisGroup F 3) N)
  let _ : FiniteDimensional (ZMod 3) (Module.Dual (ZMod 3) R) :=
    FiniteDimensional.of_surjective pairing hpairing
  let _ : FiniteDimensional (ZMod 3) R :=
    (Module.finite_dual_iff (ZMod 3)).mp inferInstance
  rw [← Module.finrank_eq_rank]
  exact_mod_cast calc
    Module.finrank (ZMod 3) R =
        Module.finrank (ZMod 3) (Module.Dual (ZMod 3) R) :=
      (Subspace.dual_finrank_eq (K := ZMod 3) (V := R)).symm
    _ ≤ Module.finrank (ZMod 3) (FiniteStageNormQuotientAdd F L) :=
      LinearMap.finrank_le_finrank_of_surjective hpairing
    _ ≤ 2 := finiteStageNormQuotientAdd_finrank_le_two F hcubic L

/-- Cubic fields satisfy the finite inflation-image endpoint once the
stagewise universal-unit-norm pairing is supplied. -/
noncomputable def CubicFiniteInflationUnitNormControl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ _hcubic : Module.finrank ℚ F = 3,
      FiniteInflationUnitNormControl F

/-- Totally real cubic specialization of the finite-field stage pairing. -/
noncomputable def CubicFiniteFieldStageInflationUnitNormControl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ _hcubic : Module.finrank ℚ F = 3,
      FiniteFieldStageInflationUnitNormControl F

theorem cubicInflationRankBounds_of_unitNormControl
    (h : CubicFiniteInflationUnitNormControl) :
    CubicRatModIntDegreeTwoInflationRankBounds := by
  intro F _ _ _ hcubic
  exact finiteQuotientDegreeTwoInflationRankBound_of_unitNormControl
    F hcubic (h F hcubic)

theorem cubicInflationRankBounds_of_finiteStageUnitNormControl
    (h : CubicFiniteFieldStageInflationUnitNormControl) :
    CubicRatModIntDegreeTwoInflationRankBounds := by
  intro F _ _ _ hcubic
  exact
    finiteQuotientDegreeTwoInflationRankBound_of_finiteStageUnitNormControl
      F hcubic (h F hcubic)

/-- The exact challenge follows from the finite-family universal-unit-norm
pairing, with all subsequent arithmetic, group-theoretic, and geometric steps
already discharged. -/
theorem erdos_unit_distance_of_cubic_finiteInflation_unitNormControl
    (h : CubicFiniteInflationUnitNormControl) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_degreeTwo_inflationRankBounds
    (cubicInflationRankBounds_of_unitNormControl h)

/-- The exact challenge follows already from finite-stage field-norm
pairings; no norm map from an infinite field occurs in this interface. -/
theorem erdos_unit_distance_of_cubic_finiteFieldStage_unitNormControl
    (h : CubicFiniteFieldStageInflationUnitNormControl) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
        N ≤ n ∧ P.card = n ∧
          (n : ℝ) ^ (1 + δ) ≤
            (LeanEval.Combinatorics.unitDist P : ℝ) :=
  erdos_unit_distance_of_cubic_degreeTwo_inflationRankBounds
    (cubicInflationRankBounds_of_finiteStageUnitNormControl h)

end Submission.Tower.FiniteStageUnitNormEndpoint
