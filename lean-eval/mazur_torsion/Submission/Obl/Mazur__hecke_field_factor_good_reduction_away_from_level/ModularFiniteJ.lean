-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CoverNormalization
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularTorsionCover
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.SmoothFiniteJ
import Submission.Lib.PrimeLevelModularUnit.CuspidalIntegrality
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularFiniteJ
open Polynomial IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open scoped TensorProduct nonZeroDivisors Submission.Lib.PrimeLevelModularUnit
noncomputable section
variable (R : Type) [CommRing R] [Algebra R ℚ] (p : ℕ)
/-- The structure map of the normalization of the finite j-line in the modular field. -/
abbrev structureMap := LocalizedOrder.structureRingHom R (sourceParameter p)⁻¹
variable [IsFractionRing R ℚ]
set_option backward.isDefEq.respectTransparency false in
/-- Any such chart yields smoothness of the normalized finite-j chart at the chosen trait. -/
theorem smooth_of_parameter [Fact p.Prime] [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (ResidueField R)] (D E : Type) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [Algebra R D] [Field E] [CharZero E] [Algebra D E] [IsFractionRing D E]
    (hp : IsUnit (p : D)) (W : WeierstrassCurve D) [W.IsElliptic] (c : E →+* ℂ)
    (htr : Transcendental ℚ (algebraMap D E W.j))
    (hfin : (eval₂RingHom (algebraMap R D) W.j).Finite)
    (hcurve : ∀ (k : Type) [Field k] [Algebra R k], IsDedekindDomain (D ⊗[R] k)) :
    (structureMap R p).Smooth := by
  let P := R[X]
  let m := eval₂RingHom (algebraMap R D) W.j
  let a := (algebraMap D E).comp m
  have ha : Function.Injective a := by
    let b := (aeval (R := ℚ) (algebraMap D E W.j)).toRingHom
    have eqn : a = b.comp (mapRingHom (algebraMap R ℚ)) := by
      apply Polynomial.ringHom_ext
      · exact fun x ↦ RingHom.congr_fun (LocalizedOrder.hom_ext R (a.comp C)
          ((b.comp (mapRingHom (algebraMap R ℚ))).comp C)) x
      · simp [a, m, b]
    rw [eqn]
    exact (transcendental_iff_injective.mp htr).comp <| Polynomial.map_injective _ (IsFractionRing.injective R ℚ)
  let K := FractionRing P
  let := m.toAlgebra
  let := a.toAlgebra
  let := (IsFractionRing.lift (K := K) ha).toAlgebra
  have : IsScalarTower R P D := .of_algebraMap_eq fun x ↦ (eval₂_C ..).symm
  have : IsScalarTower P D E := .of_algebraMap_eq' rfl
  have : IsScalarTower P K E := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap ha x).symm
  have : Module.Finite P D := hfin
  have : FaithfulSMul P D := (faithfulSMul_iff_algebraMap_injective _ _).mpr (fun x y h ↦ ha (congrArg (algebraMap D E) h))
  have : Algebra.IsPushout P K D E := (Algebra.isPushout_of_isLocalization P⁰ K D E).symm
  have : FiniteDimensional K E := Module.Finite.equiv (Algebra.IsPushout.equiv P K D E).toLinearEquiv
  obtain ⟨f, hm, hs, hroot⟩ := ModularTorsionCover.modular_embedding.{0} p hp W c htr
  let F := (f.map (algebraMap D E)).SplittingField
  obtain ⟨φ, hφ⟩ := hroot F
  let L := functionField p
  let := (LocalizedOrder.line R (sourceParameter p)⁻¹).toAlgebra
  have hX : φ (sourceParameter p)⁻¹ = algebraMap K F (algebraMap P K X) := by
    rw [hφ]
    change _ = algebraMap E F (IsFractionRing.lift ha (algebraMap P K X))
    rw [IsFractionRing.lift_algebraMap]
    simp [a, m]
  obtain ⟨_, _, ⟨i⟩⟩ := LocalizedOrder.field_map R (sourceParameter p)⁻¹ K F φ hX
  let N := integralClosure P L
  let := (structureMap R p).toAlgebra
  have : IsScalarTower R P N := .of_algebraMap_eq' rfl
  let k := ResidueField R
  let e := (Algebra.TensorProduct.comm R k D).toRingEquiv
  have := hcurve k
  have : IsDomain (k ⊗[R] D) := Function.Injective.isDomain e e.injective
  have : IsIntegrallyClosed (k ⊗[R] D) := IsIntegrallyClosed.of_equiv e.symm
  have hnormal := normal_fiber_of_splitting R k P D K E L F (fun k' _ _ _ ↦ hcurve k') f hm hs i
  exact LocalizedOrder.finite_j_smooth_of_normal p R hnormal
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularFiniteJ
