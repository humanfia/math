-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LegendreTorsion
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.SmoothFiniteJ
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.CoverNormalization
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJNormal
open Polynomial
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.LegendreCover
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option maxHeartbeats 600000
local instance fieldCharZero (p : ℕ) : CharZero (functionField p) := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero ..
  infer_instance
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [Algebra R ℚ]
  [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R ℚ]
abbrev order := LocalizedOrder.ord R (sourceParameter p)⁻¹
abbrev closed (k : Type) [CommRing k] [Algebra R k] := LocalizedOrder.closed R (sourceParameter p)⁻¹ k
omit [IsDomain R] [Algebra R ℚ] [IsIntegrallyClosed R] [IsFractionRing R ℚ] in
private theorem dedekind (k' : Type) [Field k'] [Algebra R k'] :
    IsDedekindDomain (chart R ⊗[R] k') := by
  let D := chart R
  let e := ((Algebra.TensorProduct.comm R D k').toRingEquiv.trans (chartBaseChange R k'))
  have : IsDomain (chart k') := chart_domain k'
  have : IsDomain (D ⊗[R] k') := e.toMulEquiv.isDomain_iff.mpr inferInstance
  have hd : denominator k' ≠ 0 := mul_ne_zero X_ne_zero (by simpa only [C_1] using X_sub_C_ne_zero (1 : k'))
  have : IsDedekindDomain (chart k') := IsLocalization.isDedekindDomain k'[X]
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd) _
  exact { isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective,
    IsIntegrallyClosed.of_equiv e.symm, Ring.DimensionLEOne.of_ringEquiv e with }
omit [Fact p.Prime] [IsIntegrallyClosed R] in
/-- A splitting cover of a smooth parameter curve gives normality of the actual
marked finite-j order after comparing the two copies of the j-coordinate. -/
theorem normal_of_chart (k D K E : Type) [Field k] [Algebra R k]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Algebra R D] [Algebra R[X] D]
    [IsScalarTower R R[X] D] [Module.Finite R[X] D]
    [IsDomain (k ⊗[R] D)] [IsIntegrallyClosed (k ⊗[R] D)]
    [Field K] [Field E] [CharZero E] [Algebra R[X] K] [IsFractionRing R[X] K]
    [Algebra D E] [IsFractionRing D E] [Algebra R[X] E] [Algebra K E]
    [IsScalarTower R[X] K E] [IsScalarTower R[X] D E] [FiniteDimensional K E]
    (hcurve : ∀ (k' : Type) [Field k'] [IsAlgClosed k'] [Algebra R k'], IsDedekindDomain (D ⊗[R] k'))
    (f : D[X]) (hm : f.Monic) (hs : f.Separable)
    (hf : ∀ (L : Type) [Field L] [Algebra E L] [IsSplittingField E L (f.map (algebraMap D E))],
      ∃ φ : functionField p →+* L,
        φ (sourceParameter p)⁻¹ = algebraMap E L (algebraMap K E (algebraMap R[X] K X))) :
    IsReduced (closed p R k) ∧ IsIntegrallyClosed (closed p R k) := by
  let g := f.map (algebraMap D E)
  let L := g.SplittingField
  let t := (sourceParameter p)⁻¹
  obtain ⟨φ,hφ⟩ := hf L
  have ht : φ t = algebraMap K L (algebraMap R[X] K X) :=
    hφ.trans (IsScalarTower.algebraMap_apply K E L _).symm
  let := (LocalizedOrder.line R t).toAlgebra
  obtain ⟨hA,hTower,⟨ι⟩⟩ := LocalizedOrder.field_map R t K L φ ht
  let := (LocalizedOrder.structureRingHom R t).toAlgebra
  have : IsScalarTower R R[X] (LocalizedOrder.ord R t) := .of_algebraMap_eq' rfl
  exact normal_fiber_of_splitting R k R[X] D K E (functionField p) L hcurve f hm hs ι
/-- Every field fiber of the finite-j normalization over a rational coefficient ring
in which 2p is invertible is reduced and normal. -/
theorem normal_of_two_unit (hp : IsUnit (p:R)) (h₂ : IsUnit (2:R)) (k : Type) [Field k] [Algebra R k] :
    IsReduced (closed p R k) ∧ IsIntegrallyClosed (closed p R k) := by
  let D := chart R
  let K := Submission.Lib.LegendreCover.base
  let E := RatFunc ℚ
  have h₂₅₆ : IsUnit (256:R) := by simpa only [show (2:R)^8 = 256 by norm_num] using h₂.pow 8
  have : IsDomain D := chart_domain R
  have : IsIntegrallyClosed D := chart_integrallyClosed R
  obtain ⟨_,_⟩ := chart_fiber_normal R k
  let : Algebra R[X] D := (jLineMap R).toAlgebra
  let : SMul R[X] D := (jLineMap R).toAlgebra.toSMul
  let : Module R[X] D := (jLineMap R).toAlgebra.toModule
  have : Module.Finite R[X] D := jLineMap_finite R h₂₅₆
  have : IsScalarTower R R[X] D := .of_algebraMap_eq fun r ↦ (jLineMap_C R r).symm
  let : Algebra D E := (chartToField R).toAlgebra
  let : Algebra R[X] K := (jBaseMap R).toAlgebra
  let : Algebra R[X] E := (jFieldMap R).toAlgebra
  have : IsFractionRing D E := chart_fractionRing R
  have : IsFractionRing R[X] K := jBaseMap_fractionRing R
  have : IsScalarTower R[X] K E := .of_algebraMap_eq' (jFieldMap_eq R)
  have : IsScalarTower R[X] D E := .of_algebraMap_eq' rfl
  have : FiniteDimensional K E := Module.finite_of_finrank_pos (generic_degree ▸ (by decide : 0 < 6))
  obtain ⟨f,hm,hs,h⟩ := LegendreTorsion.splitting.{0} R p hp h₂
  apply normal_of_chart p R k D K E (fun k' _ _ _ ↦ dedekind R k') f hm hs
  intro L _ _ _
  obtain ⟨φ,hφ⟩ := h L
  refine ⟨φ,hφ.trans (congrArg (algebraMap E L) ?_)⟩
  rw [← IsScalarTower.algebraMap_apply R[X] K E X]
  change _ = chartToField R (jLineMap R X)
  rw [jLineMap_X,chartToField_J]
/-- Smoothness of the complete finite-j order at every odd residue characteristic
different from the level. -/
theorem smooth_of_two_unit [IsDiscreteValuationRing R] [PerfectField (IsLocalRing.ResidueField R)]
    (hp : IsUnit (p : R)) (h₂ : IsUnit (2 : R)) :
    letI := (LocalizedOrder.structureRingHom R (sourceParameter p)⁻¹).toAlgebra
    Algebra.Smooth R (order p R) :=
  LocalizedOrder.finite_j_smooth_of_normal p R (normal_of_two_unit p R hp h₂ _)
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PrimeTrait
/-- Any rational prime distinct from the residue characteristic is a local unit. -/
theorem prime_unit (r q : ℕ) [Fact r.Prime] (hq : q.Prime) (hne : r ≠ q) : IsUnit (q : O r) := by
  have h := unit_away r (d := (q : ℤ)) (by exact_mod_cast hq.ne_zero) (by
    intro hr
    exact hne ((Nat.prime_dvd_prime_iff_eq Fact.out hq).mp (Nat.mem_primeFactors.mp hr).2.1))
  simpa only [Int.cast_natCast] using h
/-- On the localization of the integers at an odd prime r different from p,
the marked finite-j normalization is smooth. -/
theorem smooth_at_odd (r : ℕ) [Fact r.Prime] (hrp : r ≠ p) (hr₂ : r ≠ 2) :
    letI := (LocalizedOrder.structureRingHom (O r) (sourceParameter p)⁻¹).toAlgebra
    Algebra.Smooth (O r) (order p (O r)) := by
  exact smooth_of_two_unit p (O r) (prime_unit r p Fact.out hrp)
    (by simpa only [Nat.cast_ofNat] using prime_unit r 2 Nat.prime_two hr₂)
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.FiniteJNormal
