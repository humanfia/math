-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LocalizedOrder
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LocalizedOrder
open Polynomial IsLocalRing
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedModularOrders
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance fieldCharZero (p : ℕ) : CharZero (functionField p) := by
  let : CharZero (PowerSeries BaseRing) := PowerSeries.constantCoeff.charZero
  let : CharZero (FractionRing (PowerSeries BaseRing)) := IsFractionRing.charZero ..
  infer_instance
/-- Smoothness criterion for the local integral closure with X mapping to j. -/
theorem finite_j_smooth_of_normal (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [Algebra R ℚ] [IsFractionRing R ℚ]
    [PerfectField (ResidueField R)]
    (h : IsReduced (closed R (sourceParameter p)⁻¹ (ResidueField R)) ∧
      IsIntegrallyClosed (closed R (sourceParameter p)⁻¹ (ResidueField R))) :
    letI := (structureRingHom R (sourceParameter p)⁻¹).toAlgebra
    Algebra.Smooth R (ord R (sourceParameter p)⁻¹) := by
  let F := functionField p
  let K := FractionRing R[X]
  let t := (sourceParameter p)⁻¹
  let c := algebraMap R ℚ
  let g := (aeval (R := ℚ) t).toRingHom
  have he : line R t = g.comp (mapRingHom c) := by
    apply Polynomial.ringHom_ext' (hom_ext R _ _)
    change eval₂ _ _ X = aeval _ (X.map c)
    rw [eval₂_X,map_X,aeval_X]
  have hi : Function.Injective (line R t) := by
    rw [he]
    exact (transcendental_iff_injective.mp (Mazur__normalized_finite_j_open_smooth.source_j_transcendental p)).comp
      (Polynomial.map_injective c (IsFractionRing.injective R ℚ))
  let i := IsFractionRing.lift (K := K) hi
  let := (line R t).toAlgebra
  let := i.toAlgebra
  let := (structureRingHom R t).toAlgebra
  have : CharZero R := c.charZero
  have : CharZero (FractionRing R) := IsFractionRing.charZero R
  have : CharZero K := IsFractionRing.charZero R[X]
  have : IsScalarTower R[X] K F := .of_algebraMap_eq fun x ↦ (IsFractionRing.lift_algebraMap hi x).symm
  have : IsScalarTower R R[X] (ord R t) := .of_algebraMap_eq' rfl
  have hx : i (algebraMap R[X] K X) = t := (IsFractionRing.lift_algebraMap hi X).trans (eval₂_X ..)
  have := finite_over_parameter i (algebraMap R[X] K X)⁻¹ ((map_inv₀ i _).trans ((congrArg Inv.inv hx).trans (inv_inv _)))
  have := IsIntegralClosure.finite R[X] K F (ord R t)
  obtain ⟨_,_⟩ := h
  exact Submission.Lib.NormalLineModel.normalization_smooth_of_closed_fiber R (ord R t) K F
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LocalizedOrder
