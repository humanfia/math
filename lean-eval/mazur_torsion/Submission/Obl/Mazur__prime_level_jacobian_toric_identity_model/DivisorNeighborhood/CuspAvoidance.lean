import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.ChartGeometry
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ChartSupport
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartUniqueness
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Lib.FiniteProjectiveLineFiber
open Submission.Obl.Mazur__prime_level_chart_compactification
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open HilbertChart MarkedProjectiveLine ArithmeticCurve LevelCrossings NodalCurve
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (s : finiteOrder p R)
private theorem integral_cusp_outside (z : Spec (.of ℤ)) :
    (cusp p).left z ∉ Set.range (inclusion p 0).left := by
  let y := Spec.map (CommRingCat.ofHom (IntegralModularDisk.disk p))
    (Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff (R := ℤ))) z)
  change (inclusion p 1).left y ∉ Set.range (inclusion p 0).left
  intro h
  apply (integral_overlap p y).mp h
  change PowerSeries.constantCoeff (IntegralModularDisk.disk p (rawParameter p)) ∈ z.asIdeal
  rw [show IntegralModularDisk.disk p (rawParameter p) = _ from IntegralModularDisk.disk_parameter p]
  simp [IntegralModularDisk.reciprocal]
private theorem into_integral (x : Spec (.of (Localization.Away s))) :
    pullback.fst (model p).hom (scalarMap ℤ R) ((localizedOpen p R s).j x) ∈ Set.range (inclusion p 0).left := by
  let z := Spec.map (CommRingCat.ofHom (algebraMap (finiteOrder p R) (Localization.Away s))) x
  exact ⟨_, congrArg (fun f : Spec (.of (finiteOrder p R)) ⟶ (model p).left ↦ f z)
    (specialMark_square ℤ R (inclusion p 0)).symm⟩
theorem localizedOpen_avoids : (localizedOpen p R s).AvoidsMark (sectionOver p R) := by
  rintro x ⟨z,hz⟩
  let f := pullback.fst (model p).hom (scalarMap ℤ R)
  have hj := into_integral p R s x
  have hc : f ((sectionOver p R).left z) = (cusp p).left (scalarMap ℤ R z) :=
    congrArg (fun g : Spec (.of R) ⟶ (model p).left ↦ g z) (section_fst p R)
  exact integral_cusp_outside p _ (hc ▸ (hz ▸ hj : f ((sectionOver p R).left z) ∈ _))
theorem localizedOpen_left : Set.range (localizedOpen p R s).j ⊆ ((modular_pencil p R).l.U : Set _) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz⟩ := into_integral p R s x
  change (pullback.fst (model p).hom (scalarMap ℤ R) ((localizedOpen p R s).j x)) ∈ projection p ⁻¹ᵁ coordOpen ℤ 0
  rw [←hz]
  exact ((chartIso p 0).inv z).property
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
