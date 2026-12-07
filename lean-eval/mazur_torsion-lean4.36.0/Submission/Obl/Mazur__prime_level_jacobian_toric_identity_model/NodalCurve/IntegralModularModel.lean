import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.MarkedModularField
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
open LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedProjectiveLine
open Submission.Lib.PrimeChartCompactification.ProjectiveLine
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps Submission.Lib.PrimeModularPolynomial
open scoped Polynomial nonZeroDivisors
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev fullModularProjection := projection
abbrev fullModularStructure := structureHom
set_option backward.isDefEq.respectTransparency false
/-- The proper model has the two normalized integral orders as its affine charts. -/
theorem fullModular_affine_models (p : ℕ) [Fact p.Prime] :
    Nonempty (((fullModularProjection p ⁻¹ᵁ coordOpen ℤ 0).toScheme) ≅ Spec (.of (primeFiniteJModel p))) ∧
    Nonempty (((fullModularProjection p ⁻¹ᵁ coordOpen ℤ 1).toScheme) ≅ Spec (.of (reciprocalJModel p))) := by
  obtain ⟨e⟩ := finite_normalization_equiv p
  obtain ⟨e'⟩ := reciprocal_normalization_equiv p
  have h (i : Fin 2) := (coordAffine ℤ i).preimage (fullModularProjection p)
  let E := (finiteSections (parameter_ne_zero p)).trans e
  let E' := (reciprocalSections (sourceParameter p)).trans e'
  exact ⟨⟨(h 0).isoSpec ≪≫ Scheme.Spec.mapIso E.toCommRingCatIso.symm.op⟩,
    ⟨(h 1).isoSpec ≪≫ Scheme.Spec.mapIso E'.toCommRingCatIso.symm.op⟩⟩
private theorem flat_to_integers {A : Type} [CommRing A] [IsDomain A] [CharZero A]
    (g : Spec (.of A) ⟶ Spec (.of ℤ)) : Flat g := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  rw [Flat.SpecMap_iff,show φ.hom = algebraMap ℤ A from Subsingleton.elim _ _]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance
private theorem plane_charZero (P : ℤ[X][X]) (hm : P.Monic) (hd : 0 < P.degree) (hp : Prime P) :
    CharZero (planeNormalization P) := by
  let A := AdjoinRoot P
  let : IsDomain A := AdjoinRoot.isDomain_of_prime hp
  let : FaithfulSMul ℤ[X] A := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos hm hd
  let L := FractionRing A
  have := charZero_of_injective_algebraMap (R := ℤ[X]) (A := L) (FaithfulSMul.algebraMap_injective _ _)
  exact (integralClosure ℤ[X] L).val.toRingHom.charZero
theorem fullModularStructure_flat (p : ℕ) [Fact p.Prime] : Flat (fullModularStructure p) := by
  let U := fun (i : Fin 2) => fullModularProjection p ⁻¹ᵁ coordOpen ℤ i
  have hc : ⨆ i, U i = ⊤ := by
    apply top_unique
    intro y _
    rcases Submission.Obl.Mazur__prime_level_chart_compactification.mem_coordinate_open ℤ
      (fullModularProjection p y) with h | h
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0,h⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨1,h⟩
  obtain ⟨⟨e⟩,⟨e'⟩⟩ := fullModular_affine_models p
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) U hc
  intro i
  fin_cases i
  · rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) e.inv]
    have := AdjoinRoot.isDomain_of_prime (prime_modular_equation p)
    have := plane_charZero _ (phi_monic_natDegree p).1
      (natDegree_pos_iff_degree_pos.mp (by rw [(phi_monic_natDegree p).2]; omega)) (prime_modular_equation p)
    exact flat_to_integers _
  · rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Flat) e'.inv]
    have := AdjoinRoot.isDomain_of_prime (prime_reciprocal_modular_equation p)
    have := plane_charZero _ (monic_reciprocal_monic p)
      (natDegree_pos_iff_degree_pos.mp (by rw [monic_reciprocal_degree p]; omega))
      (prime_reciprocal_modular_equation p)
    exact flat_to_integers _
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalCurve
