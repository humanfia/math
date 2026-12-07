import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PointDimension
open Algebra
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
theorem quotient_degree (P : Ideal A) [P.IsPrime] : trdeg k P.ResidueField ≤ trdeg k A := by
  have : Algebra.IsAlgebraic (A ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (A ⧸ P))
  rw [← trdeg_add_eq k (A ⧸ P),trdeg_eq_zero (R := A ⧸ P) (A := P.ResidueField),add_zero]
  exact trdeg_le_of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
private theorem degree_eq_finite (k L F : Type u) [Field k] [Field L] [Field F]
    [Algebra k L] [Algebra L F] [Algebra k F] [IsScalarTower k L F] [Module.Finite L F] :
    trdeg k F = trdeg k L := by
  have H := trdeg_add_eq k L (A := F)
  rw [trdeg_eq_zero (R := L) (A := F),add_zero] at H
  exact H.symm
set_option maxHeartbeats 300000 in
/-- A point of an affine chart standard smooth of dimension n has residue field of
transcendence degree at most n over the ground field. -/
theorem degree_le {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n k A]
    (P : Ideal A) [P.IsPrime] : trdeg k P.ResidueField ≤ n := by
  let S := MvPolynomial (Fin n) k
  obtain ⟨g,hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n k A
  let : Algebra S A := g.toRingHom.toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : Etale S A := RingHom.etale_algebraMap.mp hg
  let Q := P.under S
  let := Localization.AtPrime.algebraOfLiesOver Q P
  have : Module.Finite Q.ResidueField P.ResidueField := inferInstance
  have : IsScalarTower k Q.ResidueField P.ResidueField := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k S Q.ResidueField,IsScalarTower.algebraMap_apply k A P.ResidueField]
    change algebraMap A P.ResidueField (algebraMap k A a) =
      Ideal.ResidueField.map Q P g.toRingHom rfl (algebraMap S Q.ResidueField (algebraMap k S a))
    rw [Ideal.ResidueField.map_algebraMap]
    exact congrArg (algebraMap A P.ResidueField) (g.commutes a).symm
  calc trdeg k P.ResidueField = trdeg k Q.ResidueField := degree_eq_finite k Q.ResidueField P.ResidueField
       _ ≤ trdeg k S := quotient_degree Q
       _ = n := by simp [S,MvPolynomial.trdeg_of_isDomain]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PointDimension
