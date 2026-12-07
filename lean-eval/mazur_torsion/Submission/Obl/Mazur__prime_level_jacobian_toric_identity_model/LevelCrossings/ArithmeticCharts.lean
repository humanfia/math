import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.GeometricCrossings
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Limits Polynomial TensorProduct
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve NodalPicard
open scoped TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
-- Adapted from o035/x0177, ProjectiveSpecialFiber.lean at 1ce2afd.
/-- In a characteristic-p fiber the integers inverted to pass from Z
to Z_(p) already act by units. -/
def tensorAtLevel (p : ℕ) [Fact p.Prime] (k A : Type*) [Field k] [CharP k p]
    [Algebra (ZMod p) k] [CommRing A] :
    k ⊗[ℤ] atLevel p A ≃ₐ[k] k ⊗[ℤ] A := by
  let D := k ⊗[ℤ] A
  let i : A →ₐ[ℤ] D := Algebra.TensorProduct.includeRight
  let M := (verticalDenominators p A).map i
  have hu : M ≤ IsUnit.submonoid D := by
    rintro _ ⟨_,⟨n,hn,rfl⟩,rfl⟩
    change IsUnit (i (n:A))
    rw [map_intCast,← map_intCast (algebraMap (ZMod p) D)]
    exact (isUnit_iff_ne_zero.mpr hn).map _
  have : IsLocalization ((verticalDenominators p A).map (Algebra.TensorProduct.includeRight (R := ℤ) (A := k))) (k ⊗[ℤ] A) :=
    IsLocalization.of_le_isUnit hu
  have : IsScalarTower ℤ A (atLevel p A) := IsScalarTower.of_algebraMap_eq'
    (Subsingleton.elim _ _)
  exact IsLocalization.tensorProductEquivOfMapIncludeRight ℤ k (verticalDenominators p A) (atLevel p A) D
attribute [local instance 2100] Algebra.toModule
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Algebra (ZMod p) k]
abbrev chartMorphism (i : Fin 2) := (baseChange k).map (inclusion p i)
local instance chart_open (i : Fin 2) : IsOpenImmersion (chartMorphism p k i).left :=
  MorphismProperty.overPullbackMap (P := @IsOpenImmersion) (scalarMap ℤ k) _ (open_inclusion p i)
abbrev chartOpen (i : Fin 2) := (chartMorphism p k i).left.opensRange
def chartToSpec (i : Fin 2) :
    (chartOpen p k i).toScheme ≅ Spec (.of (k ⊗[ℤ] chartOrder p i)) :=
  (chartMorphism p k i).left.isoOpensRange.symm ≪≫
    (Over.forget _).mapIso (affineFiberIso ℤ k (chartOrder p i))
/-- The finite-j open of the actual model over an algebraically closed field
of characteristic p is a pair of lines glued at a nonempty set of simple nodes. -/
theorem finite_chart_nodes [IsAlgClosed k] :
    ∃ (Q : (ZMod p)[X]), Q.Separable ∧ 0 < Q.natDegree ∧ Q ∣ X-X^(p*p) ∧
      let J := nodeSet (Q.map (algebraMap (ZMod p) k))
      Nonempty J ∧ Nonempty ((chartOpen p k 0).toScheme ≅ Spec (.of (gluedPair
        (nodeEvaluation (fun i : J ↦ i.val^p)) (nodeEvaluation Subtype.val)))) := by
  obtain ⟨Q,hs,hn,hd,ho,⟨e⟩⟩ := geometric_finite_fiber p k
  obtain ⟨a⟩ := finite_normalization_equiv p
  let b := Algebra.TensorProduct.congr (R := ℤ) (AlgEquiv.refl (R := k) (A₁ := k)) a.toIntAlgEquiv
  let g := b.toRingEquiv.trans ((tensorAtLevel p k (primeFiniteJModel p)).symm.toRingEquiv.trans e)
  exact ⟨Q,hs,hn,hd,ho,⟨chartToSpec p k 0 ≪≫ Scheme.Spec.mapIso g.toCommRingCatIso.symm.op⟩⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
