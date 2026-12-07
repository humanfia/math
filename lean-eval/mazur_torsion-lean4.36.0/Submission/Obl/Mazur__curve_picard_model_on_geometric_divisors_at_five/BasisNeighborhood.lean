import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartNeighborhood
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.QuotientBasisChange
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A T U k : Type u} [CommRing R] [CommRing A] [CommRing T] [CommRing U] [Field k]
    [Algebra R A] [Algebra R T] [Algebra R U] [Algebra R k] {n : ℕ}
theorem exists_field_at (Y : Over (Spec (.of R))) (x : Y.left) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra R K) (b : affineTest R K ⟶ Y),
      b.left (IsLocalRing.closedPoint K) = x := by
  let K := Y.left.residueField x
  let f := Y.left.fromSpecResidueField x
  let := (Spec.preimage (f ≫ Y.hom)).hom.toAlgebra
  exact ⟨K,inferInstance,inferInstance,Over.homMk f (Spec.map_preimage _).symm,Y.left.fromSpecResidueField_apply x _⟩
namespace AffineOpen
variable {C : Over (Spec (.of R))} (W : AffineOpen C A) (b : Fin n → A)
    (I : (C ⊗ affineTest R T).left.IdealSheafData)
def basisSet : Set (PrimeSpectrum T) := basisLocus (R := T) (quotientColumns b (W.restriction I))
theorem basis_field (v : affineTest R k ⟶ affineTest R T) :
    v.left (IsLocalRing.closedPoint k) ∈ W.basisSet b I ↔
      ∃ K : BasedIdeal R k b, K.val = W.restriction (I.comap (C ◁ v).left) := by
  obtain ⟨h,rfl⟩ := testMap_surjective v
  let := h.toRingHom.toAlgebra
  have : IsScalarTower R T k := IsScalarTower.of_algebraMap_eq' h.comp_algebraMap.symm
  have he : (testMap h).left (IsLocalRing.closedPoint k) = FieldConditions.kernelPoint T k := by
    apply PrimeSpectrum.ext
    change (IsLocalRing.maximalIdeal k).comap h.toRingHom = RingHom.ker h.toRingHom
    rw [IsLocalRing.maximalIdeal_eq_bot]
    rfl
  rw [he,W.restriction_baseChange]
  change Function.Bijective ((columns (R := T) (quotientColumns b (W.restriction I))).baseChange
    (FieldConditions.kernelPoint T k).asIdeal.ResidueField) ↔ _
  rw [← FieldConditions.bijective_at_point (K := k)]
  exact (based_after_extension (U := k) b (W.restriction I)).symm
theorem basisSet_preimage (g : affineTest R U ⟶ affineTest R T) :
    W.basisSet b (I.comap (C ◁ g).left) = g.left ⁻¹' W.basisSet b I := by
  ext x
  obtain ⟨k,_,_,v,hv⟩ := exists_field_at (affineTest R U) x
  rw [← hv]
  change v.left _ ∈ W.basisSet b _ ↔ (v ≫ g).left _ ∈ W.basisSet b I
  rw [W.basis_field,W.basis_field,← Scheme.IdealSheafData.comap_comp,← Over.comp_left,← whiskerLeft_comp]
theorem based_of_basisSet [Module.Finite T ((T ⊗[R] A) ⧸ W.restriction I)]
    [Module.Projective T ((T ⊗[R] A) ⧸ W.restriction I)] (h : ∀ x, x ∈ W.basisSet b I) :
    ∃ K : BasedIdeal R T b, K.val = W.restriction I :=
  (based_iff_columns ..).mpr (bijective_of_basisLocus _ h)
end AffineOpen
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
