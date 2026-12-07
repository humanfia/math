import Mathlib
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open scoped TensorProduct
open AddMonoidAlgebra
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : ℕ}
/-- The coaction on functions of the affine group with coordinate algebra
R[ℤ/n], obtained from the torsor isomorphism on the two projections. -/
def coaction (e : A ⊗[R] A ≃ₐ[A] AddMonoidAlgebra A (ZMod n)) :
    A →ₐ[R] AddMonoidAlgebra A (ZMod n) :=
  (e.restrictScalars R).toAlgHom.comp Algebra.TensorProduct.includeRight
variable (e : A ⊗[R] A ≃ₐ[A] AddMonoidAlgebra A (ZMod n))
private theorem left_value (a : A) : e (a ⊗ₜ[R] 1) = single 0 a := by
  exact (e.commutes a).trans (by rfl)
/-- Faithfully flat descent identifies the torsor's weight-zero functions
with the base ring. -/
theorem descends_of_weight_zero [Module.FaithfullyFlat R A] {a : A}
    (ha : coaction e a = single 0 a) : ∃ r : R, algebraMap R A r = a := by
  apply ((Algebra.IsEffective.of_faithfullyFlat R A) a).mp
  rw [Algebra.TensorProduct.includeLeftSubRight_apply]
  apply sub_eq_zero.mpr
  apply e.injective
  exact (left_value e a).trans ha.symm
private theorem coefficient_tmul (i : ZMod n) (x y : A) :
    (e (x ⊗ₜ[R] y)).coeff i = x * (coaction e y).coeff i := by
  have eq : x ⊗ₜ[R] y = (x ⊗ₜ[R] 1) * (1 ⊗ₜ[R] y) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [eq, map_mul, left_value]
  change (single 0 x * coaction e y).coeff i = _
  simp
/-- Coassociativity in coefficients says that the ith coefficient of the
coaction is itself homogeneous of weight i. -/
def HomogeneousCoefficients : Prop := ∀ (a : A) (i : ZMod n),
  coaction e ((coaction e a).coeff i) = single i ((coaction e a).coeff i)
private theorem degree_zero_product [Module.FaithfullyFlat R A] (hd : HomogeneousCoefficients e) (x y : A) (i : ZMod n) :
    ∃ r : R, algebraMap R A r = (coaction e x).coeff (-i) * (coaction e y).coeff i := by
  apply descends_of_weight_zero e
  rw [map_mul, hd, hd, single_mul_single, neg_add_cancel]
/-- On a faithfully flat cyclotomic torsor over a local ring, each weight
has a homogeneous unit. This follows by expanding the inverse image of a
group-algebra basis vector under the torsor isomorphism. -/
theorem exists_weight_unit [IsLocalRing R] [Module.FaithfullyFlat R A]
    (hd : HomogeneousCoefficients e) (i : ZMod n) :
    ∃ w : Aˣ, coaction e w.val = single i w.val := by
  classical
  obtain ⟨k, x, y, hxy⟩ := TensorProduct.exists_sum_tmul_eq (e.symm (single i 1))
  have hsum : (1 : A) = ∑ j, x j * (coaction e (y j)).coeff i := by
    have H := congrArg (fun z ↦ (e z).coeff i) hxy
    simpa only [AlgEquiv.apply_symm_apply, coeff_single, Finsupp.single_eq_same, map_sum,
      coeff_sum, Finsupp.finsetSum_apply, coefficient_tmul] using H
  have project := congrArg (fun z ↦ (coaction e z).coeff 0) hsum
  have hzero : (1 : A) = ∑ j, (coaction e (x j)).coeff (-i) * (coaction e (y j)).coeff i := by
    simpa [map_sum, coeff_sum, Finsupp.finsetSum_apply, (show ∀ a i, coaction e ((coaction e a).coeff i) = _ from hd), AddMonoidAlgebra.one_def] using project
  choose r hr using fun j ↦ degree_zero_product e hd (x j) (y j) i
  have hrOne : ∑ j, r j = 1 := by
    apply FaithfulSMul.algebraMap_injective R A
    simpa only [map_sum, hr, map_one] using hzero.symm
  obtain ⟨j, _, hj⟩ := IsLocalRing.exists_of_isUnit_sum (hrOne ▸ isUnit_one)
  have hu := hj.map (algebraMap R A)
  rw [hr] at hu
  let v := isUnit_of_mul_isUnit_right hu
  exact ⟨v.unit, hd (y j) i⟩
/-- The Kummer equation on an integral local cyclotomic torsor. -/
theorem exists_kummer_unit [IsLocalRing R] [Module.FaithfullyFlat R A]
    (hd : HomogeneousCoefficients e) :
    ∃ (w : Aˣ) (u : Rˣ), coaction e w.val = single (1 : ZMod n) w.val ∧
      w^n = Units.map (algebraMap R A).toMonoidHom u := by
  obtain ⟨w, hw⟩ := exists_weight_unit e hd 1
  obtain ⟨r, hr⟩ := descends_of_weight_zero e (a := w.val^n) (by rw [map_pow, hw, single_pow]; simp)
  have hu : IsUnit r := isUnit_of_map_unit (algebraMap R A) r (hr ▸ w.isUnit.pow n)
  exact ⟨w, hu.unit, hw, Units.ext hr.symm⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
