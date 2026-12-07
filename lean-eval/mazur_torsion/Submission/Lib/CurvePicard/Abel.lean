import Submission.Lib.GeometricDivisorDescent
import Submission.Lib.CurvePicard.Relative
namespace Submission.Lib.CurvePicard
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj Opposite
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.GeometricDivisorDescent
universe u
noncomputable section
variable {K : Type u} [Field K] {X : Over (Spec (.of K))}
theorem sum_pointDifference (b : Points X) (D : DivisorZero X) :
    ∑ x ∈ D.val.support, D.val x • (pointDifference x b).val = D.val := by
  change ∑ x ∈ D.val.support, D.val x •
    (Finsupp.single x (1 : ℤ) - Finsupp.single b (1 : ℤ)) = _
  simp_rw [zsmul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, show ∑ x ∈ D.val.support, D.val x = 0 from D.property, zero_smul, sub_zero]
  convert D.val.sum_single using 1
  apply Finset.sum_congr rfl
  intro x hx
  exact Finsupp.smul_single_one _ _
variable [GeometricallyIntegral X.hom] [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
variable (c : Over.mk (𝟙 _) ⟶ X)
/-- The prescribed fibers of a degree-zero line bundle on the square of the
curve. The fiber at x is the class of the divisor [x] - [c]. -/
def IsAbelClass (L : RelativePicard.classes c X) : Prop :=
  ∀ x : Points X, Picard.pull (X ◁ x).left L.val = fiberClass X (geometricPoint K)
    (.ofAdd (pointDifference x (toUnit _ ≫ c)).val)
namespace RelativePicard
theorem exists_abel_map (P : AbelianScheme (Spec (.of K)))
    (e : yonedaGrp.obj P.group ≅ functor c)
    (L : classes c X) (hL : IsAbelClass c L) :
    ∃ a : X ⟶ P.group.X, c ≫ a = η[P.group.X] ∧ Function.Surjective (value P a) ∧
      ∀ D ∈ relations P a, IsPrincipal D := by
  classical
  have := P.commutative
  let T := Over.mk (geometricPoint K)
  let a : X ⟶ P.group.X := (e.inv.app (op X)) L
  let u : Points P.group.X →* Picard.Group (X ⊗ T).left :=
    (classes c T).subtype.comp (e.hom.app (op T)).hom
  have hu : Function.Injective u := Subtype.val_injective.comp
    (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).injective
  let b : Points X := toUnit T ≫ c
  have hpoint (x : Points X) :
      u (x ≫ a) = fiberClass X (geometricPoint K) (.ofAdd (pointDifference x b).val) := by
    have hn : (e.hom.app (op T)) (x ≫ a) = (functor c).map x.op ((e.hom.app (op X)) a) :=
      congr($(e.hom.naturality x.op) a)
    have ha : (e.hom.app (op X)) a = L := congr($(e.inv_hom_id_app (op X)) L)
    rw [ha] at hn
    exact (congrArg Subtype.val hn).trans (hL x)
  have heval (D : DivisorZero X) :
      u (value P a D) = fiberClass X (geometricPoint K) (.ofAdd D.val) := by
    let h := fiberClass X (geometricPoint K)
    change u (∏ x ∈ D.val.support, (x ≫ a) ^ D.val x) = _
    rw [map_prod]
    trans ∏ x ∈ D.val.support, h (Multiplicative.ofAdd (pointDifference x b).val ^ D.val x)
    · apply Finset.prod_congr rfl
      intro x _
      rw [map_zpow, map_zpow]
      exact congrArg (· ^ D.val x) (hpoint x)
    rw [← map_prod]
    apply congrArg h
    apply Multiplicative.toAdd.injective
    simpa using sum_pointDifference b D
  refine ⟨a, ?_, ?_, ?_⟩
  · have : Epi (toUnit T).left := Flat.epi_of_flat_of_surjective (geometricPoint K)
    have := Over.epi_of_epi_left (toUnit T)
    apply (cancel_epi (toUnit T)).mp
    rw [← Category.assoc]
    change b ≫ a = 1
    apply hu
    rw [hpoint, map_one]
    change fiberClass X _ (.ofAdd (Finsupp.single b 1 - Finsupp.single b 1)) = _
    rw [sub_self]
    exact map_one _
  · intro p
    obtain ⟨D, hD⟩ := exists_divisor c (geometricPoint K) ((e.hom.app (op T)) p)
    exact ⟨D, hu ((heval D).trans hD)⟩
  · intro D hD
    apply (fiberClass_eq_one_iff X D).mp
    rw [← heval, show value P a D = 1 from hD, map_one]
end RelativePicard
end
end Submission.Lib.CurvePicard
