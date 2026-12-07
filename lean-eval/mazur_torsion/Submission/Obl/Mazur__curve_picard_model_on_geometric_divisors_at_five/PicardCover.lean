import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ProperFamily
import Submission.Lib.CurvePicardDiagonal.UniversalClass
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.Model
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite MonObj
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal Submission.Lib.GeometricDivisors
noncomputable section
universe u
variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {C : Over S}
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
    (c : Over.mk (𝟙 S) ⟶ C) (G : Grp (Over S)) (e : yonedaGrp.obj G ≅ RelativePicard.functor c)
include c e
theorem exists_family_of_geometric_point {k : Type u} [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ S)
    (y : Over.mk t ⟶ G.X) : ∃ (F : ProperFamily G) (v : Over.mk t ⟶ F.V), v ≫ F.v = y := by
  classical
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := commutative_of_represents c G e
  obtain ⟨L, hL⟩ := exists_normalizedDiagonal c
  let T := Over.mk t
  let u : (T ⟶ G.X) →* Picard.Group (C ⊗ T).left :=
    (RelativePicard.classes c T).subtype.comp (e.hom.app (op T)).hom
  have hu : Function.Injective u := Subtype.val_injective.comp
    (ConcreteCategory.bijective_of_isIso (e.hom.app (op T))).injective
  let a₀ : C ⟶ G.X := (e.inv.app (op C)) L
  let a := a₀ / (toUnit C ≫ c ≫ a₀)
  let b : T ⟶ C := toUnit T ≫ c
  have ha : c ≫ a = 1 := by
    change c ≫ (_ / _) = _
    rw [GrpObj.comp_div, ← Category.assoc, comp_toUnit, show toUnit (Over.mk (𝟙 S)) = 𝟙 _ from toUnit_unit, Category.id_comp, div_self']
  let d (x : T ⟶ C) := Finsupp.single x (1 : ℤ) - Finsupp.single b 1
  have h₀ (x : T ⟶ C) : u (x ≫ a₀) = fiberClass C t (.ofAdd (d x)) := by
    have hn : (e.hom.app (op T)) (x ≫ a₀) = (RelativePicard.functor c).map x.op
        ((e.hom.app (op C)) a₀) := congr($(e.hom.naturality x.op) a₀)
    have he : (e.hom.app (op C)) a₀ = L := congr($(e.inv_hom_id_app (op C)) L)
    rw [he] at hn
    exact (congrArg Subtype.val hn).trans (hL k t x)
  have hb : u (b ≫ a₀) = 1 := by
    rw [h₀, show d b = 0 from sub_self _]
    exact map_one _
  have hpoint (x : T ⟶ C) : u (x ≫ a) = fiberClass C t (.ofAdd (d x)) := by
    change u (x ≫ (_ / _)) = _
    rw [GrpObj.comp_div, map_div, ← Category.assoc, comp_toUnit, ← Category.assoc, hb, div_one, h₀]
  obtain ⟨D, hD⟩ := RelativePicard.exists_divisor c t ((e.hom.app (op T)) y)
  obtain ⟨F, v, hv⟩ := ProperFamily.of_sum c a ha D.val
  refine ⟨F, v, hu ?_⟩
  rw [hv]
  change u (∏ x ∈ D.val.support, (x ≫ a) ^ D.val x) = u y
  rw [map_prod]
  trans ∏ x ∈ D.val.support, fiberClass C t (.ofAdd (d x) ^ D.val x)
  · apply Finset.prod_congr rfl
    intro x _
    rw [map_zpow, map_zpow, hpoint]
  rw [← map_prod, ← show fiberClass C t (.ofAdd D.val) = u y from hD]
  apply congrArg (fiberClass C t)
  apply Multiplicative.toAdd.injective
  change ∑ x ∈ D.val.support, D.val x •
    (Finsupp.single x (1 : ℤ) - Finsupp.single b 1) = D.val
  simp_rw [zsmul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, show ∑ x ∈ D.val.support, D.val x = 0 from D.property,
    zero_smul, sub_zero]
  convert D.val.sum_single using 1
  exact Finset.sum_congr rfl fun x _ => Finsupp.smul_single_one _ _
/-- A single proper family reaches every point of a separated Picard
representative, including nonclosed points over the generic point of S. -/
theorem cover_of_represents (hsep : IsSeparated G.X.hom) :
    ∃ (V : Over S) (v : V ⟶ G.X), Surjective v.left ∧ IsProper V.hom ∧
      GeometricallyConnected V.hom := by
  have cover (y : G.X.left) : ∃ F : ProperFamily G, y ∈ Set.range F.v.left := by
    let K := G.X.left.residueField y
    let q := geometricPoint K ≫ G.X.left.fromSpecResidueField y
    let p : Over.mk (q ≫ G.X.hom) ⟶ G.X := Over.homMk q
    obtain ⟨F, v, hv⟩ := exists_family_of_geometric_point c G e _ p
    let z := IsLocalRing.closedPoint (AlgebraicClosure K)
    refine ⟨F, v.left z, ?_⟩
    change (v ≫ F.v).left z = y
    rw [hv]
    change G.X.left.fromSpecResidueField y ((geometricPoint K) z) = y
    exact G.X.left.fromSpecResidueField_apply y ((geometricPoint K) z)
  obtain ⟨F, hF⟩ := ProperFamily.exists_surjective cover
  exact ⟨F.V, F.v, hF, F.proper, F.connected⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
