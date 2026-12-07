import Submission.Lib.CurvePicardDiagonal.UniversalClass
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleSpace
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace SignedTuples
open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
universe u
noncomputable section
variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {C : Over S}
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
    (c : Over.mk (𝟙 S) ⟶ C)
theorem normalized_sum {α : Type*} (d : α →₀ ℤ) (b : α) (h : ∑ x ∈ d.support, d x = 0) :
    ∑ x ∈ d.support, d x • (Finsupp.single x (1 : ℤ) - Finsupp.single b 1) = d := by
  simp_rw [zsmul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul,h,zero_smul,sub_zero]
  convert d.sum_single using 1
  exact Finset.sum_congr rfl fun x _ => Finsupp.smul_single_one _ _
theorem realizes {K : Type u} [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (M : RelativePicard.classes c (Over.mk t)) :
    ∃ (n : ℕ) (β : RelativePicard.classes c (TupleSpace.tuple C n))
      (x : Over.mk t ⟶ TupleSpace.tuple C n), RelativePicard.pull c x β = M := by
  classical
  obtain ⟨L,hL⟩ := exists_normalizedDiagonal c
  obtain ⟨D,hD⟩ := RelativePicard.exists_divisor c t M
  let n := Fintype.card D.val.support
  let e := Fintype.equivFin D.val.support
  let x := TupleSpace.assemble (fun i : Fin n => (e.symm i).val)
  let a (z : D.val.support) := RelativePicard.pull c (TupleSpace.coord C n (e z)) L
  let β := ∏ z : D.val.support, (a z) ^ D.val z
  refine ⟨n,β,x,Subtype.ext ?_⟩
  let b := toUnit (Over.mk t) ≫ c
  let δ (z : Over.mk t ⟶ C) := Finsupp.single z (1 : ℤ) - Finsupp.single b 1
  have ha (z : D.val.support) : (RelativePicard.pull c x (a z)).val = fiberClass C t (.ofAdd (δ z)) := by
    have w : x ≫ TupleSpace.coord C n (e z) = z.val := by simp [x]
    have h := congr($((RelativePicard.functor c).map_comp (TupleSpace.coord C n (e z)).op x.op) L)
    change RelativePicard.pull c (x ≫ TupleSpace.coord C n (e z)) L = RelativePicard.pull c x (a z) at h
    rw [← h,w]
    exact hL K t z
  change (RelativePicard.classes c (Over.mk t)).subtype (RelativePicard.pull c x (∏ _, _)) = M.val
  simp only [map_prod,map_zpow]
  trans ∏ z : D.val.support, fiberClass C t ((.ofAdd (δ z)) ^ D.val z)
  · apply Finset.prod_congr rfl
    intro z _
    rw [map_zpow,← ha]
    rfl
  let ψ (z : Over.mk t ⟶ C) := fiberClass C t ((.ofAdd (δ z)) ^ D.val z)
  trans ∏ z ∈ D.val.support, ψ z
  · exact Finset.prod_coe_sort D.val.support ψ
  dsimp only [ψ]
  rw [← map_prod,← hD]
  apply congrArg (fiberClass C t)
  exact Multiplicative.toAdd.injective (normalized_sum D.val b D.property)
end
end SignedTuples
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
