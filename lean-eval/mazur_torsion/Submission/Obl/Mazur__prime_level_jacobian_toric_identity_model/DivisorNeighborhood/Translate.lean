import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TranslatedCharts
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
open AlgebraicGeometry CategoryTheory Opposite
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open OpenChart
noncomputable section
universe u
variable {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})
theorem translate_to_identity (H : OpenChart (underlying G)) (hH : Smooth H.space.hom)
    (σ : Over.mk (𝟙 S) ⟶ H.space) :
    ∃ J : OpenChart (underlying G), Smooth J.space.hom ∧
      ∃ s : Over.mk (𝟙 S) ⟶ J.space, G.map s.op J.value = 1 := by
  let B := Over.mk (𝟙 S)
  let π (T : Over S) : T ⟶ B := Over.homMk T.hom (Category.comp_id _)
  let b := G.map σ.op H.value
  let β (T : Over S) := G.map (π T).op b
  have nat {T V : Over S} (f : V ⟶ T) : G.map f.op (β T) = β V := by
    change G.map f.op (G.map (π T).op b) = _
    rw [←Functor.map_comp_apply,←op_comp]
    exact congrArg (fun g : V ⟶ B ↦ G.map g.op b) (Over.OverMorphism.ext f.w)
  let J := translate G H β nat
  refine ⟨J,hH,σ,?_⟩
  change G.map σ.op ((show G.obj (op H.space) from H.value) * (β H.space)⁻¹) = 1
  rw [map_mul,map_inv,nat]
  have ep : π B = 𝟙 B := Over.OverMorphism.ext rfl
  change b * (G.map (π B).op b)⁻¹ = 1
  rw [ep,op_id,G.map_id]
  exact mul_inv_cancel b
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood
