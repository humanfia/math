import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartCoverage
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SignedTuples
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PicardAtlas
open AlgebraicGeometry CategoryTheory Limits Opposite TotalPresheaf
open Submission.Lib.CurvePicard RelativePicard OpenChart
universe u
noncomputable section
variable {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u)
def HasFiberCharts : Prop := ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
  ∃ H : OpenChart F, Smooth H.space.hom ∧ Nonempty (Over.mk t ⟶ H.space)
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Over.mk (𝟙 _) ⟶ C)
theorem covers (samples : ∀ n, GeometricSampling.Samples (TupleSpace.tuple C n))
    (chart : HasFiberCharts (PicardDescent.relFunctor c)) :
    GeometricAtlas (PicardDescent.relFunctor c) := by
  rintro K _ _ ⟨t,v⟩
  let T := Over.mk t
  let G := RelativePicard.functor c
  let M : classes c T := v
  obtain ⟨P,sm,⟨w⟩⟩ := chart K t
  obtain ⟨H,ha,hs,⟨y⟩⟩ := affine_fiber_chart P w
  let L := RelativePicard.pull c y H.value
  obtain ⟨n,β,x,hx⟩ := SignedTuples.realizes c t (M⁻¹ * L)
  have eq : productAt G T M (G.map x.op β) = L := by
    change M * RelativePicard.pull c x β = L
    rw [hx,mul_inv_cancel_left]
  have inc : Set.range (𝟙 (Spec (.of K))) ⊆ (H.locus L).1 := (H.factors (𝟙 T) L).mp
    ⟨y,congr($(G.map_id (op T)) L).symm⟩
  exact cover_by_translation G M H β (fun n => PicardDescent.isGaloisSheaf c _) (samples n) x
    (eq.symm ▸ inc ⟨IsLocalRing.closedPoint K,rfl⟩)
end
end PicardAtlas
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
