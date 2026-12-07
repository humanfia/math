import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TupleParameters
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineTuples
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace PowerChart
open AlgebraicGeometry CategoryTheory Limits EtaleChart TupleSpace
universe u
noncomputable section
variable {R : Type u} [CommRing R]
  (C : Over (Spec (.of R))) (n : ℕ)
structure Data where
  W : Over (Spec (.of R))
  D : Over (Spec (.of R))
  i : W ⟶ tuple C n
  q : W ⟶ D
  j : D ⟶ AffineTuples.space R n
  curveOpen : IsOpenImmersion i.left
  parameterOpen : IsOpenImmersion j.left
  finite : IsFinite q.left
  etale : Etale q.left
  surjective : Surjective q.left
  coversBase : Surjective D.hom
def of_chart [IsDomain R] [IsDiscreteValuationRing R] (H : Chart C.hom) : Data C n := by
  let V := Over.mk (H.i ≫ C.hom)
  let E := Over.mk (lineInclusion H.h ≫ EtalePencil.polyBase R)
  let a : V ⟶ C := Over.homMk H.i
  let b : V ⟶ E := Over.homMk H.q H.comm.symm
  let c : E ⟶ AffineTuples.line R := Over.homMk (lineInclusion H.h)
  have hE : Surjective E.hom := TupleParameters.line_surjective H.h H.reduction_ne
  let j := TupleParameters.map c n ≫ (AffineTuples.iso R n).inv
  have hc : IsOpenImmersion c.left := IsOpenImmersion.of_isLocalization H.h
  have : IsOpenImmersion (TupleParameters.map c n).left := TupleParameters.map_property (@IsOpenImmersion) c hc n
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion ((TupleParameters.map c n).left ≫ (AffineTuples.iso R n).inv.left))
  exact ⟨tuple V n,tuple E n,TupleParameters.map a n,TupleParameters.map b n,j,
    TupleParameters.map_property (@IsOpenImmersion) a H.openImmersion n,hj,
    TupleParameters.map_property (@IsFinite) b H.finite n,TupleParameters.map_property (@Etale) b H.etale n,
    TupleParameters.map_property (@Surjective) b H.surjective n,TupleSpace.property E (@Surjective) hE n⟩
variable {C n}
theorem Data.source_surjective (A : Data C n) : Surjective A.W.hom := by
  have := A.surjective
  have := A.coversBase
  rw [← A.q.w]
  infer_instance
theorem Data.source_integral (A : Data C n) [Smooth C.hom] [GeometricallyIntegral C.hom]
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ Spec (.of R)) :
    IsIntegral ((Over.pullback t).obj A.W).left := by
  let F := Over.pullback t
  have := A.source_surjective
  have : Surjective (F.obj A.W).hom := inferInstanceAs (Surjective (pullback.snd A.W.hom t))
  have : Nonempty (F.obj A.W).left := ⟨((F.obj A.W).hom.surjective (IsLocalRing.closedPoint K)).choose⟩
  have := TupleParameters.integral_baseChange t C n
  have : IsOpenImmersion (F.map A.i).left := MorphismProperty.overPullbackMap (P := @IsOpenImmersion) t A.i A.curveOpen
  exact isIntegral_of_isOpenImmersion (F.map A.i).left
end
end PowerChart
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
