import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AtlasModel
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveSampling
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardAtlas
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PencilDivisorChart
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartGenericFiber
open Submission.Lib.GeometricDivisors Submission.Lib.PointedAlbanese FrameSections HilbertChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A] {C : Over (Spec (.of R))}
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIntegral C.hom] [IsProper C.hom]
    (c : Over.mk (𝟙 _) ⟶ C) (P : PencilCover C.hom) (W : AffineOpen C A) {a : A}
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (hm : W.AvoidsMark c) (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
def HasNonspecialPoints : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [Algebra R k],
    ∃ (n : ℕ) (p : Point R (powers a n) k), W.nonspecialOpen P hu hf p = ⊤
include hm hw in
theorem fiberCharts_of_nonspecial (h : HasNonspecialPoints P W hu hf) :
    PicardAtlas.HasFiberCharts (PicardDescent.relFunctor c) := by
  obtain ⟨d,hd⟩ := exists_pointClass c
  intro k _ _ t
  obtain ⟨t,rfl⟩ := Spec.map_surjective t
  let := t.hom.toAlgebra
  obtain ⟨n,p,hn⟩ := h k
  let D := Reference.fromMark c d hd n
  let H := W.divisorChart P hu hf c D hm hw (PicardDescent.isSheaf c)
  obtain ⟨f,-⟩ := (W.lift_iff P hu hf p).mpr hn
  exact ⟨H,W.divisorChart_smooth P hu hf c D hm hw _,⟨f⟩⟩
attribute [local instance] Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
attribute [local instance] PicardBaseChange.pbIntegral PicardBaseChange.pbProper PicardBaseChange.pbSmooth
attribute [local instance] EtaleChart.Chart.scalars EtaleChart.Chart.finiteType
theorem model_of_initial_points (C : Over base) [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Section C) (P : PencilCover C.hom) (H : EtaleChart.Chart C.hom)
    (hm : H.affineOpen.AvoidsMark c) (hw : Set.range H.affineOpen.j ⊆ (P.l.U : Set C.left))
    (h : HasNonspecialPoints P H.affineOpen H.coord_unramified H.coord_flat) :
    ∃ (J : AbelianScheme base)
      (a : (Over.pullback genericInclusion).obj C ⟶ (baseChange genericInclusion J).group.X),
      pullSection genericInclusion c ≫ a = η[_] ∧ Function.Surjective (value (baseChange genericInclusion J) a) ∧
      ∀ D ∈ relations (baseChange genericInclusion J) a, IsPrincipal D :=
  model_of_atlas C c (PicardAtlas.covers c (CurveSampling.at_five C c)
    (fiberCharts_of_nonspecial c P H.affineOpen H.coord_unramified H.coord_flat hm hw h))
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
