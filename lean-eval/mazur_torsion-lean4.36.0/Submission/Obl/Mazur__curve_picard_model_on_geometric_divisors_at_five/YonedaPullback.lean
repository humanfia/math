import Submission.Lib.CurvePicard.Abel
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite MonObj
noncomputable section
universe u
variable {S B : Scheme.{u}} (i : B ⟶ S) (G : Grp (Over S))
set_option backward.isDefEq.respectTransparency false in
def pointsMulEquiv (T : Over B) :
    (T ⟶ ((Over.pullback i).mapGrp.obj G).X) ≃* ((Over.map i).obj T ⟶ G.X) where
  toEquiv := ((Over.mapPullbackAdj i).homEquiv T G.X).symm
  map_mul' a b := by
    apply Over.OverMorphism.ext
    let F := Over.pullback i
    let m := Functor.LaxMonoidal.μ F G.X G.X
    let f := pullback.fst (G.X ⊗ G.X).hom i
    let q (v : T ⟶ F.obj G.X) : (Over.map i).obj T ⟶ G.X :=
      ((Over.mapPullbackAdj i).homEquiv T G.X).symm v
    have h : (lift a b).left ≫ m.left ≫ f = (lift (q a) (q b)).left := by
      apply pullback.hom_ext
      · simp only [Category.assoc, Over.μ_pullback_left_fst_fst, Over.lift_left,
          pullback.lift_fst, m, f, F]
        exact pullback.lift_fst_assoc _ _ _ _
      · simp only [Category.assoc, Over.μ_pullback_left_fst_snd, Over.lift_left,
          pullback.lift_snd, m, f, F]
        exact pullback.lift_snd_assoc _ _ _ _
    have hmap : (F.map μ[G.X]).left ≫ pullback.fst G.X.hom i = f ≫ μ[G.X].left :=
      pullback.lift_fst .. 
    change ((lift a b).left ≫ (m.left ≫ (F.map μ[G.X]).left)) ≫ pullback.fst G.X.hom i =
      (lift (q a) (q b)).left ≫ μ[G.X].left
    simp only [Category.assoc, hmap, ← h]
def yonedaGroupPullbackIso :
    yonedaGrp.obj ((Over.pullback i).mapGrp.obj G) ≅ (Over.map i).op ⋙ yonedaGrp.obj G :=
  NatIso.ofComponents (fun T => (pointsMulEquiv i G T.unop).toGrpIso) fun g => by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Over.OverMorphism.ext
    exact Category.assoc _ _ _
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
