import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointTransport
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SchemeFrobenius
import Submission.Lib.PointedAlbanese
import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SpecialFiberEquation
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open PointTransport
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {S P K : Scheme} {r : ℕ} [Fact r.Prime]
variable (i : Spec (.of (ZMod r)) ⟶ S) (J : AbelianScheme S) (T : J.group ⟶ J.group)
/-- The Frobenius correspondence on the full good fiber of the abelian model. -/
def Equation : Prop :=
  let B := baseChange i J
  SchemeFrobenius.map B.group.X ≫ (Over.pullback i).map T.hom.hom =
    (𝟙 B.group.X) ^ r * (SchemeFrobenius.map B.group.X ≫ SchemeFrobenius.map B.group.X)
variable {i J} (v : P ⟶ S) (d : K ⟶ P) (a : K ⟶ Spec (.of (ZMod r)))
    (w : a ≫ i = d ≫ v)
def specialPoint :
    (Over.mk v ⟶ J.group.X) →* (Over.mk a ⟶ (baseChange i J).group.X) :=
  (projectedGroup i a (d ≫ v) w J.group.X).symm.toMonoidHom.comp (pre J.group.X d rfl)
omit [Fact r.Prime] in
theorem specialize_fst (x : Over.mk v ⟶ J.group.X) :
    (specialPoint (J := J) v d a w x).left ≫ pullback.fst J.group.X.hom i = d ≫ x.left :=
  pullback.lift_fst ..
omit [Fact r.Prime] in
theorem specialize_post (x : Over.mk v ⟶ J.group.X) :
    specialPoint v d a w (x ≫ T.hom.hom) =
    specialPoint v d a w x ≫ (Over.pullback i).map T.hom.hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have he : ((Over.pullback i).map T.hom.hom).left ≫ pullback.fst J.group.X.hom i =
        pullback.fst J.group.X.hom i ≫ T.hom.hom.left := pullback.lift_fst ..
    rw [specialize_fst, Over.comp_left, Over.comp_left, Category.assoc, he, ← Category.assoc ((specialPoint (J := J) v d a w) x).left,
      specialize_fst, Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm
variable (f : P ⟶ P) (fv : f ≫ v = v)
variable (fd : d ≫ f = (SchemeFrobenius.map (Over.mk a)).left ≫ d)
include fd in
theorem specialize_frob (x : Over.mk v ⟶ J.group.X) :
    specialPoint (J := J) v d a w (pre _ f fv x) =
      specialPoint v d a w x ≫ SchemeFrobenius.map (baseChange i J).group.X := by
  rw [← SchemeFrobenius.natural]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [specialize_fst, Over.comp_left, Category.assoc, specialize_fst]
    change d ≫ f ≫ x.left = _
    rw [← Category.assoc,fd,Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm
include fd in
/-- The equation after reduction of any integral point, prior to using torsion injectivity. -/
theorem specialize_equation (h : Equation i J T) (x : Over.mk v ⟶ J.group.X) :
    let F := pre J.group.X f fv
    let z := specialPoint (J := J) v d a w
    z (F (F x) * x^r) = z (F x ≫ T.hom.hom) := by
  let B := baseChange i J
  let := B.commutative
  let z := specialPoint (J := J) v d a w
  let u := z x
  have e := congrArg (fun t : B.group.X ⟶ B.group.X ↦ u ≫ t) h
  simp only [comp_mul, comp_pow, Category.comp_id] at e
  dsimp only
  rw [map_mul,map_pow,specialize_frob v d a w f fv fd,specialize_frob v d a w f fv fd,
    specialize_post, specialize_frob v d a w f fv fd, Category.assoc, Category.assoc]
  exact (_root_.mul_comm _ _).trans e.symm
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.SpecialFiberEquation
