import Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety.CurveModel
import Submission.Lib.RationalCurveConstancy
namespace Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
open AlgebraicGeometry CategoryTheory Limits Polynomial
open scoped Polynomial CategoryTheory.Obj
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- All evaluations of a polynomial line in a proper group coincide, also for
a group whose base is reached through a field-valued point. -/
theorem line_evaluations_equal {k : Type u} [Field k] {S : Scheme.{u}}
    (d : Spec (.of k) ⟶ S) (G : Over S) [GrpObj G] [IsProper G.hom]
    (Q : Over.mk (specMap (C : k →+* k[X]) ≫ d) ⟶ G)
    (v w : Over.mk d ⟶ Over.mk (specMap (C : k →+* k[X]) ≫ d))
    (hv : v.left ≫ specMap C = 𝟙 _) (hw : w.left ≫ specMap C = 𝟙 _) :
    v ≫ Q = w ≫ Q := by
  let T := (Over.pullback d).obj G
  let : GrpObj T := inferInstanceAs (GrpObj ((Over.pullback d).obj G))
  have : IsProper T.hom := inferInstanceAs (IsProper (pullback.snd G.hom d))
  let q : Over.mk (specMap (C : k →+* k[X])) ⟶ T :=
    Over.homMk (pullback.lift Q.left (specMap C) Q.w) (pullback.lift_snd ..)
  obtain ⟨b, hb, -⟩ := Submission.Lib.RationalCurveConstancy.affineLine_constancy k T q
  have h : Q.left = specMap C ≫ b.left ≫ pullback.fst G.hom d := by
    calc
      Q.left = q.left ≫ pullback.fst G.hom d := (pullback.lift_fst ..).symm
      _ = _ := by rw [hb]; rfl_cat
  apply Over.OverMorphism.ext
  change v.left ≫ Q.left = w.left ≫ Q.left
  rw [h, ← Category.assoc v.left, ← Category.assoc w.left, hv, hw]
end
end Submission.Obl.Mazur__principal_divisor_sum_in_abelian_variety
