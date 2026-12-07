import Mathlib
import Submission.Lib.AbelianHomExtension
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
universe u
/-- A smooth scheme over a field is reduced. -/
theorem reduced_of_smooth_field {K : Type u} [Field K] {D : Scheme.{u}}
    (s : D ⟶ Spec (.of K)) [Smooth s] : AlgebraicGeometry.IsReduced D :=
  Submission.Lib.AbelianHomExtension.reduced_smooth_over_domain K s
/-- Descent along an effective epimorphism tested on schemes over the base. -/
theorem desc_of_kernel_pairs {S : Scheme.{u}} {V A D : Over S}
    (p : V ⟶ A) [EffectiveEpi p.left] (q : V ⟶ D)
    (h : ∀ (W : Over S) (x y : W ⟶ V), x ≫ p = y ≫ p → x ≫ q = y ≫ q) :
    ∃ f : A ⟶ D, p ≫ f = q := by
  have hc {Z : Scheme.{u}} (x y : Z ⟶ V.left) (e : x ≫ p.left = y ≫ p.left) :
      x ≫ q.left = y ≫ q.left := by
    let W := Over.mk (x ≫ V.hom)
    let a : W ⟶ V := Over.homMk x
    let b : W ⟶ V := Over.homMk y (by
      change y ≫ V.hom = x ≫ V.hom
      rw [← p.w, ← Category.assoc, ← e, Category.assoc])
    exact congrArg Over.Hom.left (h W a b (Over.OverMorphism.ext e))
  let f := EffectiveEpi.desc p.left q.left hc
  have hf : p.left ≫ f = q.left := EffectiveEpi.fac ..
  exact ⟨Over.homMk f (by rw [← cancel_epi p.left, ← Category.assoc, hf, q.w, p.w]),
    Over.OverMorphism.ext hf⟩
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
