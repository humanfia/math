import Submission.Obl.Mazur__hecke_translate_unramified_stalk.SchemeFrobenius
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.SmoothTangent
import Submission.Lib.PointedAlbanese
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] (hk : ∀ t : k, t ^ p = t)
theorem frobenius_composite_not_smooth {J A : Over (Spec (.of k))} (h : J ⟶ A)
    (j : Over.mk (𝟙 (Spec (.of k))) ⟶ J) (d : ℕ) [SmoothOfRelativeDimension (d+1) A.hom] :
    ¬ Smooth (h ≫ frobeniusOver p hk A).left := by
  intro hs
  let x := j.left (IsLocalRing.closedPoint k)
  let e := (Scheme.stalkClosedPointTo j.left).hom
  obtain ⟨v, _, b, hb⟩ := exists_stalkJet_detecting_target (h ≫ frobeniusOver p hk A).left
    A.hom d x e
  apply hb
  change (v (((h.left ≫ primeFrob p A).stalkMap x) b)).snd = 0
  rw [Scheme.Hom.stalkMap_comp]
  change (v (h.left.stalkMap x ((primeFrob p A).stalkMap (h.left x) b))).snd = 0
  rw [primeFrob_stalk, map_pow, map_pow, TrivSqZeroExt.snd_pow, nsmul_eq_mul, CharP.cast_eq_zero k p,
    zero_mul]
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
