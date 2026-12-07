import Submission.Lib.PointedAlbanese
import Submission.Lib.CuspVelocity
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.Parameter
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.SmoothTangent
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries MonObj
open Submission.Lib.CuspVelocity
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspTangent
noncomputable section
/-- Pull back a germ when the value of a map at a point is given by an equality. -/
def pullGerm {X Y : Scheme} (f : X ⟶ Y) (x : X) {y : Y} (h : f x = y) :
    Y.presheaf.stalk y →+* X.presheaf.stalk x := h ▸ (f.stalkMap x).hom
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
