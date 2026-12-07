import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneInvariance
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Brouwer

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain

/-- The planar invariance of domain used to double the boundary charts. -/
theorem descent_plane_open_image : PlaneOpenImage := by
  letI : BrouwerFixedPoint PlaneSpace :=
    ⟨Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.exists_fixed_point_closedBall 2⟩
  constructor
  intro U hU f cf hi
  classical
  let g (x : PlaneSpace) := if hx : x ∈ U then f ⟨x,hx⟩ else 0
  have hg (x : U) : g x = f x := dif_pos x.property
  have hc : ContinuousOn g U := continuousOn_iff_continuous_restrict.mpr (by
    convert cf using 1
    exact funext hg)
  have hinj : InjOn g U := by
    intro x hx y hy he
    exact congrArg Subtype.val (hi ((hg ⟨x,hx⟩).symm.trans (he.trans (hg ⟨y,hy⟩))))
  have himage : g '' U = range f := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,(hg ⟨y,hy⟩).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y.val,y.property,hg y⟩
  rw [← himage]
  exact invariance_of_domain_open_map g U hU hc hinj

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
