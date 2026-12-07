import Submission.Obl.Piccirillo__shearedBandToGrid.MeshWindow
import Submission.Obl.Piccirillo__shearedBandToGrid.EdgeTransport

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Mesh

open Set MeshKnots Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar (reach)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private def leftFace (e : Visit) := toFace (PickupMesh.triangles e.1.2.1)

private def validEdge (ab : Visit × Visit) : Bool :=
  let a := ab.1; let b := ab.2
  decide (a.1.1 < 411 ∧ b.1.1 < 411 ∧ a.1.2.1 < 816 ∧
    a.1.1 ∈ (leftFace a).ids ∧ b.1.1 ∈ (leftFace a).ids)

private theorem traceChecked : (entries.zip (entries.rotate 1)).all validEdge = true := by
  decide +kernel

private theorem inMesh (e : Visit) (h : e.1.2.1 < 816) :
    leftFace e ∈ faces := by
  apply List.mem_append_left
  exact List.mem_map_of_mem (f := toFace ∘ PickupMesh.triangles) (List.mem_range.mpr h)

theorem drawing_image :
    liftChart (chartMap faces (planar ∘ src) (planar ∘ dst)) '' locus torus = locus transported := by
  unfold torus transported lift
  apply transport_edges entries (fun e => placed (planar ∘ PickupMesh.source) e.1.1 (visitHeight false e))
    (fun e => placed (planar ∘ PickupMesh.target) e.1.1 (visitHeight false e))
    (liftChart (chartMap faces (planar ∘ src) (planar ∘ dst)))
  intro ab hab
  obtain ⟨ha,hb,hl,ai,bi⟩ := of_decide_eq_true (List.all_eq_true.mp traceChecked ab hab)
  have h := chart_segment srcProperties.1.regular srcCoherent (inMesh ab.1 hl) ai bi
    (visitHeight false ab.1) (visitHeight false ab.2)
  simpa only [placed,Function.comp_apply,src,dst,extended,ite_eq_left ha,ite_eq_left hb] using h

theorem transport (hp : Simple torus) : reach ∅ (locus torus) = reach ∅ (locus transported) := by
  rw [← drawing_image]
  exact meshReach srcProperties.1.regular dstProperties.1.regular srcCoherent dstCoherent
    srcProperties.2 dstProperties.2 covered hp

end Submission.Obl.Piccirillo__shearedBandToGrid.Mesh
