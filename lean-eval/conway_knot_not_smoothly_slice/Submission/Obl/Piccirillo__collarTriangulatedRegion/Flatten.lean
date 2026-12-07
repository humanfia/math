import Submission.Obl.Piccirillo__collarTriangulatedRegion.PolygonCone
import Submission.Obl.Piccirillo__collarTriangulatedRegion.VertexChart
import Submission.Obl.Piccirillo__collarTriangulatedRegion.VertexLink

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Filter LeanEval.KnotTheory Geometry
open scoped Topology

/-- An incident triangle cycle in the positive-height subdivision supplies the polygonal disk. -/
theorem frontier_planeGerm
    (E : Set R3) (B : SimplicialComplex ℝ R3) (hr : closure (interior E) = E)
    (hsurf : Nonempty (ChartedSpace ModelPlane (frontier E))) (hB : B.faces.Finite)
    (hBE : B.space = frontier E) (x : R3) (hx : x ∈ frontier E) : PlaneGerm (frontier E) x := by
  classical
  let := hsurf.some
  obtain ⟨G,K,hx0,hG,hI,hK,hKE,hv,hpos⟩ :=
    VertexShear.positive_frontier_chart hr B hB hBE x hx
  have hGD : closure (interior (G '' E)) = G '' E := by
    rw [← G.image_interior,← G.image_closure,hr]
  obtain ⟨n,hn,v,hi,hne,hfaces⟩ :=
    boundary_vertex_cycle hGD K hK hKE 0 hv
  have hz (i) : 0 < v i 2 := hpos _ (hfaces i) (by simp) _ (by simp) (hne i)
  obtain ⟨p,_,ha,hc,hnon,r,hrpos,hrcone⟩ := polygon_of_triangle_cycle K hn v hi hz hfaces
  let J : Moise.PolygonalCircle := ⟨n,hn,p,ha,hc,hnon⟩
  have hKS : K.space = G '' frontier E := hKE.trans (G.image_frontier E).symm
  have h0 : (0:R3) ∈ K.space := hKS.symm ▸ ⟨x,hx,hx0⟩
  obtain ⟨k,hk,hk0,hcone⟩ := disk_of_polygon_cone J h0 hrpos hrcone
  apply planeGerm_of_model_disk (k.trans G.symm) (hk.trans (AffineCharts.symm ⟨hG,hI⟩))
  · change G.symm (k 0) = x
    rw [hk0,← hx0,G.symm_apply_apply]
  · filter_upwards [hcone] with u hu
    obtain ⟨y,hy,he⟩ := (hKS ▸ hu : k (u,0) ∈ G '' frontier E)
    change G.symm (k (u,0)) ∈ frontier E
    rwa [← he,G.symm_apply_apply]

end Submission.Obl.Piccirillo__collarTriangulatedRegion
