import Submission.Obl.Surgery__localizedTetrahedronTori.VertexFlags
import Submission.Obl.Surgery__localizedTetrahedronTori.EdgeReadout

/-! The twelve readouts of the round linked edges in the placed charts.
They are the public circle and sphere meridians of each vertex, composed
with reflection of the first coordinate only at vertex two. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.VertexDirections

open Submission.Lib TetrahedronIntegral
open PhysicalKernels PhysicalNormals PhysicalPageCoordinates PageRadial DrilledPages
open PageHeights SixSpatialEdges LinkedSpines EdgeReadout NormedSpace
open scoped ContDiff

noncomputable section

def center (i : Fin 4) (l : SurgeryVertex.Leaf) : SurgeryVertex.V :=
  if i.val ≤ 1 then
    match l with
    | .mark => 0
    | .peg => WithLp.toLp 2 (1,0)
    | .tunnel => WithLp.toLp 2 (-1,0)
  else
    match l with
    | .mark => SurgeryVertex.MovingCenter.mark
    | .peg => SurgeryVertex.MovingCenter.peg
    | .tunnel => 0

private theorem center_eq (i : Fin 4) (l : SurgeryVertex.Leaf) :
    physical i (index i (VertexFlags.color l)) = coordinates (0,center i l) := by
  fin_cases i <;> cases l <;> ext k <;> fin_cases k <;> rfl

private theorem site_eq (i : Fin 4) (c : PairChoice.LeafColor) :
    site (incidence i c) = index i c := by
  have e := leaf_site (incidence i c)
  rw [incidence,owner_leaf] at e
  exact (by decide : ∀ k : Fin 4, Function.Injective (leaf k)) i e

def reflectPlane (i : Fin 4) (v : SurgeryVertex.Plane) : SurgeryVertex.Plane :=
  WithLp.toLp 2 ![orientation i * v 0,v 1]

def reflectSpace (i : Fin 4) (v : SurgeryVertex.Space) : SurgeryVertex.Space :=
  WithLp.toLp 2 ![orientation i * v 0,v 1,v 2]

private theorem norm_plane (i : Fin 4) (a b : ℝ) :
    ‖pt (orientation i*a) b 0 0‖ = ‖(WithLp.toLp 2 ![a,b] : SurgeryVertex.Plane)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclidean_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  by_cases h : i = 2 <;> simp [orientation,h]

private theorem norm_space (i : Fin 4) (a b c : ℝ) :
    ‖pt (orientation i*a) b c 0‖ = ‖(WithLp.toLp 2 ![a,b,c] : SurgeryVertex.Space)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [euclidean_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  by_cases h : i = 2 <;> simp [orientation,h]

private theorem proj_circle (i : Fin 4) (v : SurgeryVertex.V) :
    plane (normalize (long (orientation i) (keep true (coordinates (0,v))))) =
      reflectPlane i (SurgeryVertex.circle v.fst) := by
  change plane (normalize (pt (orientation i * v.fst.re) v.fst.im 0 0)) = _
  simp only [plane,SurgeryVertex.circle,reflectPlane,NormedSpace.normalize,norm_plane]
  ext j
  fin_cases j <;> simp [pt,PiLp.smul_apply]
  ring

private theorem proj_sphere (i : Fin 4) (v : SurgeryVertex.V) :
    space (normalize (long (orientation i) (keep false (coordinates (0,v))))) =
      reflectSpace i (SurgeryVertex.sphere v) := by
  change space (normalize (pt (orientation i * v.fst.re) v.fst.im v.snd 0)) = _
  simp only [space,SurgeryVertex.sphere,reflectSpace,NormedSpace.normalize,norm_space]
  ext j
  fin_cases j <;> simp [pt,PiLp.smul_apply]
  ring

private theorem readout (i : Fin 4) (l : SurgeryVertex.Leaf) (p : SurgeryVertex.Page) :
    read (incidence i (VertexFlags.color l)) (coordinates p) = normalize (long (orientation i)
      (keep (incidence i (VertexFlags.color l)).1 (coordinates (0,p.2-center i l)))) := by
  let c := VertexFlags.color l
  unfold EdgeReadout.read
  rw [show owner (incidence i c) = i from owner_leaf ..,site_eq,original,center_eq,PageRetraction.normal,← map_sub]
  rfl

theorem circle (i : Fin 4) (l : SurgeryVertex.Leaf) (p : SurgeryVertex.Page)
    (h : (incidence i (VertexFlags.color l)).1 = true) :
    plane (read (incidence i (VertexFlags.color l)) (coordinates p)) =
      reflectPlane i (SurgeryVertex.circle (p.2-center i l).fst) := by
  rw [readout,h,proj_circle]

theorem sphere (i : Fin 4) (l : SurgeryVertex.Leaf) (p : SurgeryVertex.Page)
    (h : (incidence i (VertexFlags.color l)).1 = false) :
    space (read (incidence i (VertexFlags.color l)) (coordinates p)) =
      reflectSpace i (SurgeryVertex.sphere (p.2-center i l)) := by
  rw [readout,h,proj_sphere]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.VertexDirections
