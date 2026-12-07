-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SurfaceStars.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.SurfaceEdges

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Metric LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres

/-- Punctured coordinate disks form a neighborhood basis at every surface point. -/
theorem punctured_surface_patch [PlaneFacts] {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {U : Set X} (ou : IsOpen U) {p : X} (pu : p ∈ U) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ IsPreconnected (W \ {p}) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let h := chartAt E p
  have ps : p ∈ h.source := mem_chart_source _ _
  let O := h '' (U ∩ h.source)
  have op : IsOpen O := h.isOpen_image_of_subset_source (ou.inter h.open_source) inter_subset_right
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op (h p) (mem_image_of_mem _ ⟨pu,ps⟩)
  let B := ball (h p) r
  have tgt : B ⊆ h.target := fun x hx => by
    obtain ⟨w,hw,e⟩ := sub hx
    exact e ▸ h.map_source hw.2
  let W := h.symm '' B
  have punct : h.symm '' (B \ {h p}) = W \ {p} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,ne⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hy,fun e => ne ((h.right_inv (tgt hy)).symm.trans (congrArg h e))⟩
    · rintro ⟨⟨y,hy,rfl⟩,ne⟩
      exact ⟨y,⟨hy,fun e => ne ((congrArg h.symm e).trans (h.left_inv ps))⟩,rfl⟩
  refine ⟨W,h.symm.isOpen_image_of_subset_source isOpen_ball tgt,⟨h p,mem_ball_self hr,h.left_inv ps⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,e⟩ := sub hz
    rw [← e,h.left_inv hw.2]
    exact hw.1
  · rw [← punct]
    exact (PlaneFacts.punctured _ hr).image _
      (h.continuousOn_symm.mono (sdiff_subset.trans tgt))

namespace MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V] {C : Finset (Finset V)}

/-- The triangles incident to a vertex of a surface form a single chain
through edges incident to that vertex. -/
theorem strong_surface_stars [PlaneFacts] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) (body C)]
    (cards : ∀ s ∈ C, s.card = 3) : TriangleFamily.IsStrongVertexStarConnected C := by
  classical
  intro v f g vf vg
  let p : body C := ⟨point v,mem_iUnion₂.mpr ⟨f.val,f.property,point_mem vf⟩⟩
  let U := {z : body C | 0 < z.val v}
  have ou : IsOpen U := isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
  have pu : p ∈ U := show 0 < point v v by simp [point]
  obtain ⟨W,op,pw,sub,pre⟩ := punctured_surface_patch ou pu
  let Z := W \ {p}
  let D (t : TriangleFamily.Face C) : Set Z := {z | z.val.val ∈ face t.val}
  have closed (t : TriangleFamily.Face C) : IsClosed (D t) :=
    (compact_face t.val).isClosed.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have cover : (⋃ t, D t) = univ := eq_univ_of_forall (fun z => by
    obtain ⟨t,ht,wt⟩ := mem_iUnion₂.mp z.val.property
    exact mem_iUnion.mpr ⟨⟨t,ht⟩,wt⟩)
  let : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp pre
  have hits (t : TriangleFamily.Face C) (hv : v ∈ t.val) : (D t).Nonempty := by
    obtain ⟨k,hk,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({v} : Finset V).card < t.val.card by rw [cards _ t.property]; simp)
    obtain ⟨z,zw,zt,pos⟩ := open_meets_face_star t.property hk op pw (point_mem hv)
    have zp : z ≠ p := by rintro rfl; simp [p,point,Finset.notMem_singleton.mp ne] at pos
    exact ⟨⟨z,zw,zp⟩,zt⟩
  have chain := (show IsPreconnected (⋃ t, D t) from cover ▸ isPreconnected_univ).transGen_of_finite_iUnion
    closed f g (hits f vf) (hits g vg)
  apply Relation.TransGen.to_reflTransGen (Relation.TransGen.mono ?_ f g chain)
  rintro i j ⟨z,zi,zj⟩
  have pos : 0 < z.val.val v := sub z.property.1
  have vi : v ∈ i.val := by_contra (fun h => pos.ne' (zi.2 v h))
  have vj : v ∈ j.val := by_contra (fun h => pos.ne' (zj.2 v h))
  have other : ∃ k, k ≠ v ∧ z.val.val k ≠ 0 := by
    by_contra! hn
    have only : z.val.val ∈ face {v} := ⟨zi.1,fun k hk => hn k (by simpa using hk)⟩
    have val := mass_of_face only
    simp [mass] at val
    apply z.property.2
    apply Subtype.ext
    ext k
    by_cases h : k = v
    · simpa [h,p,point] using val
    · simp [hn k h,p,point,h]
  obtain ⟨k,kv,nz⟩ := other
  have ki : k ∈ i.val := by_contra (fun h => nz (zi.2 k h))
  have kj : k ∈ j.val := by_contra (fun h => nz (zj.2 k h))
  exact ⟨{v,k},by simp [Ne.symm kv],by simp,
    Finset.insert_subset vi (Finset.singleton_subset_iff.mpr ki),
    Finset.insert_subset vj (Finset.singleton_subset_iff.mpr kj)⟩

end MarkedWeights
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres
