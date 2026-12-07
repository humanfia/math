import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.RelativeLevel

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh

open Set Function Topology LeanEval.KnotTheory
open Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights
attribute [local instance] finiteVertex decideVertex

variable {Y ι : Type} [TopologicalSpace Y] {q : Y → R3} {S U : Set Y} {P : ι → Set R3}
variable (T : RelativeNeighborhoodMesh q S U P)

/-- Every vertex with positive weight at a point of a marked physical set
lies in that same physical set. Vertices on different sheets are allowed. -/
theorem support_in_side (j : ι) (w : body T.faces) (hy : q (T.chart w).val ∈ P j)
    {v : T.Vertex} (nonzero : w.val v ≠ 0) : T.pos v ∈ P j := by
  obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
  have vs : v ∈ s := by_contra (fun h => nonzero (ws.2 v h))
  have vm : v ∈ T.side j := by_contra (fun h => nonzero (((T.recognizesSide j w).mpr hy).2 v h))
  let z : body T.faces := ⟨point v,mem_iUnion₂.mpr ⟨s,hs,point_mem vs⟩⟩
  have hz := (T.recognizesSide j z).mp (point_mem vm)
  simpa [T.coordinates z,z,evaluate_point] using hz

private theorem evaluate_affine {V : Type*} [Fintype V] (A : R3 →ᵃ[ℝ] R3) (p : V → R3)
    {w : V → ℝ} (hw : w ∈ simplex V) : evaluate (A ∘ p) w = A (evaluate p w) := by
  have coords (x : R3) : A x = A.linear x + A 0 := by simpa using A.map_vadd (0 : R3) x
  rw [evaluate_apply,evaluate_apply,coords (∑ i, w i • p i),map_sum]
  simp only [comp_apply,coords (p _),smul_add,Finset.sum_add_distrib,map_smul,← Finset.sum_smul,hw.2,one_smul]

/-- Replacing physical coordinates by a second chart preserves affine
realization wherever the coordinate change is affine on a marked piece. -/
theorem coordinates_on_piece (j : ι) (χ : R3 → R3) (A : R3 →ᵃ[ℝ] R3) (form : EqOn χ A (P j))
    (w : body T.faces) (inside : q (T.chart w).val ∈ P j) :
    χ (q (T.chart w).val) = evaluate (χ ∘ T.pos) w.val := by
  rw [form inside,T.coordinates,← evaluate_affine _ _ (body_simplex w.property),evaluate_apply,evaluate_apply]
  apply Finset.sum_congr rfl
  intro v _
  by_cases zero : w.val v = 0
  · simp [zero]
  · rw [comp_apply,comp_apply,form (T.support_in_side j w inside zero)]

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.RelativeNeighborhoodMesh
