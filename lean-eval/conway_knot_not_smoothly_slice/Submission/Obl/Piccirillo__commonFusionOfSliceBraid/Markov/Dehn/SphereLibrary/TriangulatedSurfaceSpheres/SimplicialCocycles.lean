-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/SimplicialCocycles.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.CoverCocycles

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights

variable {V : Type} [Fintype V] [DecidableEq V] (C : Finset (Finset V))

/-- The open barycentric star of a vertex. -/
def vertexStar (i : V) : Set (body C) := {w | 0 < w.val i}

omit [DecidableEq V] in
theorem vertexStar_open (i : V) : IsOpen (vertexStar C i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem vertexStar_preconnected (i : V) : IsPreconnected (vertexStar C i) := by
  classical
  let S : Set (V → ℝ) := {w ∈ body C | 0 < w i}
  have eq : Subtype.val '' vertexStar C i = S := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,hv⟩
    · rintro ⟨hw,hi⟩
      exact ⟨⟨w,hw⟩,hi,rfl⟩
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [eq]
  rcases S.eq_empty_or_nonempty with empty | ne
  · rw [empty]
    exact isPreconnected_empty
  · have cv : StarConvex ℝ (point i) S := by
      intro w hw a b ha hb hab
      obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp hw.1
      have hi : i ∈ s := by_contra (fun hn => hw.2.ne' (ws.2 i hn))
      refine ⟨mem_iUnion₂.mpr ⟨s,hs,convex_face s (point_mem hi) ws ha hb hab⟩,?_⟩
      change 0 < a * point i i + b * w i
      rw [show point i i = 1 by simp [point],mul_one]
      obtain rfl | bp := hb.eq_or_lt
      · linarith [zero_mul (w i)]
      · exact add_pos_of_nonneg_of_pos ha (mul_pos bp hw.2)
    exact (cv.isPathConnected (cv.mem ne)).isConnected.isPreconnected

/-- Every binary simplicial one-cocycle on a realization whose double covers
have sections is a difference of vertex labels, including all boundary edges. -/
theorem simplex_cocycle_is_difference {X : Type} [TopologicalSpace X] (e : body C ≃ₜ X)
    (split : DoubleCoverSections X) (a : V → V → ZMod 2)
    (tri : ∀ s ∈ C, ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, a i j + a j k = a i k) :
    ∃ b : V → ZMod 2, ∀ s ∈ C, ∀ i ∈ s, ∀ j ∈ s, b i + a i j = b j := by
  classical
  let U (i : V) := e '' vertexStar C i
  have atMember {x : X} {i : V} (hx : x ∈ U i) : 0 < (e.symm x).val i := by
    obtain ⟨w,hw,rfl⟩ := hx
    simpa only [e.symm_apply_apply] using (show 0 < w.val i from hw)
  have hlift {x : X} {s : Finset V} (ws : (e.symm x).val ∈ face s) {i : V} (hx : x ∈ U i) : i ∈ s :=
    by_contra fun hn => (atMember hx).ne' (ws.2 i hn)
  have cover (x : X) : ∃ i, x ∈ U i := by
    let w := e.symm x
    obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp w.property
    have pos : 0 < ∑ i, w.val i := ws.1.2.symm ▸ zero_lt_one
    obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => ws.1.1 i)).mp pos
    exact ⟨i,w,hi,e.apply_symm_apply x⟩
  obtain ⟨b,hb⟩ := cover_cocycle_is_difference split U
    (fun i => e.isOpenMap _ (vertexStar_open C i))
    (fun i => (vertexStar_preconnected C i).image e e.continuous.continuousOn) cover a
    (fun i ⟨x,hx⟩ => by
      obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp (e.symm x).property
      have hi := hlift ws hx
      simpa using tri s hs i hi i hi i hi)
    (fun i j k ⟨x,⟨hi,hj⟩,hk⟩ => by
      obtain ⟨s,hs,ws⟩ := mem_iUnion₂.mp (e.symm x).property
      exact tri s hs i (hlift ws hi) j (hlift ws hj) k (hlift ws hk))
  refine ⟨b,fun s hs i hi j hj => hb i j ?_⟩
  let w := (1/2:ℝ) • point i + (1/2:ℝ) • point j
  have ws : w ∈ face s := convex_face s (point_mem hi) (point_mem hj) (by norm_num) (by norm_num) (by norm_num)
  let W : body C := ⟨w,mem_iUnion₂.mpr ⟨s,hs,ws⟩⟩
  have pos {k} (hk : k = i ∨ k = j) : 0 < w k := by
    rcases hk with h | h <;> rw [h] <;> by_cases eq : i = j <;> norm_num [w,point,eq,eq_comm]
  exact ⟨e W,⟨W,pos (Or.inl rfl),rfl⟩,W,pos (Or.inr rfl),rfl⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.MarkedWeights
