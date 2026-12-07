-- Adapted from this LOT tree, o154/x0452 at 513ffab, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CoarseCrossings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SeamCrossings

open Set Geometry Filter Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

/-- A two-sided interior point of an embedded interval cannot be an endpoint
of a straight segment containing the interval locally. -/
theorem no_two_sides_in_segment {f : ℝ → R3} (con : Continuous f)
    (inj : InjOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo 0 1) (z : R3) :
    ¬ (∀ᶠ u in 𝓝 t, f u ∈ segment ℝ (f t) z) := by
  intro near
  obtain ⟨a,b,⟨hat,htb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (near.and (Ioo_mem_nhds ht.1 ht.2))
  obtain ⟨u,hau,hut⟩ := exists_between hat
  obtain ⟨v,htv,hvb⟩ := exists_between htb
  have inab : Icc u v ⊆ Ioo a b := fun _ h => ⟨hau.trans_le h.1,h.2.trans_lt hvb⟩
  have in01 : Icc u v ⊆ Icc 0 1 := fun x h => Ioo_subset_Icc_self (sub (inab h)).2
  exact interior_ne_segment_end (p := f t) (q := z) ⟨hut,htv⟩ con.continuousOn (inj.mono in01)
    (fun x hx => (sub (inab hx)).1) rfl

/-- In a finite geometric complex, only the closed faces through a point
can meet sufficiently small neighborhoods of that point. -/
theorem eventually_in_incident_faces {K : Mesh} (fin : K.faces.Finite) (x : R3) :
    ∀ᶠ y in 𝓝 x, ∀ s ∈ K.faces, y ∈ convexHull ℝ (s : Set R3) → x ∈ convexHull ℝ (s : Set R3) := by
  classical
  let B := {s ∈ K.faces | x ∉ convexHull ℝ (s : Set R3)}
  let U := ⋃ s ∈ B, convexHull ℝ (s : Set R3)
  have closed : IsClosed U := (show B.Finite from fin.subset fun _ h => h.1).isClosed_biUnion
    fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have outside : x ∉ U := fun h => by
    obtain ⟨s,hs,hit⟩ := mem_iUnion₂.mp h
    exact hs.2 hit
  filter_upwards [closed.isOpen_compl.mem_nhds outside] with y hy s hs hit
  by_contra miss
  exact hy (mem_iUnion₂.mpr ⟨s,⟨hs,miss⟩,hit⟩)

/-- Every simplex through the regular crossing of an edge contains that edge
as a face. -/
theorem LevelEdge.vertices_of_incident {K : Mesh} {q : R3 → ℝ} {c : ℝ} (e : LevelEdge K q c)
    (aff : AffineOnMesh K q) (reg : ∀ z ∈ K.vertices, q z ≠ c) {s : Finset R3}
    (face : s ∈ K.faces) (hit : e.point ∈ convexHull ℝ (s : Set R3)) :
    e.low ∈ s ∧ e.high ∈ s := by
  classical
  let pair : Finset R3 := {e.low,e.high}
  have hp : e.point ∈ convexHull ℝ (pair : Set R3) := by simpa [pair,convexHull_pair] using e.point_mem
  have h := K.inter_subset_convexHull e.edge face ⟨hp,hit⟩
  change e.point ∈ convexHull ℝ ((pair:Set R3) ∩ s) at h
  rw [← Finset.coe_inter] at h
  have all : pair ∩ s = pair := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [show pair.card = 2 from Finset.card_pair e.different]
    by_contra! small
    have single := Finset.card_le_one_iff_subsingleton.mp (show (pair ∩ s).card ≤ 1 by omega)
    rw [convexHull_eq_self.mpr single.convex] at h
    exact reg _ (vertex_of_face face (Finset.mem_inter.mp h).2) (e.point_height aff)
  have inc := Finset.inter_eq_left.mp all
  exact ⟨inc (by simp [pair]),inc (by simp [pair])⟩

/-- On a side of a seam with a single incident triangle, a regular level lies
near the crossing in a single closed segment with that crossing as endpoint. -/
theorem LevelEdge.one_side_segment {K : Mesh} (fin : K.faces.Finite) {q : R3 → ℝ} {c : ℝ}
    (e : LevelEdge K q c) (aff : AffineOnMesh K q) (reg : ∀ z ∈ K.vertices, q z ≠ c)
    {w : R3} (third : w ∈ thirds K e.low e.high) (unique : (thirds K e.low e.high).Subsingleton) :
    ∃ z : R3, ∀ᶠ y in 𝓝 e.point, y ∈ K.space → q y = c → y ∈ segment ℝ e.point z := by
  classical
  let t : Finset R3 := {e.low,e.high,w}
  have ht : t ∈ K.faces := third.2.2
  obtain ⟨z,hz⟩ := e.section_from_edge aff reg third
  refine ⟨z,?_⟩
  filter_upwards [eventually_in_incident_faces fin e.point] with y near hy level
  obtain ⟨s,hs,ys⟩ := K.mem_space_iff.mp hy
  obtain ⟨low,high⟩ := e.vertices_of_incident aff reg hs (near s hs ys)
  have sub : s ⊆ t := by
    intro a ha
    by_cases l : a = e.low
    · simp [t,l]
    by_cases h : a = e.high
    · simp [t,h]
    have ht' : {e.low,e.high,a} ∈ K.faces := K.down_closed hs (by
      intro b hb
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl <;> assumption) (by simp)
    have aw : a = w := unique ⟨l,h,ht'⟩ third
    simp [t,aw]
  have yt := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr sub) ys
  simp only [t,Finset.coe_insert,Finset.coe_singleton] at yt
  exact hz ▸ (show y ∈ convexHull ℝ ({e.low,e.high,w}:Set R3) ∩ q ⁻¹' {c} from ⟨yt,level⟩)

/-- A regular crosscut cannot arrive at an interior seam time and go back
into the same closed coarse triangle on both sides of that time. -/
theorem coarse_triangle_changes {K : Mesh} (fin : K.faces.Finite) {q : R3 → ℝ} {c : ℝ}
    (e : LevelEdge K q c) (aff : AffineOnMesh K q) (reg : ∀ z ∈ K.vertices, q z ≠ c)
    {w : R3} (third : w ∈ thirds K e.low e.high) (unique : (thirds K e.low e.high).Subsingleton)
    {f : ℝ → R3} (con : Continuous f) (inj : InjOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (atEdge : f t = e.point) (level : ∀ u ∈ Icc (0:ℝ) 1, q (f u) = c) :
    ¬ ∀ᶠ u in 𝓝 t, f u ∈ K.space := by
  obtain ⟨z,near⟩ := e.one_side_segment fin aff reg third unique
  intro same
  apply no_two_sides_in_segment con inj ht z
  rw [← atEdge] at near
  filter_upwards [con.continuousAt.tendsto.eventually near,same,Ioo_mem_nhds ht.1 ht.2] with u hu hU hI
  exact hu hU (level u (Ioo_subset_Icc_self hI))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
