-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamCrossings.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.LevelCrosscuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
  (Mesh thirds vertex_of_face cutPoint triangle_cut_below triangle_cut_above)

def edgeSkeleton (B : Mesh) : Set R3 :=
  {x | ∃ u v : R3, ({u,v} : Finset R3) ∈ B.faces ∧ x ∈ segment ℝ u v}

/-- Every contact of a regular level with the one-skeleton is one of its
finitely many crossing points. This includes all seams of an older mesh
that are unions of edges of the refined mesh. -/
theorem finite_level_skeleton {B : Mesh} {height : R3 → ℝ} {c : ℝ} (fin : B.faces.Finite)
    (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c) :
    (edgeSkeleton B ∩ height ⁻¹' {c}).Finite := by
  have := LevelEdge.finite_edges (height := height) (c := c) fin
  apply (finite_range (LevelEdge.point (B := B) (height := height) (c := c))).subset
  rintro x ⟨⟨u,v,face,seg⟩,hc⟩
  obtain ⟨e,he,_⟩ := LevelEdge.point_on_boundary_edge aff reg face seg hc
  exact ⟨e,he.symm⟩

theorem finite_seam_parameters {B : Mesh} {height : R3 → ℝ} {c : ℝ} (fin : B.faces.Finite)
    (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    {f : ℝ → R3} {I : Set ℝ} (inj : InjOn f I) (level : MapsTo f I (height ⁻¹' {c}))
    {S : Set R3} (sub : S ⊆ edgeSkeleton B) : (I ∩ f ⁻¹' S).Finite := by
  apply Set.Finite.of_finite_image _ (inj.mono inter_subset_left)
  apply (finite_level_skeleton fin aff reg).subset
  rintro _ ⟨t,⟨ht,hs⟩,rfl⟩
  exact ⟨sub hs,level ht⟩

/-- A simple continuous path in a straight segment can visit the segment's
first endpoint only at one of the two ends of its parameter interval. -/
theorem interior_ne_segment_end {f : ℝ → R3} {l r t : ℝ} {p q : R3} (ht : t ∈ Ioo l r)
    (cf : ContinuousOn f (Icc l r)) (inj : InjOn f (Icc l r)) (sub : MapsTo f (Icc l r) (segment ℝ p q)) :
    f t ≠ p := by
  have lr := (ht.1.trans ht.2).le
  have coord : InjOn (fun x : R3 => dist x p) (segment ℝ p q) := by
    by_cases same : p = q
    · subst q
      rw [segment_same]
      exact injOn_singleton (f := fun x : R3 => dist x p) p
    · rw [segment_eq_image_lineMap]
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ eq
      simp only [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ha.1,abs_of_nonneg hb.1] at eq
      exact congrArg (AffineMap.lineMap p q) (mul_right_cancel₀ (dist_ne_zero.mpr same) eq)
  let g (s : ℝ) := dist (f s) p
  have gc : ContinuousOn g (Icc l r) := (continuous_id.dist (continuous_const (y := p))).comp_continuousOn cf
  have gi : InjOn g (Icc l r) := coord.comp inj sub
  intro eq
  have gt : g t = 0 := by simp [g,eq]
  rcases gc.strictMonoOn_of_injOn_Icc' lr gi with inc | dec
  · have h := inc (left_mem_Icc.mpr lr) (Ioo_subset_Icc_self ht) ht.1
    exact (not_lt_of_ge (dist_nonneg : 0 ≤ g l)) (gt ▸ h)
  · have h := dec (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr lr) ht.2
    exact (not_lt_of_ge (dist_nonneg : 0 ≤ g r)) (gt ▸ h)

/-- At a point where a regular level crosses an edge, its portion in each
incident triangle is a segment ending at that point. -/
theorem LevelEdge.section_from_edge {B : Mesh} {height : R3 → ℝ} {c : ℝ}
    (e : LevelEdge B height c) (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    {w : R3} (tri : w ∈ thirds B e.low e.high) :
    ∃ q, convexHull ℝ ({e.low,e.high,w} : Set R3) ∩ height ⁻¹' {c} = segment ℝ e.point q := by
  obtain ⟨L,h⟩ := aff _ tri.2.2
  simp only [Finset.coe_insert,Finset.coe_singleton] at h
  have lo := (h (subset_convexHull ℝ _ (by simp : e.low ∈ ({e.low,e.high,w} : Set R3)))).symm
  have hi := (h (subset_convexHull ℝ _ (by simp : e.high ∈ ({e.low,e.high,w} : Set R3)))).symm
  have hw := (h (subset_convexHull ℝ _ (by simp : w ∈ ({e.low,e.high,w} : Set R3)))).symm
  have low : L e.low < c := lo ▸ e.below
  have high : c < L e.high := hi ▸ e.above
  have eq : convexHull ℝ ({e.low,e.high,w} : Set R3) ∩ height ⁻¹' {c} =
      convexHull ℝ ({e.low,e.high,w} : Set R3) ∩ L ⁻¹' {c} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,(h hx.1).symm.trans hx.2⟩,fun hx => ⟨hx.1,(h hx.1).trans hx.2⟩⟩
  have pt : cutPoint L c e.low e.high = e.point := by simp only [cutPoint,LevelEdge.point,lo,hi]
  rw [eq]
  rcases lt_or_gt_of_ne (reg w (vertex_of_face tri.2.2 (by simp))) with below | above
  · rw [Set.insert_comm e.low e.high,triangle_cut_above high low (hw ▸ below),pt]
    exact ⟨_,rfl⟩
  · rw [triangle_cut_below low high (hw ▸ above),pt]
    exact ⟨_,rfl⟩

/-- No interior point of a regular level crosscut can meet an edge and turn
back into a single incident triangle on both sides of its parameter. -/
theorem LevelEdge.crosses_triangle_side {B : Mesh} {height : R3 → ℝ} {c : ℝ}
    (e : LevelEdge B height c) (aff : AffineOnMesh B height) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    {w : R3} (tri : w ∈ thirds B e.low e.high) {f : ℝ → R3} {l r t : ℝ} (ht : t ∈ Ioo l r)
    (cf : ContinuousOn f (Icc l r)) (inj : InjOn f (Icc l r)) (hit : f t = e.point)
    (lvl : MapsTo f (Icc l r) (height ⁻¹' {c})) :
    ¬MapsTo f (Icc l r) (convexHull ℝ ({e.low,e.high,w} : Set R3)) := by
  obtain ⟨q,eq⟩ := e.section_from_edge aff reg tri
  intro sub
  exact interior_ne_segment_end ht cf inj (eq ▸ sub.inter lvl) hit

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
