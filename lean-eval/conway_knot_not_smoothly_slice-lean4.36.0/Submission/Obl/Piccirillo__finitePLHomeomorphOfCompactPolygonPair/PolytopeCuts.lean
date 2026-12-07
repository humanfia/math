import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolytopeProjection

open LeanEval.KnotTheory Set Function Geometry
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A bounded convex region specified by finitely many cuts is the hull
of a finite set, also when its affine dimension drops. -/
theorem finite_hull_of_cuts {B : Set R3} (hb : Bornology.IsBounded B) (cv : Convex ℝ B)
    (hc : HasCutPlanes B) : ∃ V : Finset R3, convexHull ℝ (V : Set R3) = B := by
  classical
  obtain ⟨F,hF⟩ := hc
  let T := complex (ofForms F) B
  have hT : T.space = B := space_eq_of_cells hb (hF _ (fun _ h => mem_ofForms h))
  have fin : T.vertices.Finite := T.vertices_eq ▸ (faces_finite _ _).biUnion (fun s _ => s.finite_toSet)
  refine ⟨fin.toFinset,?_⟩
  rw [Set.Finite.coe_toFinset]
  refine subset_antisymm (convexHull_min (hT ▸ T.vertices_subset_space) cv) ?_
  intro x hx
  obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (hT.symm ▸ hx)
  exact convexHull_mono (T.vertices_eq ▸ subset_biUnion_of_mem hs) hxs

theorem cuts_intersection {B C : Set R3} (hb : HasCutPlanes B) (hc : HasCutPlanes C) :
    HasCutPlanes (B ∩ C) := by
  classical
  obtain ⟨F,hF⟩ := hb
  obtain ⟨G,hG⟩ := hc
  exact ⟨F ∪ G,fun A h => (hF A (Finset.union_subset_iff.mp h).1).inter
    (hG A (Finset.union_subset_iff.mp h).2)⟩

private theorem cuts_halfspace (L : R3 →ᵃ[ℝ] ℝ) : HasCutPlanes {x | 0 ≤ L x} :=
  ⟨{L},fun _ h _ hx _ hy => hy L (h (Finset.mem_singleton_self _)) hx⟩

theorem cut_polytope {B : Set R3} (hb : Bornology.IsBounded B) (cv : Convex ℝ B)
    (hc : HasCutPlanes B) (L : R3 →ᵃ[ℝ] ℝ) :
    ∃ V : Finset R3, convexHull ℝ (V : Set R3) = B ∩ {x | 0 ≤ L x} :=
  finite_hull_of_cuts (hb.subset inter_subset_left) (cv.inter ((convex_Ici (0:ℝ)).affine_preimage L))
    (cuts_intersection hc (cuts_halfspace L))

/-- If a convex set stays on one weak side of every cut, one of its points
has all its remaining points in the corresponding closed arrangement cell. -/
theorem common_sign_point (F : Finset (R3 →ᵃ[ℝ] ℝ)) {B : Set R3} (cv : Convex ℝ B)
    (hne : B.Nonempty)
    (hs : ∀ L ∈ F, (∀ x ∈ B, 0 ≤ L x) ∨ (∀ x ∈ B, L x ≤ 0)) :
    ∃ x ∈ B, ∀ y ∈ B, ∀ L ∈ F, 0 ≤ L x → 0 ≤ L y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,by simp⟩
  | @insert L F _ ih =>
    obtain ⟨x,hx,good⟩ := ih (fun A ha => hs A (Finset.mem_insert_of_mem ha))
    by_cases hL : ∀ y ∈ B, 0 ≤ L y
    · refine ⟨x,hx,fun y hy A ha hp => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | hi
      · exact hL _ hy
      · exact good y hy _ hi hp
    · push Not at hL
      obtain ⟨z,hz,hzL⟩ := hL
      let m := midpoint ℝ x z
      have had (A : R3 →ᵃ[ℝ] ℝ) : A m = (A x + A z)/2 := by
        rw [show m = midpoint ℝ x z from rfl, A.map_midpoint,midpoint_eq_smul_add,smul_eq_mul,invOf_eq_inv]
        ring_nf
      refine ⟨m,cv.midpoint_mem hx hz,fun y hy A ha hp => ?_⟩
      rcases hs A ha with hpA | hnA
      · exact hpA y hy
      have ha' := had A
      rcases Finset.mem_insert.mp ha with rfl | hi
      · linarith [hnA x hx]
      · exact good y hy A hi (by linarith [hnA z hz])

/-- The Lipschitz constants on two closed halves of a convex set agree
across their common plane. No interior in the ambient space is required. -/
theorem lipschitz_across_plane {Y : Type*} [PseudoMetricSpace Y]
    {f : R3 → Y} {B : Set R3} (cv : Convex ℝ B) (L : R3 →ᵃ[ℝ] ℝ) {k : NNReal}
    (h₁ : LipschitzOnWith k f (B ∩ {x | L x ≤ 0}))
    (h₂ : LipschitzOnWith k f (B ∩ {x | 0 ≤ L x})) : LipschitzOnWith k f B := by
  have cross {x y : R3} (hx : x ∈ B) (hy : y ∈ B) (hL : L x ≤ 0) (hR : 0 ≤ L y) :
      dist (f x) (f y) ≤ (k:ℝ)*dist x y := by
    have hz : (0:ℝ) ∈ L '' segment ℝ x y := by
      rw [image_segment,segment_eq_Icc (hL.trans hR)]
      exact ⟨hL,hR⟩
    obtain ⟨z,hz,e⟩ := hz
    have hzB := cv.segment_subset hx hy hz
    calc
      dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle ..
      _ ≤ (k:ℝ)*dist x z + (k:ℝ)*dist z y :=
        add_le_add (h₁.dist_le_mul _ ⟨hx,hL⟩ _ ⟨hzB,e.le⟩) (h₂.dist_le_mul _ ⟨hzB,e.ge⟩ _ ⟨hy,hR⟩)
      _ = _ := by rw [← mul_add, dist_add_dist_of_mem_segment hz]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total (L x) 0 with h | h <;> rcases le_total (L y) 0 with j | j
  · exact h₁.dist_le_mul _ ⟨hx,h⟩ _ ⟨hy,j⟩
  · exact cross hx hy h j
  · simpa only [dist_comm y x,dist_comm (f y) (f x)] using cross hy hx j h
  · exact h₂.dist_le_mul _ ⟨hx,h⟩ _ ⟨hy,j⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
