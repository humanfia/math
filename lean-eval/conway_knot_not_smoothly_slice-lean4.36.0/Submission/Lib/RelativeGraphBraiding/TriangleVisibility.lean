-- Adapted from: here:o004
import Mathlib
import ChallengeDeps

namespace Submission.Lib.RelativeGraphBraiding.TriangleVisibility

open Set AffineMap Function

noncomputable section

/-- The slope separating two affine functions on a compact part of an edge can
be chosen uniformly, including when they agree at a clipped endpoint. -/
theorem affine_dominates {S : Set ℝ} (hS : IsCompact S) (u v : ℝ →ᵃ[ℝ] ℝ)
    (hu : ∀ t ∈ S, 0 ≤ u t) (hzero : ∀ t ∈ S, u t = 0 → v t ≤ 0) :
    ∃ k : ℝ, ∀ t ∈ S, v t ≤ k * u t := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hne (f := id) continuousOn_id
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hne (f := id) continuousOn_id
  have endpoint (t : ℝ) (ht : t ∈ S) : ∃ k : ℝ, v t ≤ k * u t := by
    rcases (hu t ht).eq_or_lt with eq | pos
    · exact ⟨0, by simpa using hzero t ht eq.symm⟩
    · exact ⟨v t / u t, (div_mul_cancel₀ _ pos.ne').symm.le⟩
  obtain ⟨k, hk⟩ := endpoint a ha
  obtain ⟨l, hl⟩ := endpoint b hb
  refine ⟨max k l, fun t ht => ?_⟩
  have haa := hk.trans (mul_le_mul_of_nonneg_right (le_max_left k l) (hu a ha))
  have hbb := hl.trans (mul_le_mul_of_nonneg_right (le_max_right k l) (hu b hb))
  have htt : t ∈ segment ℝ a b := (segment_eq_Icc (show a ≤ b from hmin hb)).symm ▸ ⟨hmin ht, hmax ht⟩
  obtain ⟨s,hs,rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ htt
  rw [v.apply_lineMap, u.apply_lineMap, lineMap_apply_ring, lineMap_apply_ring]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr haa),
    mul_nonneg hs.1 (sub_nonneg.mpr hbb)]

/-- A single height works over a finite polygonal obstacle. Each segment
is clipped to the projection region before the separating slope is chosen. -/
theorem dominates_edges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] (a b : ι → E)
    {region : Set E} (closed : IsClosed region) (u v : E →ᵃ[ℝ] ℝ)
    (hu : ∀ p ∈ region, 0 ≤ u p)
    (face : ∀ i p, p ∈ segment ℝ (a i) (b i) → p ∈ region → u p = 0 → v p ≤ 0) :
    ∃ k : ℝ, ∀ i p, p ∈ segment ℝ (a i) (b i) → p ∈ region → 0 < u p → v p < k * u p := by
  classical
  have per (i : ι) : ∃ k : ℝ, ∀ p ∈ segment ℝ (a i) (b i), p ∈ region → v p ≤ k * u p := by
    let e : ℝ →ᵃ[ℝ] E := lineMap (a i) (b i)
    let S := Icc (0:ℝ) 1 ∩ e ⁻¹' region
    have hc : IsCompact S := isCompact_Icc.inter_right (closed.preimage e.continuous_of_finiteDimensional)
    obtain ⟨k,hk⟩ := affine_dominates hc (u.comp e) (v.comp e) (fun t ht => hu _ ht.2)
      (fun t ht he => face i _ (lineMap_mem_segment ℝ _ _ ht.1) ht.2 he)
    refine ⟨k, fun p hp hr => ?_⟩
    obtain ⟨t,ht,rfl⟩ := segment_eq_image_lineMap ℝ (a i) (b i) ▸ hp
    exact hk t ⟨ht,hr⟩
  choose k hk using per
  obtain ⟨H, hH⟩ := (finite_range k).bddAbove
  refine ⟨H+1, fun i p hp hr hpos => (hk i p hp hr).trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (lt_of_le_of_lt (hH (mem_range_self i)) (lt_add_one H)) hpos

/-- Coordinates on segments in the projected base and on rays from the base
to the apex. The coefficients work even on the edges of the triangle. -/
theorem triangle_segments {E : Type*} [AddCommGroup E] [Module ℝ E] {a b c x : E} :
    x ∈ convexHull ℝ ({a,b,c} : Set E) ↔
      ∃ u ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, x = lineMap (lineMap a b u) c t := by
  rw [show ({a,b,c} : Set E) = insert c {a,b} by ext; simp [or_comm, or_left_comm],
    convexHull_insert (insert_nonempty _ _), convexHull_pair, mem_convexJoin]
  constructor
  · rintro ⟨_,rfl,y,hy,hx⟩
    obtain ⟨u, hu, rfl⟩ := segment_eq_image_lineMap ℝ a b ▸ hy
    rw [segment_symm, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact ⟨u,hu,t,ht,rfl⟩
  · rintro ⟨u,hu,t,ht,rfl⟩
    refine ⟨c, rfl, lineMap a b u, lineMap_mem_segment ℝ a b hu, ?_⟩
    rw [segment_symm]
    exact lineMap_mem_segment ℝ _ _ ht

/-- Raise the apex of a triangle until every obstacle segment misses its interior
and both new sides. It suffices that all crossings of its old edge lie below it.
The same threshold works for every greater elevation of the chosen apex. -/
theorem clear_triangle {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Finite ι] (first last : ι → E)
    (project : E →ᵃ[ℝ] V) (height : E →ᵃ[ℝ] ℝ) (a b : E) (q : V)
    (weight base : V →ᵃ[ℝ] ℝ) (wa : weight (project a) = 0)
    (wb : weight (project b) = 0) (wq : weight q = 1)
    (za : base (project a) = height a) (zb : base (project b) = height b)
    (crossings : ∀ i x, x ∈ segment ℝ (first i) (last i) →
      project x ∈ segment ℝ (project a) (project b) → height x ≤ base (project x)) :
    ∃ H : ℝ, ∀ c : E, project c = q → H ≤ height c → ∀ i,
      segment ℝ (first i) (last i) ∩ convexHull ℝ ({a,b,c} : Set E) ⊆ segment ℝ a b := by
  let K := convexHull ℝ ({project a, project b, q} : Set V)
  have fin : ({project a, project b, q} : Set V).Finite := by simp
  have closed : IsClosed (project ⁻¹' K) := (fin.isClosed_convexHull ℝ).preimage
    project.continuous_of_finiteDimensional
  have wt (u t : ℝ) : weight (lineMap (lineMap (project a) (project b) u) q t) = t := by
    rw [weight.apply_lineMap, weight.apply_lineMap, wa, wb, wq]
    simp [lineMap_apply_ring]
  have nonneg (x : V) (hx : x ∈ K) : 0 ≤ weight x := by
    obtain ⟨u,_,t,ht,rfl⟩ := triangle_segments.mp hx
    exact (wt u t).symm ▸ ht.1
  have baseFace (x : V) (hx : x ∈ K) (hz : weight x = 0) :
      x ∈ segment ℝ (project a) (project b) := by
    obtain ⟨u,hu,t,_,rfl⟩ := triangle_segments.mp hx
    rw [wt] at hz
    subst t
    simpa using lineMap_mem_segment ℝ (project a) (project b) hu
  let v := height - base.comp project
  obtain ⟨k,hk⟩ := dominates_edges first last closed (weight.comp project) v
    (fun x hx => nonneg (project x) hx) (fun i x hx hK h0 => sub_nonpos.mpr
      (crossings i x hx (baseFace (project x) hK h0)))
  refine ⟨base q + k, fun c hc hH i x ⟨hx, inner⟩ => ?_⟩
  obtain ⟨u,hu,t,ht,rfl⟩ := triangle_segments.mp inner
  let y := lineMap (lineMap a b u) c t
  have py : project y = lineMap (lineMap (project a) (project b) u) q t := by
    simp only [y, project.apply_lineMap, hc]
  have wy : weight (project y) = t := py ▸ wt u t
  have hK : project y ∈ K := triangle_segments.mpr ⟨u,hu,t,ht,py⟩
  have vy : v y = t * (height c - base q) := by
    change height y - base (project y) = _
    rw [py, base.apply_lineMap, base.apply_lineMap, za, zb]
    simp only [y, height.apply_lineMap, lineMap_apply_ring]
    ring
  rcases ht.1.eq_or_lt with eq | hpos
  · rw [← eq,lineMap_apply_zero]
    exact lineMap_mem_segment ℝ a b hu
  · have wrong : v y < k * weight (project y) := hk i y hx hK (wy.symm ▸ hpos)
    rw [vy,wy] at wrong
    have height_bound : k ≤ height c - base q := by linarith
    exact ((mul_le_mul_of_nonneg_left height_bound ht.1).not_gt
      (by simpa only [mul_comm k t] using wrong)).elim

end
end Submission.Lib.RelativeGraphBraiding.TriangleVisibility
