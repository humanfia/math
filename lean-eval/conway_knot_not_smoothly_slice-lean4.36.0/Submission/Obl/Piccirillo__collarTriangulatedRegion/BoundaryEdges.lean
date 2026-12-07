-- Adapted from this LOT tree, o061/x0175, Submission/Obl/Piccirillo__fillPolyhedralExterior/BoundaryEdges.lean at 080ae90.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.FrontierPlane
import Submission.Lib.PolyhedralBoundaryTriangles

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Filter Metric Geometry LeanEval.KnotTheory
open scoped Topology

/-- At the midpoint of an edge, the simplices meeting that point are exactly
the cofaces of the edge. -/
private theorem edge_subset_of_midpoint (B : SimplicialComplex ℝ R3) {p q : R3}
    (hpq : p ≠ q) (he : {p,q} ∈ B.faces) {s : Finset R3} (hs : s ∈ B.faces)
    (hm : midpoint ℝ p q ∈ convexHull ℝ (s : Set R3)) : p ∈ s ∧ q ∈ s := by
  classical
  have hm' : midpoint ℝ p q ∈ convexHull ℝ (({p,q} : Finset R3) : Set R3) := by
    simpa using midpoint_mem_segment (𝕜 := ℝ) p q
  have h := B.inter_subset_convexHull he hs ⟨hm',hm⟩
  constructor
  · by_contra hn
    have hsub : (({p,q} : Finset R3) : Set R3) ∩ (s : Set R3) ⊆ {q} := by
      rintro x ⟨hx,hsx⟩
      rcases Finset.mem_insert.mp hx with rfl | hq
      · exact (hn hsx).elim
      · exact Finset.mem_singleton.mp hq
    exact hpq ((midpoint_eq_right_iff ℝ).mp (by simpa using (convexHull_mono hsub h)))
  · by_contra hn
    have hsub : (({p,q} : Finset R3) : Set R3) ∩ (s : Set R3) ⊆ {p} := by
      rintro x ⟨hx,hsx⟩
      rcases Finset.mem_insert.mp hx with h | hq
      · exact h
      · obtain rfl := Finset.mem_singleton.mp hq
        exact (hn hsx).elim
    exact hpq ((midpoint_eq_left_iff ℝ).mp (by simpa using (convexHull_mono hsub h)))

theorem triangle_third_vertex {s : Finset R3} (hc : s.card = 3) {p q : R3}
    (hne : p ≠ q) (hp : p ∈ s) (hq : q ∈ s) :
    ∃ r : R3, r ≠ p ∧ r ≠ q ∧ s = {p,q,r} := by
  classical
  obtain ⟨r,hrs,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset R3).card < s.card by simp [hc,hne])
  have hpr : p ≠ r := fun h => hr (h ▸ Finset.mem_insert_self p {q})
  have hqr : q ≠ r := fun h => hr (h ▸ (by simp : q ∈ ({p,q} : Finset R3)))
  refine ⟨r,hpr.symm,hqr.symm,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · simpa [Finset.insert_subset_iff] using And.intro hp (And.intro hq hrs)
  · simp [hc,hne,hpr,hqr]

/-- Near a point on the edge opposite r, a single triangle misses points
of its affine plane on the other side of the edge. -/
private theorem plane_point_outside_triangle {p q r : R3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hi : AffineIndependent ℝ ((↑) : ({p,q,r} : Finset R3) → R3))
    {U : Set R3} (hU : U ∈ 𝓝 (midpoint ℝ p q)) :
    ∃ y ∈ U, y ∈ affineSpan ℝ (({p,q,r} : Finset R3) : Set R3) ∧
      y ∉ convexHull ℝ (({p,q,r} : Finset R3) : Set R3) := by
  classical
  let s : Finset R3 := {p,q,r}
  obtain ⟨T,hT,hind,hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis T ℝ R3 := ⟨Subtype.val,hind, by rwa [Subtype.range_coe]⟩
  have hp : p ∈ s := by simp [s]
  have hq : q ∈ s := by simp [s]
  have hr : r ∈ s := by simp [s]
  let L := b.coord ⟨r,hT hr⟩
  have hLp : L p = 0 := b.coord_apply_ne (i := ⟨r,hT hr⟩) (j := ⟨p,hT hp⟩) (fun e => hpr (congrArg Subtype.val e).symm)
  have hLq : L q = 0 := b.coord_apply_ne (i := ⟨r,hT hr⟩) (j := ⟨q,hT hq⟩) (fun e => hqr (congrArg Subtype.val e).symm)
  have hLr : L r = 1 := b.coord_apply_eq _
  have hL : convexHull ℝ (s : Set R3) ⊆ L ⁻¹' Ici (0 : ℝ) := by
    apply convexHull_min _ ((convex_Ici (𝕜 := ℝ) 0).affine_preimage L)
    intro x hx
    simp only [s,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hLp,hLq,hLr]
  let m := midpoint ℝ p q
  let l : ℝ →ᵃ[ℝ] R3 := AffineMap.lineMap m r
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), l t ∈ U :=
    l.continuous_of_finiteDimensional.continuousAt.tendsto (by simpa [l,m] using hU)
  obtain ⟨t,ht,htU⟩ := hnear.exists_lt
  have hPm : m ∈ affineSpan ℝ (s : Set R3) := (affineSpan ℝ (s : Set R3)).convex.segment_subset
    (subset_affineSpan ℝ _ hp) (subset_affineSpan ℝ _ hq) (midpoint_mem_segment ..)
  refine ⟨l t,htU,AffineMap.lineMap_mem t hPm (subset_affineSpan ℝ _ hr),fun hy => ?_⟩
  have hLy := hL hy
  change 0 ≤ L (AffineMap.lineMap m r t) at hLy
  have hLm : L m = 0 := by rw [show m = midpoint ℝ p q from rfl,L.map_midpoint,hLp,hLq,midpoint_self]
  rw [L.apply_lineMap,hLm,hLr,AffineMap.lineMap_apply_module] at hLy
  exact ht.not_ge (by simpa using hLy)

/-- Every edge of a boundary triangle has a second incident triangle. Only
regular closedness and the finite geometric frontier mesh are needed. -/
theorem second_boundary_triangle {E : Set R3} (hr : closure (interior E) = E)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hS : B.space = frontier E)
    {p q r : R3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hf : {p,q,r} ∈ B.faces) :
    ∃ z : R3, z ≠ p ∧ z ≠ q ∧ z ≠ r ∧ {p,q,z} ∈ B.faces := by
  classical
  let m := midpoint ℝ p q
  let s : Finset R3 := {p,q,r}
  let P := affineSpan ℝ (s : Set R3)
  have hedge : ({p,q} : Finset R3) ∈ B.faces := B.down_closed hf (by simp) (by simp)
  have hme : m ∈ convexHull ℝ (({p,q} : Finset R3) : Set R3) := by
    simpa [m] using midpoint_mem_segment (𝕜 := ℝ) p q
  have hm : m ∈ frontier E := hS ▸ B.convexHull_subset_space hedge hme
  let T : Set (Finset R3) := {t ∈ B.faces | t.card = 3 ∧ m ∉ convexHull ℝ (t : Set R3)}
  let C := ⋃ t ∈ T, convexHull ℝ (t : Set R3)
  have hcC : IsClosed C := (hB.subset (fun _ h => h.1 : T ⊆ B.faces)).isClosed_biUnion
    fun t _ => t.finite_toSet.isClosed_convexHull ℝ
  have hmC : m ∉ C := by rintro h; obtain ⟨t,ht,hmt⟩ := mem_iUnion₂.mp h; exact ht.2.2 hmt
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hcC.isOpen_compl m hmC
  by_contra hnone
  have hsL : ball m ε ∩ frontier E ⊆ convexHull ℝ (s : Set R3) := by
    rintro x ⟨hx,hxf⟩
    obtain ⟨t,ht,hcard,hxt⟩ := Submission.Lib.PolyhedralBoundaryTriangles.frontier_covered_by_triangles hr B hB hS x hxf
    have hmt : m ∈ convexHull ℝ (t : Set R3) := by
      by_contra h
      exact he hx (mem_iUnion₂.mpr ⟨t,⟨ht,hcard,h⟩,hxt⟩)
    obtain ⟨hp,hq⟩ := edge_subset_of_midpoint B hpq hedge ht hmt
    obtain ⟨z,hzp,hzq,rfl⟩ := triangle_third_vertex hcard hpq hp hq
    have heq : z = r := by by_contra hzr; exact hnone ⟨z,hzp,hzq,hzr,ht⟩
    subst z
    exact hxt
  have hproper : P ≠ ⊤ := by
    have hc : (s : Set R3).encard ≤ Module.finrank ℝ R3 := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by simp [s,hpq,hpr,hqr,R3] : s.card ≤ Module.finrank ℝ R3)
    simpa [P] using affineSpan_image_ne_top_of_encard_le_finrank ℝ hc (id : R3 → R3)
  have hplane := frontier_fills_plane hr isOpen_ball (convex_ball m ε) ⟨m,mem_ball_self hε,hm⟩ P hproper
    (hsL.trans (convexHull_subset_affineSpan _))
  obtain ⟨w,hw,hwp,hnot⟩ := plane_point_outside_triangle hpq hpr hqr (B.indep hf) (ball_mem_nhds m hε)
  exact hnot (hsL ⟨hw,hplane ⟨hw,hwp⟩⟩)

end Submission.Obl.Piccirillo__collarTriangulatedRegion
