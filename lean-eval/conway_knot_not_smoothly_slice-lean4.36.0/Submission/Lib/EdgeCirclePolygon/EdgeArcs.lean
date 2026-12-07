-- Adapted from: here:o041
import Submission.Lib.PolyhedralPairs

/-! Subdivision of embedded arcs in a finite geometric graph. -/

namespace Submission.Lib.EdgeCirclePolygon

open LeanEval.KnotTheory Geometry Set Function AffineMap
open scoped Topology

variable {E : SimplicialComplex ℝ R3}

/-- A finite edge complex has only finitely many vertices. -/
theorem finite_vertices (hE : E.faces.Finite) : E.vertices.Finite := by
  rw [E.vertices_eq]
  exact hE.biUnion fun s _ => s.finite_toSet

private theorem small_hull {s : Finset R3} (hs : s.card ≤ 1) :
    convexHull ℝ (s : Set R3) = (s : Set R3) :=
  convexHull_eq_self.mpr (Finset.card_le_one_iff_subsingleton.mp hs).convex

/-- Outside the vertices, a point of a geometric graph belongs to only one closed face. -/
theorem unique_face_off_vertices (hdim : ∀ s ∈ E.faces, s.card ≤ 2)
    {x : R3} (hx : x ∉ E.vertices) {s t : Finset R3} (hs : s ∈ E.faces) (ht : t ∈ E.faces)
    (hxs : x ∈ convexHull ℝ (s : Set R3)) (hxt : x ∈ convexHull ℝ (t : Set R3)) : s = t := by
  classical
  have hxi := E.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  rw [← Finset.coe_inter] at hxi
  have hcard : 2 ≤ (s ∩ t).card := by
    by_contra! h
    rw [small_hull (by omega)] at hxi
    exact hx (E.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hxi).1)
      (Finset.singleton_nonempty _))
  have h₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := t))
    ((hdim s hs).trans hcard)
  have h₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s))
    ((hdim t ht).trans hcard)
  exact h₁.symm.trans h₂

/-- A connected subset avoiding every vertex lies in one closed edge. -/
theorem connected_subset_face (hE : E.faces.Finite) (hdim : ∀ s ∈ E.faces, s.card ≤ 2)
    {S : Set R3} (hS : IsConnected S) (hin : S ⊆ E.space) (hoff : Disjoint S E.vertices) :
    ∃ s ∈ E.faces, s.card = 2 ∧ S ⊆ convexHull ℝ (s : Set R3) := by
  classical
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hin hx)
  have hxv := Set.disjoint_left.mp hoff hx
  have hcard := hdim s hs
  have htwo : s.card = 2 := by
    by_contra h
    rw [small_hull (by omega)] at hxs
    exact hxv (E.down_closed hs (Finset.singleton_subset_iff.mpr hxs) (Finset.singleton_nonempty _))
  refine ⟨s, hs, htwo, ?_⟩
  let rest := ⋃ t ∈ E.faces \ {s}, convexHull ℝ (t : Set R3)
  have hclosed : IsClosed rest := hE.sdiff.isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hcover : S ⊆ convexHull ℝ (s : Set R3) ∪ rest := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp (hin hy)
    by_cases he : t = s
    · exact Or.inl (he ▸ hyt)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, ⟨ht, he⟩, hyt⟩)
  intro y hy
  by_contra hn
  obtain ⟨z, hz, hzs, hzr⟩ := isPreconnected_closed_iff.mp hS.isPreconnected
    _ _ (s.finite_toSet.isCompact_convexHull ℝ).isClosed hclosed hcover
    ⟨x, hx, hxs⟩ ⟨y, hy, (hcover hy).resolve_left hn⟩
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzr
  exact ht.2 (unique_face_off_vertices hdim (Set.disjoint_left.mp hoff hz) ht.1 hs hzt hzs)

/-- An affine coordinate measuring progress from one endpoint of a segment to the other. -/
theorem exists_segment_coordinate {p q : R3} (hne : p ≠ q) :
    ∃ L : R3 →ᵃ[ℝ] ℝ, L p = 0 ∧ L q = 1 := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one ℝ (sub_ne_zero.mpr hne.symm)
  refine ⟨d.toAffineMap - AffineMap.const ℝ R3 (d p), sub_self _, ?_⟩
  simpa [map_sub] using hd

/-- An embedded compact interval contained in a straight segment fills the segment
between its endpoint values, even when its parametrization runs backwards. -/
theorem image_interval_in_segment {a b : ℝ} (hab : a ≤ b) {f : ℝ → R3}
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) {p q : R3} (hpq : p ≠ q)
    (hin : MapsTo f (Icc a b) (segment ℝ p q)) :
    f '' Icc a b = segment ℝ (f a) (f b) := by
  obtain ⟨L, hLp, hLq⟩ := exists_segment_coordinate hpq
  let g : ℝ → ℝ := L ∘ f
  let M : ℝ →ᵃ[ℝ] R3 := lineMap p q
  have hrecover : EqOn (M ∘ g) f (Icc a b) := by
    intro t ht
    obtain ⟨u, _, hu⟩ := (segment_eq_image_lineMap ℝ p q ▸ hin ht)
    simp [M, g, ← hu, L.apply_lineMap, hLp, hLq, lineMap_apply_ring]
  have hg : ContinuousOn g (Icc a b) := L.continuous_of_finiteDimensional.comp_continuousOn hf
  have hgi : InjOn g (Icc a b) := by
    intro t ht u hu h
    exact hi ht hu ((hrecover ht).symm.trans ((congrArg M h).trans (hrecover hu)))
  have hseg : g '' Icc a b = segment ℝ (g a) (g b) := by
    rcases hg.strictMonoOn_of_injOn_Icc' hab hgi with hm | hm
    · rw [segment_eq_Icc (hm.monotoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
      exact hg.image_Icc_of_monotoneOn hab hm.monotoneOn
    · rw [segment_symm, segment_eq_Icc (hm.antitoneOn (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)]
      exact hg.image_Icc_of_antitoneOn hab hm.antitoneOn
  calc
    f '' Icc a b = M '' (g '' Icc a b) := by rw [image_image]; exact hrecover.symm.image_eq
    _ = segment ℝ (M (g a)) (M (g b)) := by rw [hseg, image_segment]
    _ = _ := by rw [show M (g a) = f a from hrecover (left_mem_Icc.mpr hab),
                     show M (g b) = f b from hrecover (right_mem_Icc.mpr hab)]

/-- With vertex crossings excluded from the open parameter interval, an embedded
graph arc is exactly the straight segment between its endpoints. -/
theorem image_interval_off_vertices (hE : E.faces.Finite) (hdim : ∀ s ∈ E.faces, s.card ≤ 2)
    {a b : ℝ} (hab : a < b) {f : ℝ → R3} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hin : MapsTo f (Icc a b) E.space)
    (hdis : Disjoint (f '' Ioo a b) E.vertices) :
    f '' Icc a b = segment ℝ (f a) (f b) := by
  have him : IsConnected (f '' Ioo a b) := (isConnected_Ioo hab).image f
    (hf.mono Ioo_subset_Icc_self)
  obtain ⟨s, _, hcard, hs⟩ := connected_subset_face hE hdim him
    ((hin.mono_left Ioo_subset_Icc_self).image_subset) hdis
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hcard
  simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hs
  apply image_interval_in_segment hab.le hf hi hpq
  have hcl := (mapsTo_iff_image_subset.mpr hs).closure_of_continuousOn (by
    rw [closure_Ioo hab.ne]; exact hf)
  simpa only [closure_Ioo hab.ne, segment_eq_image_lineMap,
    (isCompact_Icc.image (lineMap p q (k := ℝ)).continuous_of_finiteDimensional).isClosed.closure_eq] using hcl

/-- Cutting an embedded arc at the preimages of the graph vertices is a finite partition.
On each gap the whole closed arc is precisely the straight segment joining its ends. -/
theorem edge_arc_partition (hE : E.faces.Finite) (hdim : ∀ s ∈ E.faces, s.card ≤ 2)
    {l r : ℝ} (hlr : l ≤ r) {f : ℝ → R3} (hf : ContinuousOn f (Icc l r))
    (hi : InjOn f (Icc l r)) (hin : MapsTo f (Icc l r) E.space) :
    ∃ K : Finset ℝ, l ∈ K ∧ r ∈ K ∧ (K : Set ℝ) ⊆ Icc l r ∧
      ∀ a ∈ K, ∀ b ∈ K, a < b → Disjoint (Ioo a b) (K : Set ℝ) →
        f '' Icc a b = segment ℝ (f a) (f b) := by
  classical
  let V := Icc l r ∩ f ⁻¹' E.vertices
  have hV : V.Finite := (finite_vertices hE).subset (image_subset_iff.mpr inter_subset_right)
    |>.of_finite_image (hi.mono inter_subset_left)
  let K := insert l (insert r hV.toFinset)
  have hK : (K : Set ℝ) ⊆ Icc l r := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact left_mem_Icc.mpr hlr
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact right_mem_Icc.mpr hlr
    exact (hV.mem_toFinset.mp ht).1
  refine ⟨K, Finset.mem_insert_self .., Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
    hK, ?_⟩
  intro a ha b hb hab ho
  have hsub : Icc a b ⊆ Icc l r := Icc_subset_Icc (hK ha).1 (hK hb).2
  have hdis : Disjoint (f '' Ioo a b) E.vertices := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨t, ht, rfl⟩ htv
    exact Set.disjoint_left.mp ho ht
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hV.mem_toFinset.mpr
        ⟨hsub (Ioo_subset_Icc_self ht), htv⟩)))
  exact image_interval_off_vertices hE hdim hab (hf.mono hsub) (hi.mono hsub)
    (hin.mono_left hsub) hdis

end Submission.Lib.EdgeCirclePolygon
