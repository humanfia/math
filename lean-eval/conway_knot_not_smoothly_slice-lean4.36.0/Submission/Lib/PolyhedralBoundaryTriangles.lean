-- Adapted from: here:o061
import Submission.Lib.PolyhedralBoundary

/-! The frontier of a regular closed region with a finite boundary mesh is covered by its triangles. -/

open Set Metric Geometry LeanEval.KnotTheory
namespace Submission.Lib.PolyhedralBoundaryTriangles

/-- An open set in three-space contains a point outside any finite family of planes spanned by
at most three points. -/
private theorem avoid_planes {ι : Type*} [Finite ι] (s : ι → Finset R3)
    (hs : ∀ i, (s i).card ≤ 3) {V : Set R3} (ho : IsOpen V) (hne : V.Nonempty) :
    ∃ y ∈ V, ∀ i, y ∉ affineSpan ℝ (s i : Set R3) := by
  let P (i : ι) := affineSpan ℝ (s i : Set R3)
  have hproper (i) : P i ≠ ⊤ := by
    have hc : (s i : Set R3).encard ≤ Module.finrank ℝ R3 := by
      rw [encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by simpa [R3] using hs i : (s i).card ≤ Module.finrank ℝ R3)
    simpa [P] using affineSpan_image_ne_top_of_encard_le_finrank ℝ hc (id : R3 → R3)
  have hd (i) : IsNowhereDense (P i : Set R3) := by
    apply (P i).isClosed_of_finiteDimensional.isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro h
    exact hproper i ((P i).affineSpan_coe.symm.trans ((P i).convex.interior_nonempty_iff_affineSpan_eq_top.mp h))
  have hC := isClosed_iUnion_of_finite fun i => (P i).isClosed_of_finiteDimensional
  have hdense := (isClosed_isNowhereDense_iff_compl.mp ⟨hC, IsNowhereDense.iUnion hd⟩).2
  obtain ⟨q, hav, hq⟩ := hdense.exists_mem_open ho hne
  exact ⟨q, hq, fun i h => hav (mem_iUnion.mpr ⟨i,h⟩)⟩

private theorem segment_meets_boundary {E : Set R3} (hc : IsClosed E) {p q : R3}
    (hp : p ∈ interior E) (hq : q ∉ E) : ∃ z ∈ segment ℝ p q, z ∈ frontier E := by
  by_contra! h
  have hcover : segment ℝ p q ⊆ interior E ∪ Eᶜ := by
    intro z hz
    by_cases he : z ∈ E
    · exact Or.inl (by_contra fun hi => h z hz ⟨subset_closure he,hi⟩)
    · exact Or.inr he
  rcases (convex_segment p q).isPreconnected.subset_or_subset isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover with hi | he
  · exact hq (interior_subset (hi (right_mem_segment ℝ p q)))
  · exact he (left_mem_segment ℝ p q) (interior_subset hp)

private theorem frontier_face_card_le {E : Set R3} (hc : IsClosed E) (B : SimplicialComplex ℝ R3)
    (hB : B.space = frontier E) {s : Finset R3} (hs : s ∈ B.faces) : s.card ≤ 3 := by
  have hi := B.indep hs
  have hle := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have h4 : s.card ≤ 4 := by simpa [R3] using hle
  by_contra! hh
  have heq : Fintype.card s = Module.finrank ℝ R3 + 1 := by simp [R3]; omega
  have htop := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr heq
  rw [Subtype.range_coe] at htop
  have hd := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr htop
  have hsub := interior_mono (hB ▸ B.convexHull_subset_space hs)
  exact hd.not_subset_empty (hsub.trans_eq (interior_frontier hc))

/-- A generic segment joining the two sides misses all lower-dimensional faces. -/
theorem frontier_covered_by_triangles {E : Set R3} (hr : closure (interior E) = E)
    (B : SimplicialComplex ℝ R3) (hfin : B.faces.Finite) (hB : B.space = frontier E) :
    ∀ x ∈ frontier E, ∃ s ∈ B.faces, s.card = 3 ∧ x ∈ convexHull ℝ (s : Set R3) := by
  classical
  let triangles : Set (Finset R3) := {s ∈ B.faces | s.card = 3}
  let low : Set (Finset R3) := {s ∈ B.faces | s.card ≤ 2}
  let trianglesCarrier := ⋃ s ∈ triangles, convexHull ℝ (s : Set R3)
  have hT : triangles.Finite := hfin.subset fun _ h => h.1
  have hcT : IsClosed trianglesCarrier :=
    hT.isClosed_biUnion fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  let := (hfin.subset (fun _ h => h.1 : low ⊆ B.faces)).to_subtype
  have hc : IsClosed E := hr ▸ isClosed_closure
  intro x hx
  suffices h : x ∈ trianglesCarrier by
    obtain ⟨s,hs,hm⟩ := mem_iUnion₂.mp h
    exact ⟨s,hs.1,hs.2,hm⟩
  by_contra hn
  obtain ⟨r,hrpos,hrball⟩ := isOpen_iff.mp hcT.isOpen_compl x hn
  have hxcl : x ∈ closure (interior E) := hr.symm ▸ hc.frontier_subset hx
  obtain ⟨p,hp,hpball⟩ := Metric.mem_closure_iff.mp hxcl r hrpos
  have hxout : x ∈ closure Eᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨q₀,hq₀,hball₀⟩ := Metric.mem_closure_iff.mp hxout r hrpos
  obtain ⟨q,hq,havoid⟩ := avoid_planes (fun t : low => insert p t.val)
    (fun t => (Finset.card_insert_le p t.val).trans (Nat.add_le_add_right t.2.2 1))
    (V := ball x r ∩ Eᶜ) (isOpen_ball.inter hc.isOpen_compl) ⟨q₀, (dist_comm x q₀ ▸ hball₀ : dist q₀ x < r), hq₀⟩
  obtain ⟨z,hz,hzb⟩ := segment_meets_boundary hc hp hq.2
  have hpB : p ∈ ball x r := (dist_comm x p ▸ hpball : dist p x < r)
  have hzball : z ∈ ball x r := (convex_ball x r).segment_subset hpB hq.1 hz
  have hm : z ∈ B.space := hB.symm ▸ hzb
  obtain ⟨s,hs,hzs⟩ := SimplicialComplex.mem_space_iff.mp hm
  by_cases heq : s.card = 3
  · exact hrball hzball (mem_iUnion₂.mpr ⟨s,⟨hs,heq⟩,hzs⟩)
  have hle := frontier_face_card_le hc B hB hs
  let t : low := ⟨s,hs,by omega⟩
  let A := affineSpan ℝ ((insert p s : Finset R3) : Set R3)
  have hpA : p ∈ A := subset_affineSpan _ _ (Finset.mem_insert_self p s)
  have hzA : z ∈ A := affineSpan_mono ℝ (show (s : Set R3) ⊆ (insert p s : Finset R3) from
    fun _ hy => Finset.mem_insert_of_mem hy) (convexHull_subset_affineSpan _ hzs)
  have hzline : z ∈ line[ℝ,p,q] := convexHull_subset_affineSpan _ ((convexHull_pair (𝕜 := ℝ) p q).symm ▸ hz)
  have hne : z ≠ p := fun he => hzb.2 (he ▸ hp)
  apply havoid t
  apply affineSpan_pair_le_of_mem_of_mem hpA hzA
  rw [affineSpan_pair_eq_of_right_mem_of_ne hzline hne]
  exact right_mem_affineSpan_pair _ _ _

/-- Enumerate the boundary triangles, retaining their faces in the original mesh so that
any affine boundary formula transfers to this presentation. -/
theorem frontier_triangle_family {E : Set R3} (hr : closure (interior E) = E)
    (B : SimplicialComplex ℝ R3) (hfin : B.faces.Finite) (hB : B.space = frontier E) :
    ∃ T : Finset (Fin 3 → R3), (∀ t ∈ T, AffineIndependent ℝ t ∧
      ∃ s ∈ B.faces, range t = (s : Set R3)) ∧
      frontier E = ⋃ t ∈ T, convexHull ℝ (range t) := by
  classical
  let triangles : Set (Finset R3) := {s ∈ B.faces | s.card = 3}
  let := (hfin.subset (fun _ h => h.1 : triangles ⊆ B.faces)).fintype
  let v (s : triangles) : Fin 3 → R3 := Subtype.val ∘ (Finset.equivFinOfCardEq s.2.2).symm
  have hv (s : triangles) : range (v s) = (s.val : Set R3) :=
    (EquivLike.range_comp _ _).trans Subtype.range_coe
  let T := Finset.univ.image v
  have hT (t) (ht : t ∈ T) : AffineIndependent ℝ t ∧ ∃ s ∈ B.faces, range t = (s : Set R3) := by
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(affineIndependent_equiv _).mpr (B.indep s.2.1), s.val, s.2.1, hv s⟩
  refine ⟨T, hT, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨s,hs,hcard,hxs⟩ := frontier_covered_by_triangles hr B hfin hB x hx
    let t : triangles := ⟨s,hs,hcard⟩
    exact mem_iUnion₂.mpr ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t), (hv t).symm ▸ hxs⟩
  · refine iUnion₂_subset fun t ht => ?_
    obtain ⟨s,hs,he⟩ := (hT t ht).2
    rw [he, ← hB]
    exact B.convexHull_subset_space hs

/-- Express the prescribed boundary values as a family of nondegenerate affine triangles. -/
theorem boundaryMap_triangle_family {P : Set R3} {f : R3 → R3}
    (hb : Submission.Lib.PolyhedralBoundary.BoundaryMap P f) :
    ∃ T : Finset (Fin 3 → R3), frontier P = ⋃ t ∈ T, convexHull ℝ (range t) ∧
      ∀ t ∈ T, AffineIndependent ℝ t ∧ ∃ A : R3 →ᵃ[ℝ] R3, EqOn f A (convexHull ℝ (range t)) := by
  obtain ⟨_, hr, _, B, hfin, hB, hL⟩ := hb
  obtain ⟨T, hf, hT⟩ := frontier_triangle_family hr B hfin hB
  refine ⟨T, hT, fun t ht => ?_⟩
  obtain ⟨hi, s, hs, hs'⟩ := hf t ht
  exact ⟨hi, hs'.symm ▸ hL s hs⟩

end Submission.Lib.PolyhedralBoundaryTriangles
