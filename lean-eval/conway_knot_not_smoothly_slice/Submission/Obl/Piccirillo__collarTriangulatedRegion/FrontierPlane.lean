-- Adapted from this LOT tree, o061/x0175, Submission/Obl/Piccirillo__fillPolyhedralExterior/FrontierPlane.lean at 080ae90.
import Submission.Lib.PolyhedralBoundary

namespace Submission.Obl.Piccirillo__collarTriangulatedRegion

open Set Metric LeanEval.KnotTheory

/-- If the frontier of a regular closed region in a convex open neighborhood
is contained in a proper affine subspace, it fills that whole section. -/
theorem frontier_fills_plane {E U : Set R3} (hr : closure (interior E) = E)
    (ho : IsOpen U) (hcv : Convex ℝ U) (hx : (U ∩ frontier E).Nonempty)
    (P : AffineSubspace ℝ R3) (hP : P ≠ ⊤) (hsub : U ∩ frontier E ⊆ P) :
    U ∩ (P : Set R3) ⊆ frontier E := by
  obtain ⟨x,hxU,hxE⟩ := hx
  have hcl : IsClosed E := hr ▸ isClosed_closure
  have hxd : x ∈ closure (interior E) := hr.symm ▸ hcl.frontier_subset hxE
  have hxe : x ∈ closure Eᶜ := by rw [closure_compl]; exact hxE.2
  have hcP := P.isClosed_of_finiteDimensional
  have hpnd : IsNowhereDense (P : Set R3) := by
    apply hcP.isNowhereDense_iff.mpr
    apply not_nonempty_iff_eq_empty.mp
    intro h
    exact hP (P.affineSpan_coe.symm.trans (P.convex.interior_nonempty_iff_affineSpan_eq_top.mp h))
  have hdense := (isClosed_isNowhereDense_iff_compl.mp ⟨hcP,hpnd⟩).2
  obtain ⟨a,haP,haU,ha⟩ := hdense.exists_mem_open (ho.inter isOpen_interior)
    (mem_closure_iff.mp hxd U ho hxU)
  obtain ⟨b,hbP,hbU,hb⟩ := hdense.exists_mem_open (ho.inter hcl.isOpen_compl)
    (mem_closure_iff.mp hxe U ho hxU)
  intro y hy
  by_contra hyE
  have hsegment (w : R3) (hw : w ∈ U) (hwP : w ∉ P) :
      segment ℝ y w ⊆ interior E ∪ Eᶜ := by
    intro z hz
    by_cases hze : z ∈ E
    · left
      by_contra hzint
      have hzf : z ∈ frontier E := ⟨subset_closure hze,hzint⟩
      have hzy : z ≠ y := fun e => hyE (e ▸ hzf)
      have hzp := hsub ⟨hcv.segment_subset hy.1 hw hz,hzf⟩
      have hline := convexHull_subset_affineSpan _ ((convexHull_pair (𝕜 := ℝ) y w).symm ▸ hz)
      have hle : line[ℝ,y,z] ≤ P := affineSpan_pair_le_of_mem_of_mem hy.2 hzp
      rw [affineSpan_pair_eq_of_right_mem_of_ne hline hzy] at hle
      exact hwP (hle (right_mem_affineSpan_pair ℝ y w))
    · exact Or.inr hze
  have hconn := IsPreconnected.union y (left_mem_segment ℝ y a) (left_mem_segment ℝ y b)
    (convex_segment y a).isPreconnected (convex_segment y b).isPreconnected
  rcases hconn.subset_or_subset isOpen_interior hcl.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) (union_subset (hsegment a haU haP) (hsegment b hbU hbP))
    with hin | hout
  · exact hb (interior_subset (hin (Or.inr (right_mem_segment ℝ y b))))
  · exact hout (Or.inl (right_mem_segment ℝ y a)) (interior_subset ha)

end Submission.Obl.Piccirillo__collarTriangulatedRegion
