-- Adapted from this LOT tree, o053/x0123 at 01c702b, Submission/Obl/Piccirillo__finitePLOfOrientedLinkPair/MarkedCarrier.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Orientation
import Submission.Lib.ArtinMarkov.Components

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Set LeanEval.KnotTheory
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure

/-- The union of the polygon images in a link. -/
noncomputable def carrier (L : Set PLKnot) : Set R3 := ⋃ P ∈ L, P.image

theorem isCompact_polygon (P : PLKnot) : IsCompact P.image := by
  rw [← range_loop, ← (loop_periodic P).image_Icc zero_lt_one 0]
  exact isCompact_Icc.image (continuous_loop P)

theorem isCompact_carrier {L : Set PLKnot} (hf : L.Finite) : IsCompact (carrier L) :=
  hf.isCompact_biUnion fun P _ => isCompact_polygon P

theorem image_carrier_of_carries {f : R3 → R3} {L M : Set PLKnot} (h : CarriesLink f L M) :
    f '' carrier L = carrier M := by
  have him {P Q : PLKnot} (hc : Carries f (loop P) (loop Q)) : f '' P.image = Q.image := by
    simpa only [range_loop] using Submission.Lib.ArtinMarkov.image_range_of_carries hc
  simp only [carrier, image_iUnion]
  apply Subset.antisymm
  · apply iUnion₂_subset
    intro P hP
    obtain ⟨Q, hQ, hc⟩ := h.1 P hP
    rw [him hc]
    exact subset_iUnion₂_of_subset Q hQ Subset.rfl
  · apply iUnion₂_subset
    intro Q hQ
    obtain ⟨P, hP, hc⟩ := h.2 Q hQ
    rw [← him hc]
    exact subset_iUnion₂_of_subset P hP Subset.rfl

private theorem image_subset_of_component_fixed {L : Set PLKnot} (hL : IsLink L)
    {P : PLKnot} (hP : P ∈ L) {k : R3 → R3} (hc : Continuous k)
    (hk : MapsTo k (carrier L) (carrier L)) {z : R3} (hz : z ∈ P.image) (hf : k z = z) :
    k '' P.image ⊆ P.image := by
  let S := L \ {P}
  have disj : Disjoint P.image (carrier S) := by
    refine disjoint_iUnion_right.mpr fun Q => disjoint_iUnion_right.mpr fun hQ => ?_
    exact hL.2.2 hP hQ.1 (Ne.symm hQ.2)
  have cover : carrier L ⊆ P.image ∪ carrier S := by
    rintro x hx
    obtain ⟨Q, hQ, hmem⟩ := mem_iUnion₂.mp hx
    rcases eq_or_ne Q P with rfl | hn
    · exact Or.inl hmem
    · exact Or.inr (mem_iUnion₂.mpr ⟨Q, ⟨hQ, hn⟩, hmem⟩)
  have hkc := (isCompact_polygon P).image hc
  have conn : IsPreconnected P.image := by
    rw [← range_loop]
    exact (isConnected_range (continuous_loop P)).isPreconnected
  apply ((isPreconnected_iff_subset_of_fully_disjoint_closed hkc.isClosed).mp
    (conn.image k hc.continuousOn) _ _ (isCompact_polygon P).isClosed
    (isCompact_carrier (hL.1.sdiff (t := {P}))).isClosed
    ((hk.mono_left (subset_iUnion₂_of_subset P hP Subset.rfl)).image_subset.trans cover)
    disj).resolve_right
  intro h
  exact disjoint_left.mp disj hz (h ⟨z, hz, hf⟩)

/-- A bijection of the full link carrier fixing one point of a component preserves it
setwise, including when other components link it. -/
theorem component_fixed {L : Set PLKnot} (hL : IsLink L) {P : PLKnot} (hP : P ∈ L)
    (k : R3 ≃ₜ R3) (hk : k '' carrier L = carrier L) {z : R3} (hz : z ∈ P.image)
    (hf : k z = z) : k '' P.image = P.image := by
  refine (image_subset_of_component_fixed hL hP k.continuous (mapsTo_iff_image_subset.mpr hk.le)
    hz hf).antisymm ?_
  have hki : k.symm '' carrier L = carrier L := by
    conv_lhs => rw [← hk]
    exact k.toEquiv.symm_image_image _
  have hfi : k.symm z = z := k.symm_apply_eq.mpr hf.symm
  have hi := image_subset_of_component_fixed hL hP k.symm.continuous
    (mapsTo_iff_image_subset.mpr hki.le) hz hfi
  intro x hx
  exact ⟨k.symm x, hi (mem_image_of_mem _ hx), k.apply_symm_apply x⟩

/-- Three points in traversal order on every polygon. -/
noncomputable def marks (L : Set PLKnot) : Set R3 :=
  ⋃ P ∈ L, (loop P) '' ({0, 1/3, 2/3} : Set ℝ)

theorem finite_marks {L : Set PLKnot} (hL : L.Finite) : (marks L).Finite :=
  hL.biUnion fun P _ => ((finite_singleton _).insert _ |>.insert _).image (loop P)

theorem marks_subset_carrier (L : Set PLKnot) : marks L ⊆ carrier L := by
  intro x hx
  obtain ⟨P, hP, t, _, rfl⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨P, hP, range_loop P ▸ mem_range_self t⟩

/-- The unoriented carrier and finitely many point values determine the entire
oriented matching induced by an ambient homeomorphism. -/
theorem carriesLink_of_marked_carrier {L M : Set PLKnot} (hL : IsLink L)
    (h g : R3 ≃ₜ R3) (hc : CarriesLink h L M) (him : g '' carrier L = carrier M)
    (hm : EqOn g h (marks L)) : CarriesLink g L M := by
  let k := g.trans h.symm
  have hk : k '' carrier L = carrier L := by
    change (h.symm ∘ g) '' carrier L = carrier L
    rw [image_comp, him, ← image_carrier_of_carries hc]
    exact h.toEquiv.symm_image_image _
  have transfer {P Q : PLKnot} (hP : P ∈ L) (hPQ : Carries h (loop P) (loop Q)) :
      Carries g (loop P) (loop Q) := by
    have fixed {t : ℝ} (ht : t ∈ ({0, 1/3, 2/3} : Set ℝ)) :
        g (loop P t) = h (loop P t) := hm (mem_iUnion₂.mpr ⟨P, hP, mem_image_of_mem _ ht⟩)
    have h₀ := fixed (t := 0) (by simp)
    have hz : loop P 0 ∈ P.image := range_loop P ▸ mem_range_self _
    have hkP := component_fixed hL hP k hk hz (h.symm_apply_eq.mpr h₀)
    have himP : g '' P.image = h '' P.image := by
      calc
        _ = h '' (k '' P.image) := by rw [image_image]; simp [k]
        _ = _ := congrArg (image h) hkP
    exact carries_of_three_marks (hL.2.1 P hP) h g hPQ himP (a := 1/3) (b := 2/3)
      (by norm_num) (by norm_num) (by norm_num) h₀ (fixed (by simp)) (fixed (by simp))
  constructor
  · intro P hP
    obtain ⟨Q, hQ, hPQ⟩ := hc.1 P hP
    exact ⟨Q, hQ, transfer hP hPQ⟩
  · intro Q hQ
    obtain ⟨P, hP, hPQ⟩ := hc.2 Q hQ
    exact ⟨P, hP, transfer hP hPQ⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
