-- Adapted from: here:o061
import Submission.Lib.PolyhedralRegions.AffineSelection
import Submission.Lib.PolyhedralRegions.Polytopes
import Submission.Lib.CubicalNeighborhood.Cuts

/-! Extract a finite tetrahedral collar from local, one-sided affine formulas along a boundary. -/

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs Submission.Lib.CubicalNeighborhood
namespace Submission.Lib.PolyhedralRegions

/-- A compact boundary needs only finitely many of the local formulas. -/
private theorem finite_boundary_formulas {E : Set R3} (hc : IsCompact E) {J : R3 → R3}
    (hloc : ∀ x ∈ frontier E, ∃ (V : Set R3) (F : Finset (R3 →ᵃ[ℝ] R3)),
      IsOpen V ∧ x ∈ V ∧ ∀ y ∈ E ∩ V, ∃ L ∈ F, J y = L y) :
    ∃ (V : Set R3) (F : Finset (R3 →ᵃ[ℝ] R3)), IsOpen V ∧ frontier E ⊆ V ∧
        ∀ y ∈ E ∩ V, ∃ L ∈ F, J y = L y := by
  classical
  choose V F hV hxV hf using fun x : frontier E => hloc x x.2
  have hcF := hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset
  obtain ⟨s, hs⟩ := hcF.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hxV ⟨x,hx⟩⟩)
  refine ⟨⋃ i ∈ s, V i, s.biUnion F, isOpen_iUnion (fun i => isOpen_iUnion fun _ => hV i), hs, ?_⟩
  rintro y ⟨hy, hv⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hv
  obtain ⟨L, hL, he⟩ := hf i y ⟨hy, hyi⟩
  exact ⟨L, Finset.mem_biUnion.mpr ⟨i, hi, hL⟩, he⟩

/-- Excising a box neighborhood of the prescribed compact set and of the portion without a local
formula gives a polyhedral collar arbitrarily close to the frontier. -/
theorem collarCover_of_boundary_formulas {E : Set R3} (hc : IsCompact E)
    (hr : closure (interior E) = E) (hcut : HasCutPlanes (frontier E))
    {J : R3 → R3} (hJ : ContinuousOn J E)
    (hloc : ∀ x ∈ frontier E, ∃ (V : Set R3) (F : Finset (R3 →ᵃ[ℝ] R3)),
      IsOpen V ∧ x ∈ V ∧ ∀ y ∈ E ∩ V, ∃ L ∈ F, J y = L y)
    (K : Set R3) (hK : IsCompact K) (hin : K ⊆ interior E) :
    ∃ C : Set R3, C ⊆ E \ K ∧ closure (E \ C) ⊆ interior E ∧ AffineCoverOn J C := by
  obtain ⟨V,F,hV,hFV,hF⟩ := finite_boundary_formulas hc hloc
  have hout : E \ V ⊆ interior E := by
    intro x hx
    by_contra hi
    exact hx.2 (hFV ⟨subset_closure hx.1, hi⟩)
  obtain ⟨c, r, _, hinside, hQ, hcQ, hrQ, _⟩ :=
    exists_boxRegion ((hc.diff hV).union hK) isOpen_interior (union_subset hout hin)
  let Q := boxRegion c r
  obtain ⟨W, _, hW⟩ := boxRegion_cuts c r
  have hfQ : HasCutPlanes (frontier Q) :=
    ⟨W, fun A h x hx y hy => hW x hx y (fun L hl => hy L (h hl))⟩
  have hC : E \ interior Q ⊆ E ∩ V := by
    intro x hx
    exact ⟨hx.1, by_contra fun hn => hx.2 (hinside (Or.inl ⟨hx.1, hn⟩))⟩
  refine ⟨E \ interior Q, fun x hx => ⟨hx.1, fun hk => hx.2 (hinside (Or.inr hk))⟩, ?_, ?_⟩
  · apply (closure_minimal _ hcQ.isClosed).trans hQ
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1, fun hi => hn (interior_subset hi)⟩
  · apply affineCover_of_selection (hc.diff isOpen_interior) (exterior_regular hr hcQ.isClosed hQ)
      _ (hJ.mono sdiff_subset) F (fun y hy => hF y (hC hy))
    rw [exterior_frontier hc.isClosed hrQ hQ]
    exact hcut.union hfQ

end Submission.Lib.PolyhedralRegions
