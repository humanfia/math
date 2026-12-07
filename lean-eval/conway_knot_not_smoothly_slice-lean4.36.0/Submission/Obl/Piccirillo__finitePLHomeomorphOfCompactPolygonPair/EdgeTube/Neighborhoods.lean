-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Neighborhoods.lean.
import Submission.Lib.PolyhedralRegions.AffineSelection
import Submission.Lib.CubicalNeighborhood.Cuts

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Lib.CubicalNeighborhood Submission.Lib.PolyhedralPairs
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

abbrev FormulasOn (f : R3 → R3) (D : Set R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ D, ∃ L ∈ F, f x = L x

def PLAt (f : R3 → R3) (x : R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y

/-- Protect a prescribed compact subset of the region where the given map already
has affine formulas. The resulting compact polyhedron has a full tetrahedral cover. -/
theorem protected_neighborhood {S U : Set R3} (hc : IsCompact S) (ho : IsOpen U)
    (hSU : S ⊆ U) {f : R3 → R3} (hf : ContinuousOn f U) (hPL : FormulasOn f U) :
    ∃ P : Set R3, IsCompact P ∧ S ⊆ interior P ∧ P ⊆ U ∧ AffineCoverOn f P := by
  obtain ⟨F, hF⟩ := hPL
  obtain ⟨C, r, _, hin, hout, hcP, hreg, _⟩ := exists_boxRegion hc ho hSU
  obtain ⟨cuts, _, hcuts⟩ := boxRegion_cuts C r
  have hcut : HasCutPlanes (frontier (boxRegion C r)) :=
    ⟨cuts, fun _ h x hx y hy => hcuts x hx y (fun L hL => hy L (h hL))⟩
  exact ⟨_, hcP, hin, hout,
    affineCover_of_selection hcP hreg hcut (hf.mono hout) F (fun x hx => hF x (hout hx))⟩

/-- Both closed caps can be marked by polyhedra lying strictly within the
two open balls in the hypothesis. -/
theorem protected_caps (a b : R3) (h : R3 ≃ₜ R3) {r : ℝ} (hr : 0 < r)
    (hcaps : FormulasOn h (ball a (2*r) ∪ ball b (2*r))) :
    ∃ P : Set R3, IsCompact P ∧ closedBall a r ∪ closedBall b r ⊆ interior P ∧
      P ⊆ ball a (2*r) ∪ ball b (2*r) ∧ AffineCoverOn h P := by
  exact protected_neighborhood ((isCompact_closedBall _ _).union (isCompact_closedBall _ _))
    (isOpen_ball.union isOpen_ball)
    (union_subset_union (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by linarith)))
    h.continuous.continuousOn hcaps

/-- Convert target error to the prescribed inverse-image error uniformly on
a compact source set. The approximant's values may lie outside its image under h. -/
theorem inverse_error_threshold (h : R3 ≃ₜ R3) {K : Set R3} (hc : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y : R3, dist y (h x) < δ → dist (h.symm y) x < ε := by
  obtain ⟨δ, hd, hb⟩ := Metric.mem_uniformity_dist.mp <|
    (hc.image h.continuous).uniformContinuousAt_of_continuousAt h.symm
      (fun _ _ => h.symm.continuous.continuousAt) (Metric.dist_mem_uniformity hε)
  refine ⟨δ, hd, fun x hx y hy => ?_⟩
  have hh := hb (show dist (h x) y < δ by rwa [dist_comm]) (mem_image_of_mem h hx)
  change dist (h.symm (h x)) (h.symm y) < ε at hh
  simpa only [h.symm_apply_apply, dist_comm] using hh

/-- A compact set of PL germs gives one finite family on a closed thickening
of positive width. The caller may prescribe an upper bound on this width. -/
theorem formulas_on_thickening {K : Set R3} (hc : IsCompact K) {f : R3 → R3}
    (hg : ∀ x ∈ K, PLAt f x) {s : ℝ} (hs : 0 < s) :
    ∃ w, 0 < w ∧ w ≤ s ∧ FormulasOn f (cthickening w K) := by
  classical
  choose F hF using fun x : K => hg x x.2
  let U (x : K) := interior {y | ∃ L ∈ F x, f y = L y}
  have hin (x : K) : x.val ∈ U x := mem_interior_iff_mem_nhds.mpr (hF x)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hin _⟩)
  obtain ⟨d, hd, hU⟩ := hc.exists_cthickening_subset_open
    (isOpen_iUnion (fun i => isOpen_iUnion (fun _ : i ∈ t => isOpen_interior))) ht
  refine ⟨min d s, lt_min hd hs, min_le_right _ _, t.biUnion F, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hU (cthickening_mono (min_le_left _ _) K hx))
  obtain ⟨L, hL, he⟩ := interior_subset (s := {y | ∃ L ∈ F i, f y = L y}) hxi
  exact ⟨L, Finset.mem_biUnion.mpr ⟨i, hi, hL⟩, he⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
