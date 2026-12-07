-- Adapted from this LOT tree, o088/x0191, 586101d, Submission/Obl/Piccirillo__plApproximationOnOpenSet/AffineCutoff.lean.
import Submission.Lib.CubicalNeighborhood
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Filter Metric LeanEval.KnotTheory
open scoped NNReal
open Submission.Lib.CubicalNeighborhood (Coordinates)
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

private theorem coordinate_norm_formulas : Formulas (norm : Coordinates → ℝ) := by
  classical
  let p (i : Fin 3) : Coordinates →ᵃ[ℝ] ℝ := (LinearMap.proj i).toAffineMap
  choose A hA using fun i => (Formulas.affine (p i)).abs
  refine ⟨Finset.univ.biUnion A,fun x => ?_⟩
  obtain ⟨i,hi,he⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty (fun i => ‖x i‖₊)
  have hn : ‖x‖ = |x i| := by
    simpa only [Pi.norm_def,coe_nnNorm,Real.norm_eq_abs] using
      congrArg (fun r : ℝ≥0 => (r : ℝ)) he
  obtain ⟨L,hL,hx⟩ := hA i x
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,hi,hL⟩,hn.trans hx⟩

private theorem finite_infDist_formulas {T : Set Coordinates} (hf : T.Finite) (hn : T.Nonempty) :
    Formulas (fun x => infDist x T) := by
  classical
  have hd (c : Coordinates) : Formulas (fun x => dist x c) := by
    simpa only [dist_eq_norm,Function.comp_def,id_eq] using coordinate_norm_formulas.comp (Formulas.id.sub (Formulas.const c))
  choose F hF using hd
  refine ⟨hf.toFinset.biUnion F,fun x => ?_⟩
  obtain ⟨c,hc,he⟩ := hf.isCompact.exists_infDist_eq_dist hn x
  obtain ⟨L,hL,hx⟩ := hF c x
  exact ⟨L,Finset.mem_biUnion.mpr ⟨c,hf.mem_toFinset.mpr hc,hL⟩,he.trans hx⟩

/-- A nonnegative, globally Lipschitz, finitely affine cutoff, supported inside
the given open set and at least one on the given compact set. -/
theorem exists_affine_cutoff {D U : Set R3} (hc : IsCompact D) (ho : IsOpen U) (hin : D ⊆ U) :
    ∃ (β : R3 → ℝ) (k : ℝ≥0) (K : Set R3), LipschitzWith k β ∧ Formulas β ∧
      IsCompact K ∧ K ⊆ U ∧ (∀ x, 0 ≤ β x) ∧ (∀ x ∈ D, 1 ≤ β x) ∧ EqOn β 0 Kᶜ := by
  classical
  by_cases hn : D.Nonempty
  · let e := EuclideanSpace.equiv (Fin 3) ℝ
    let E := e '' D
    have hE : IsCompact E := hc.image e.continuous
    obtain ⟨δ,hδ,hK⟩ := hE.exists_cthickening_subset_open (e.toHomeomorph.isOpenMap _ ho) (image_mono hin)
    obtain ⟨T,hTE,hT,hcover⟩ := hE.finite_cover_balls (half_pos hδ)
    obtain ⟨z,hz⟩ := hn
    obtain ⟨c,hcT,-⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem e hz))
    let gap (x : R3) := infDist (e x) T
    let scale : ℝ →L[ℝ] ℝ := (2/δ) • ContinuousLinearMap.id ℝ ℝ
    let β (x : R3) := scale (max 0 (δ-gap x))
    have hg := (lipschitz_infDist_pt T).comp e.toContinuousLinearMap.lipschitzWith
    have hf : Formulas gap := (finite_infDist_formulas hT ⟨c,hcT⟩).comp (Formulas.affine e.toLinearMap.toAffineMap)
    refine ⟨β,_,e ⁻¹' cthickening δ E,scale.lipschitzWith.comp (((LipschitzWith.const δ).sub hg).const_max 0),
      (Formulas.affine scale.toLinearMap.toAffineMap).comp ((Formulas.const 0).max ((Formulas.const δ).sub hf)),
      e.toHomeomorph.isCompact_preimage.mpr hE.cthickening,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨u,hu,he⟩ := hK hx
      exact e.injective he ▸ hu
    · intro x
      change 0 ≤ (2/δ) * max 0 (δ-gap x)
      positivity
    · intro x hx
      obtain ⟨v,hv,hxv⟩ := mem_iUnion₂.mp (hcover (mem_image_of_mem e hx))
      have hnear : gap x < δ/2 := (infDist_le_dist_of_mem hv).trans_lt hxv
      change 1 ≤ (2/δ) * max 0 (δ-gap x)
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith [le_max_right (0 : ℝ) (δ-gap x)]
    · intro x hx
      have hfar : δ ≤ gap x := by
        obtain ⟨v,hv,he⟩ := hT.isCompact.exists_infDist_eq_dist ⟨c,hcT⟩ (e x)
        apply le_of_not_gt
        intro hh
        apply hx
        exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr ⟨v,hTE hv,he ▸ hh⟩)
      change (2/δ) * max 0 (δ-gap x) = 0
      rw [max_eq_left (sub_nonpos.mpr hfar),mul_zero]
  · exact ⟨fun _ => 0,0,∅,LipschitzWith.const 0,Formulas.const 0,isCompact_empty,
      empty_subset _,fun _ => le_rfl,fun x hx => (hn ⟨x,hx⟩).elim,fun _ _ => rfl⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
