-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Cutoff.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Neighborhoods

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- A selection from a finite family of functions with finite affine formulas
again has a finite family of affine formulas. -/
theorem formulas_of_choice {X Y ι : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [Finite ι] (v : ι → X → Y) {f : X → Y}
    (hv : ∀ i, Formulas (v i)) (hf : ∀ x, ∃ i, f x = v i x) : Formulas f := by
  classical
  let _ := Fintype.ofFinite ι
  choose F hF using hv
  refine ⟨Finset.univ.biUnion F, fun x => ?_⟩
  obtain ⟨i, hi⟩ := hf x
  obtain ⟨L, hL, he⟩ := hF i x
  exact ⟨L, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hL⟩, hi.trans he⟩

private theorem formulas_cube_dist (c : Fin 3 → ℝ) :
    Formulas (fun x : Fin 3 → ℝ => dist x c) := by
  apply formulas_of_choice (fun (i : Fin 3) (x : Fin 3 → ℝ) => |x i - c i|)
  · intro i
    exact ((Formulas.affine (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap).sub
      (Formulas.const (c i))).abs
  · intro x
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun j => |x j - c j|)
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
    refine ⟨i, ?_⟩
    rw [dist_eq_norm]
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun j => hi j (Finset.mem_univ _))
    · exact norm_le_pi_norm (x-c) i

/-- A compact set inside an open set has a Lipschitz cutoff with finite
affine formulas. It is constant on an open neighborhood of the marked set. -/
theorem exists_PL_cutoff {S U : Set R3} (hc : IsCompact S) (ho : IsOpen U) (hs : S ⊆ U) :
    ∃ (β : R3 → ℝ) (L : ℝ≥0), Formulas β ∧ LipschitzWith L β ∧
      (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧ IsCompact (tsupport β) ∧ tsupport β ⊆ U ∧
      ∀ x ∈ S, β =ᶠ[𝓝 x] (fun _ => 1) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, 0, Formulas.const 0, LipschitzWith.const 0, by simp, by simp,
      by simp, by simp⟩
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hc' := hc.image e.continuous
  obtain ⟨d, hd, hU⟩ := hc'.exists_cthickening_subset_open
    (e.toHomeomorph.isOpenMap U ho) (image_mono hs)
  obtain ⟨T, hTS, hT, hcov⟩ := hc'.finite_cover_balls (half_pos hd)
  have hneT : T.Nonempty := by
    obtain ⟨x, hx⟩ := hne.image e
    obtain ⟨c, ht, _⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨c, ht⟩
  have : Finite T := hT.to_subtype
  let t (x : R3) := infDist (e x) T
  have ht : Formulas t := by
    apply formulas_of_choice (fun (c : T) (x : R3) => dist (e x) c.val)
    · exact fun c => (formulas_cube_dist c).comp (Formulas.affine e.toLinearEquiv.toLinearMap.toAffineMap)
    · intro x
      obtain ⟨c, hcT, he⟩ := hT.isCompact.exists_infDist_eq_dist hneT (e x)
      exact ⟨⟨c, hcT⟩, he⟩
  let β (x : R3) := max 0 (min 1 ((2/d) * (d - t x)))
  have hβ : Formulas β := (Formulas.const 0).max ((Formulas.const 1).min
    (((Formulas.const d).sub ht).smul (2/d)))
  have lt' := (lipschitz_infDist_pt T).comp e.toContinuousLinearMap.lipschitzWith
  have lip : ∃ L : ℝ≥0, LipschitzWith L β := by
    have lsub := (LipschitzWith.const (α := R3) d).sub lt'
    let m := (2/d) • ContinuousLinearMap.id ℝ ℝ
    exact ⟨_, ((m.lipschitzWith.comp lsub).const_min 1).const_max 0⟩
  let K := e ⁻¹' cthickening d T
  have hK : IsCompact K := e.toHomeomorph.isCompact_preimage.mpr (hT.isCompact.cthickening)
  have supp : tsupport β ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    obtain ⟨c, hcT, he⟩ := hT.isCompact.exists_infDist_eq_dist hneT (e x)
    have hn' : d < t x := by
      change d < infDist (e x) T
      rw [he]
      exact lt_of_not_ge (fun hle => hn (closedBall_subset_cthickening hcT d hle))
    exact hx (max_eq_left (le_trans (min_le_right _ _) (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (sub_nonpos.mpr hn'.le))))
  obtain ⟨L, hL⟩ := lip
  refine ⟨β, L, hβ, hL, fun x => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩,
    hK.of_isClosed_subset (isClosed_tsupport _) supp, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz, he⟩ := hU (cthickening_subset_of_subset d hTS (supp hx))
    exact e.injective he ▸ hz
  · intro x hx
    obtain ⟨c, hct, hcx⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem e hx))
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hcx)]
      with y hy
    have hlt := (infDist_le_dist_of_mem (x := e y) hct).trans_lt (mem_ball.mp hy)
    change infDist (e y) T < d/2 at hlt
    have hval : 1 ≤ (2/d) * (d - t y) := by
      dsimp [t]
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      linarith
    simp only [β, min_eq_left hval, max_eq_right zero_le_one]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
