import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.surjective_of_spatial_and_parameter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionStability.lean:15-29, lib 73afa41051ce.
theorem surjective_of_spatial_and_parameter (L : (A × E) →L[ℝ] (F × ℝ))
    (hs : Surjective (fun x : E => (L (0, x)).1)) {v : A} {r : ℝ}
    (hr : r ≠ 0) (hv : L (v, 0) = (0, r)) : Surjective L := by
  rintro ⟨y, t⟩
  obtain ⟨x, hx⟩ := hs y
  let c := (t - (L (0, x)).2) / r
  refine ⟨(c • v, x), ?_⟩
  have hsplit : (c • v, x) = (0, x) + c • (v, (0 : E)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, hv]
  apply Prod.ext
  · simpa using hx
  · change (L (0, x)).2 + c * r = t
    dsimp [c]
    field_simp
    <;> ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.fderiv_spatial_slice, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionStability.lean:31-35, lib 73afa41051ce.
theorem fderiv_spatial_slice {f : A × E → F} {a : A} {x : E}
    (hf : DifferentiableAt ℝ f (a, x)) (v : E) :
    fderiv ℝ (fun y => f (a, y)) x v = fderiv ℝ f (a, x) (0, v) := by
  have h := hf.hasFDerivAt.comp x ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x))
  exact congrArg (fun L : E →L[ℝ] F => L v) h.fderiv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.surjective_fderiv_pair_of_parameter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionStability.lean:37-48, lib 73afa41051ce.
theorem surjective_fderiv_pair_of_parameter {g : A × E → F} {u : A × E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ g (0, x)) (hu : DifferentiableAt ℝ u (0, x))
    (hs : Surjective (fderiv ℝ (fun y => g (0, y)) x)) {v : A} {r : ℝ}
    (hgv : fderiv ℝ g (0, x) (v, 0) = 0)
    (huv : fderiv ℝ u (0, x) (v, 0) = r) (hr : r ≠ 0) :
    Surjective (fderiv ℝ (fun p => (g p, u p)) (0, x)) := by
  rw [(hg.hasFDerivAt.prodMk hu.hasFDerivAt).fderiv]
  refine surjective_of_spatial_and_parameter (v := v) _ ?_ hr ?_
  · intro y
    obtain ⟨t, ht⟩ := hs y
    exact ⟨t, (fderiv_spatial_slice hg t).symm.trans ht⟩
  · exact Prod.ext hgv huv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.isOpen_setOf_surjective_clm, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionStability.lean:50-67, lib 73afa41051ce.
theorem isOpen_setOf_surjective_clm [FiniteDimensional ℝ F] :
    IsOpen {L : E →L[ℝ] F | Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L hL
  obtain ⟨R, hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hc : Continuous (fun T : E →L[ℝ] F => T.comp R) := by fun_prop
  have hI := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := F) (F := F)
  have hbase : (L.comp R).IsInvertible := by
    rw [hR]
    exact ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  apply Filter.mem_of_superset ((hI.preimage hc).mem_nhds hbase)
  intro T hT
  obtain ⟨B, hB⟩ := hT
  change (B : F →L[ℝ] F) = T.comp R at hB
  have hb : Surjective (T.comp R) := by rw [← hB]; exact B.surjective
  intro y
  obtain ⟨x, hx⟩ := hb y
  exact ⟨R x, hx⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_submersion_neighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/SubmersionStability.lean:69-77, lib 73afa41051ce.
theorem exists_submersion_neighborhood [FiniteDimensional ℝ F]
    {f : E → F} {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    {x : E} (hx : x ∈ W) (hsub : Surjective (fderiv ℝ f x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧
      ContDiffOn ℝ ∞ f U ∧ ∀ y ∈ U, Surjective (fderiv ℝ f y) := by
  let U := W ∩ (fderiv ℝ f) ⁻¹' {L : E →L[ℝ] F | Surjective L}
  have hU : IsOpen U := (hf.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage
    hW isOpen_setOf_surjective_clm
  exact ⟨U, hU, ⟨hx, hsub⟩, inter_subset_left, hf.mono inter_subset_left, fun _ hy => hy.2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
