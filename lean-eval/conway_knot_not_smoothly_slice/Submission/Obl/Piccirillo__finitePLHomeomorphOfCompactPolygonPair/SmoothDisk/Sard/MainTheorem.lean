/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
-- Adapted from: lean-pool:SardMoreira.
-- LeanPool.SardMoreira, LeanPool/SardMoreira/MainTheorem.lean.

import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.CriticalChart

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

open scoped unitInterval NNReal Topology ENNReal Pointwise
open _root_.MeasureTheory _root_.MeasureTheory.Measure MeasureTheory.Measure _root_.Metric
open scoped _root_.MeasureTheory
open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.WithRPowDist Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.MeasureTheory.Measure

local notation "dim" => Module.finrank ℝ

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k p : ℕ} {α : I}

open _root_.UniformSpace _root_.UniformSpace.Completion in
theorem hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le
    [MeasurableSpace F] [BorelSpace F]
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffMoreiraHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range ≤ p) :
    μH[sardMoreiraBound (dim E) k α p] (f '' s) = 0 := by
  wlog hF : CompleteSpace F generalizing F
  · borelize (Completion F)
    set e : F →ₗᵢ[ℝ] Completion F := Completion.toComplₗᵢ
    rw [← e.isometry.hausdorffMeasure_image, Set.image_image]
    · apply this
      · exact fun x hx ↦ (hf x hx).continuousLinearMap_comp e.toContinuousLinearMap
      · intro x hx
        grw [fderiv_fun_comp, ← hs x hx]
        · change dim (LinearMap.range ((fderiv ℝ e (f x)).toLinearMap ∘ₗ
            (fderiv ℝ f x).toLinearMap)) ≤ _
          rw [LinearMap.range_comp, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
          simp [LinearMap.domRestrict, e, Function.Injective,
            show fderiv ℝ (↑) (f x) = e.toContinuousLinearMap from e.toContinuousLinearMap.fderiv]
        · exact e.toContinuousLinearMap.differentiableAt
        · exact (hf x hx).differentiableAt hk
      · infer_instance
    · simp_all
  -- Apply the Moreira2001 theorem to each of the sets where the rank is exactly `p' ≤ p`.
  have h_apply : ∀ p' ≤ p,
      μH[sardMoreiraBound (dim E) k α p'] (f '' {x ∈ s | dim (fderiv ℝ f x).range = p'}) = 0 := by
    intro p' hp'
    apply Moreira2001.hausdorffMeasure_image_null_of_finrank_eq
    · grind
    · exact hk
    · exact fun x hx ↦ hf x hx.1
    · simp
  -- Since $s$ is the union of the sets where the rank is exactly $p'$ for $p' \leq p$,
  -- we can use the countable subadditivity of the Hausdorff measure.
  have h_union : f '' s = ⋃ p' ≤ p, f '' {x ∈ s | dim (fderiv ℝ f x).range = p'} := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨x, hx, hx'⟩ ↦ ⟨_, hs x hx, x, ⟨hx, rfl⟩, hx'⟩,
      fun ⟨i, hi, x, hx, hx'⟩ ↦ ⟨x, hx.1, hx'⟩⟩
  simp only [h_union, measure_iUnion_null_iff]
  intro p' hp'
  rw [← nonpos_iff_eq_zero, ← h_apply p' hp']
  apply hausdorffMeasure_mono
  exact monotone_sardMoreiraBound _ hk _ hp'

theorem dimH_image_le_sardMoreiraBound_of_finrank_le
    (hp_dom : p < dim E) (hk : k ≠ 0) {f : E → F} {s : Set E}
    (hf : ∀ x ∈ s, ContDiffMoreiraHolderAt k α f x)
    (hs : ∀ x ∈ s, dim (fderiv ℝ f x).range ≤ p) :
    dimH (f '' s) ≤ sardMoreiraBound (dim E) k α p := by
  borelize F
  apply dimH_le_of_hausdorffMeasure_ne_top
  simp [hausdorffMeasure_sardMoreiraBound_image_null_of_finrank_le hp_dom hk hf hs]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

end
