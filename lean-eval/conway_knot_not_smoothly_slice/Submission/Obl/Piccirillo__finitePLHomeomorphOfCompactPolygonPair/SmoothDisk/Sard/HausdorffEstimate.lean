/-
Copyright (c) 2026 Yury G. Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury G. Kudryashov
-/
-- Adapted from: lean-pool:SardMoreira.
-- LeanPool.SardMoreira, LeanPool/SardMoreira/MainTheorem.lean.

import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.RankBounds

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

namespace Moreira2001

open scoped Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard.Moreira2001.Chart

theorem hausdorffMeasure_image_le_mul_aux {X : Type*} [MetricSpace X]
    [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasurableSpace X] [BorelSpace X]
    {f : E × F → X} {s : Set (E × F)} {n : ℕ} (hk : k ≠ 0) (hn : dim E + dim F ≤ n)
    {cE cF : ℝ≥0}
    (hcE : ∀ x ∈ s, ∀ᶠ y in 𝓝 (x, x), y.1.2 = y.2.2 → dist (f y.1) (f y.2) ≤ cE * dist y.1 y.2)
    (hcF : ∀ x ∈ s, ∀ᶠ y in 𝓝 x.2, dist (f (x.1, y)) (f x) ≤ cF * dist y x.2 ^ (k + α : ℝ)) :
    μH[sardMoreiraBound n k α (dim E)] (f '' s) ≤
      ((2 * (cE + cF)) ^ (sardMoreiraBound n k α (dim E) : ℝ) /
        (μH[dim E] (ball (0 : E) 1) * μH[dim F] (ball (0 : F) 1))) *
        μH[dim E].prod μH[dim F] s := by
  set C : ℝ≥0∞ := (2 * (cE + cF)) ^ (sardMoreiraBound n k α (dim E) : ℝ) /
    (μH[dim E] (ball (0 : E) 1) * μH[dim F] (ball (0 : F) 1))
  have hα₀ : 0 ≤ (α : ℝ) := α.2.1
  set β : ℝ := (k + α)⁻¹
  have hβinv : β⁻¹ = k + α := inv_inv _
  have hβ₀ : 0 < β := by positivity
  have hβ₁ : β ≤ 1 := by
    suffices (1 : ℝ) ≤ k + α by simpa [field]
    rw [← Nat.one_le_iff_ne_zero] at hk
    rify at hk
    linear_combination hk + hα₀
  set e : WithRPowDist E β hβ₀ hβ₁ × F → E × F := Prod.map WithRPowDist.val id
  have hec : Continuous e := by fun_prop
  set t : Set (WithRPowDist E β hβ₀ hβ₁ × F) := e ⁻¹' s
  set g : WithRPowDist E β hβ₀ hβ₁ × F → X := f ∘ e
  set μ : Measure (WithRPowDist E β hβ₀ hβ₁ × F) :=
    (withRPowDist β hβ₀ hβ₁ μH[dim E]).prod μH[dim F]
  have hμ (s) : μ s = μH[dim E].prod μH[dim F] (Prod.map .mk id ⁻¹' s) := by
    simp only [μ]
    rw [withRPowDist, ← Measure.map_id (μ := μH[dim F]),
        map_prod_map _ _ WithRPowDist.measurable_mk measurable_id, Measure.map_id]
    exact MeasurableEquiv.map_apply (WithRPowDist.measurableEquiv.symm.prodCongr (.refl F)) s
  suffices μH[sardMoreiraBound n k α (dim E)] (g '' t) ≤ C * μ t by
    simp only [hμ, g, Set.image_comp] at this
    convert this using 3 <;>
    · ext ⟨x, y⟩
      rcases @WithRPowDist.surjective_val _ β hβ₀ hβ₁ x with ⟨x, rfl⟩
      simp [e, and_comm, ← WithRPowDist.ext_iff, t]
  apply hasudorffMeasure_image_le_mul (holderExp := k + α) (dimDom := (k + α) * dim E + dim F)
  case holderExp_pos => positivity
  case hμ_dim =>
    intro x r
    rw [← closedBall_prod_same, hμ, Set.preimage_prod_map_prod,
      WithRPowDist.preimage_mk_closedBall, Set.preimage_id, Measure.prod_prod,
      addHaar_closedBall, addHaar_closedBall, mul_mul_mul_comm, hβinv, ← Real.rpow_mul_natCast,
      ENNReal.rpow_add_of_nonneg, ← ENNReal.coe_rpow_of_nonneg]
    · norm_cast
      simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    all_goals positivity
  case hμball₀ =>
    apply_rules [mul_ne_zero, IsOpen.measure_ne_zero, isOpen_ball] <;> simp
  case hμball => finiteness
  case hdim =>
    grw [mul_sardMoreiraBound hk (by grind), ← hn]
    simp
  case hdimDom => positivity
  case hsC => right; finiteness
  case h =>
    intro x hx ε hε
    have hec : Continuous e := by fun_prop
    replace hcE := (hec.prodMap hec).tendsto (x, x) |>.eventually <| hcE (e x) hx
    specialize hcF (e x) hx
    rw [Metric.eventually_nhds_iff_ball] at hcE hcF
    rcases hcE with ⟨rE, hrE₀, hrE⟩
    rcases hcF with ⟨rF, hrF₀, hrF⟩
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds _ (lt_min hrE₀ hrF₀)] with y hy hyt
    grw [← le_self_add]
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    calc
      dist (g y) (g x) ≤ dist (g y) (g (x.1, y.2)) + dist (g (x.1, y.2)) (g x) :=
        dist_triangle ..
      _ ≤ cE * dist y.1 x.1 ^ (k + α : ℝ) + cF * dist y.2 x.2 ^ (k + α : ℝ) := by
        simp only [mem_ball, Prod.dist_eq, lt_inf_iff, sup_lt_iff] at hy
        gcongr
        · refine hrE (y, (x.1, y.2)) ?_ ?_ |>.trans_eq ?_
          · simp [Prod.dist_eq, hy]
          · simp [e]
          · simp (disch := positivity) [Prod.dist_eq, e, hβinv]
        · apply hrF
          simp [e, hy]
      _ ≤ (cE + cF) * dist y x ^ (k + α : ℝ) := by
        rw [add_mul]
        gcongr <;> simp [Prod.dist_eq]

end Moreira2001

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Sard

end
