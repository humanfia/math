-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/DiscreteSheet.lean
import Submission.Obl.k4_algebraic_sheet_remez
import Submission.Obl.k4_algebraic_real_jet_comparison.HolomorphicBounds
import Submission.Obl.k4_algebraic_real_jet_comparison.SheetBounds
import Submission.Obl.k4_algebraic_real_jet_comparison.RealGeometry

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover

open Set Metric MeasureTheory
open Submission.Obl.k4_algebraic_real_jet_comparison

/-- Remez remains valid when every occupied cell supplies a nearby good
witness. The mesh error is absorbed against the unknown sheet norm, so this
does not assume a coefficient bound or continuous domination of the base law. -/
theorem exists_discrete_sheet_constants (n D : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 < B ∧
      ∀ (f : EuclideanSpace ℂ (Fin n) → ℂ), HasSheetRelation n D f →
        DifferentiableOn ℂ f (ball 0 4) →
        (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 →
          (f (realEmbedding n x)).im = 0) →
        ∀ (E : Set (EuclideanSpace ℝ (Fin n))) (θ V δ : ℝ),
          MeasurableSet E → E ⊆ closedBall 0 (1 / 2) →
          0 < θ → θ ≤ 1 → 0 ≤ V → 0 ≤ δ →
          ENNReal.ofReal θ * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2))
            ≤ volume E →
          (∀ x ∈ E, ∃ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 ∧
            ‖x - y‖ ≤ δ ∧ ‖f (realEmbedding n y)‖ ≤ V) →
          (4 * A * B * θ ^ (-A)) * δ ≤ 1 / 2 →
          ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 / 2 →
            ‖f (realEmbedding n x)‖ ≤ 2 * A * θ ^ (-A) * V := by
  obtain ⟨A, hA, hremez⟩ := Submission.k4_algebraic_sheet_remez n D
  obtain ⟨B, hB, hnorm⟩ := exists_sheet_norm_constant_two n D
  refine ⟨A, B, hA, hB, ?_⟩
  intro f hrel hf hreal E θ V δ hE hEsub hθ hθ1 hV hδ hmass hwitness hsmall x hx
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖f (realEmbedding n y)‖) (closedBall 0 (1 / 2)) := by
    apply (hf.continuousOn.comp (realEmbedding n).continuous.continuousOn ?_).norm
    intro y hy
    rw [mem_ball, dist_zero_right, LinearIsometry.norm_map]
    have hy' := mem_closedBall_zero_iff.mp hy
    linarith
  obtain ⟨w, hw, hmax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).exists_isMaxOn
      (by exact ⟨0, by simp⟩) hcont
  let M := ‖f (realEmbedding n w)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbase : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1 / 2 →
      ‖f (realEmbedding n y)‖ ≤ M := by
    intro y hy
    exact hmax (mem_closedBall_zero_iff.mpr hy)
  by_cases hM0 : M = 0
  · exact (hbase x hx).trans (by rw [hM0]; positivity)
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  have hbound := hnorm f hrel hf M hMpos hbase
  have hvalues : ∀ y ∈ E,
      ‖f (realEmbedding n y)‖ ≤ V + 4 * B * M * δ := by
    intro y hy
    obtain ⟨z, hz, hyz, hval⟩ := hwitness y hy
    have hy' : ‖y‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp (hEsub hy)
    have hlip := holomorphic_inner_lipschitz hf hbound
      (x := realEmbedding n z) (y := realEmbedding n y)
      (by simpa only [LinearIsometry.norm_map] using hz)
      (by rw [LinearIsometry.norm_map]; linarith)
    have hdist : ‖realEmbedding n y - realEmbedding n z‖ ≤ δ := by
      rw [← (realEmbedding n).map_sub, LinearIsometry.norm_map]
      exact hyz
    calc
      _ ≤ ‖f (realEmbedding n y) - f (realEmbedding n z)‖ +
          ‖f (realEmbedding n z)‖ := norm_le_norm_sub_add _ _
      _ ≤ (4 * (B * M)) * δ + V := by
        apply add_le_add (hlip.trans ?_) hval
        exact mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = _ := by ring
  obtain ⟨P, hP, hPD, hroot⟩ := hrel
  have hm := hremez P f hP hPD hf hroot hreal E θ (V + 4 * B * M * δ)
    hE hEsub hθ hθ1 (by positivity) hmass hvalues w (mem_closedBall_zero_iff.mp hw)
  change M ≤ A * θ ^ (-A) * (V + 4 * B * M * δ) at hm
  have herr := mul_le_mul_of_nonneg_right hsmall hM
  have hfinal : M ≤ 2 * A * θ ^ (-A) * V := by nlinarith
  exact (hbase x hx).trans hfinal

end Submission.Obl.k4_contact_fine_labels_from_coarse_cover
