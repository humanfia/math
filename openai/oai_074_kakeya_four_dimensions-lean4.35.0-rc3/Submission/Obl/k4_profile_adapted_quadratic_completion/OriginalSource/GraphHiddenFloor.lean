import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCoreFloor
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CoreGraphGeometry

/-!
The refined-core floor argument applies to ANY genuine safe graph test, including
the normalized affine center. The actual original-source volume supplier is shared.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing

noncomputable section

theorem coreSheetSignal_refine (Q S : Poly) (c : Base) (r σ : ℝ) (y : Base) (s : ℝ)
    (x : Base) :
    coreSheetSignal Q S (c + (4 * r) • y) (r * s) σ x =
      coreSheetSignal Q S c r σ (y + s • x) := by
  have hbase : (c + (4 * r) • y) + (4 * (r * s)) • x =
      c + (4 * r) • (y + s • x) := by
    rw [smul_add, smul_smul, add_assoc]
    congr 2
    ring
  simp only [coreSheetSignal, realCoreSheet, hbase]

/-- The same norming and true sign argument works for exact native roots and affine
critical centers. Their actual polynomial equations supply the algebraic extension. -/
theorem refined_graph_hidden_floor (Q S : Poly) (hQ : Q.totalDegree ≤ 2) (hS : S.totalDegree ≤ 2)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1) (hpos : DiscPosOn Q c (2 * r))
    {lam : ℝ} (hlam : 0 < lam) {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {A lo hi s : ℝ} (hA : 2 ≤ A) (hhi : 0 ≤ hi)
    {E : Set Base} (hE : MeasurableSet E) (hsub : E ⊆ closedBall (0 : Base) 1)
    (hvol : ENNReal.ofReal A⁻¹ ≤ volume E)
    (hbound : ∀ x ∈ E, |coreSheetSignal Q S c r σ x / lam| ≤ hi)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) (hs : A ^ J * hi * (2 * s) ≤ lo / 2)
    {y : Base} (hy : y ∈ closedBall (0 : Base) (3 / 2))
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 1) (hx₀y : ‖x₀ - y‖ ≤ s)
    (hlo : lo ≤ |coreSheetSignal Q S c r σ x₀ / lam|) :
    DiscPosOn Q (c + (4 * r) • y) (2 * (r * s)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        lam * (lo / 2) ≤ |coreSheetSignal Q S (c + (4 * r) • y) (r * s) σ x| ∧
          decide (0 ≤ coreSheetSignal Q S (c + (4 * r) • y) (r * s) σ x) =
            decide (0 ≤ coreSheetSignal Q S c r σ x₀) := by
  refine ⟨discPosOn_refine hr hpos hy hs1, fun x hx => ?_⟩
  have hext0 := (coreSheetSignal_first_extensions Q hQ c hr hσ hpos S hS lam hlam.ne').1
  have hext : AlgebraicExtension D (fun x => coreSheetSignal Q S c r σ x / lam) :=
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension.mono_degree hD hext0
  have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ 3 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hpt : y + s • x ∈ closedBall (0 : Base) 2 := by
    rw [mem_closedBall, dist_zero_right]
    calc ‖y + s • x‖ ≤ ‖y‖ + ‖s • x‖ := norm_add_le _ _
      _ = ‖y‖ + s * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ 3 / 2 + (1 / 4) * 1 := by gcongr
      _ ≤ 2 := by norm_num
  have hdist : ‖(y + s • x) - x₀‖ ≤ 2 * s := by
    calc ‖(y + s • x) - x₀‖ = ‖(y - x₀) + s • x‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖s • x‖ := norm_add_le _ _
      _ ≤ s + s * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, norm_sub_rev]
        gcongr
      _ = 2 * s := by ring
  have hx₀2 : x₀ ∈ closedBall (0 : Base) 2 := closedBall_subset_closedBall (by norm_num) hx₀
  obtain ⟨hfl, hsg⟩ := algebraic_floor_sign_near hjet hext hA hhi hE hsub hvol hbound hs hx₀2
    hlo hpt hdist
  rw [coreSheetSignal_refine]
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hfl hlam.le
    rw [abs_div, abs_of_pos hlam, mul_div_cancel₀ _ hlam.ne'] at h
    exact h
  · simp only [div_nonneg_iff, hlam.le, not_le.mpr hlam, and_true, and_false, or_false] at hsg
    simp only [decide_eq_decide]
    exact hsg

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
