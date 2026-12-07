-- Adapted from: here:o019
import Submission.Lib.FramedRampEstimate.CylinderMaximum

/-! The endpoint filtration cost for an entire continuation trajectory. -/

noncomputable section
namespace Submission.Lib.FramedRampEstimate

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- The limiting action gain on the entire cylinder with a unit-time scale
change of speed at most `δ`. The estimate is uniform in the critical ends
and in the choice of an individually bounded trajectory. -/
theorem entire_continuation_cost (h : OneForm I (M := M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dh : TwoForm I (M := M)} (_ : IsExteriorDerivative I h dh)
      {ρ : ℝ → ℝ} (V : ContinuationTrajectory g dh ρ) (L δ : ℝ), (∀ t, |ρ t| ≤ L) →
      (∀ t ∈ Ioo (0 : ℝ) 1, |deriv ρ t| ≤ δ) → (∀ t, t < 0 ∨ 1 < t → deriv ρ t = 0) →
      (∃ B : ℝ, ∀ t x, realPair ((V.field t).spinor x) ((V.field t).spinor x) ≤ B) →
      ∀ (A : ℝ → ℝ) (initial finalValue : ℝ), Tendsto A atBot (𝓝 initial) → Tendsto A atTop (𝓝 finalValue) →
      (∀ t, ∃ dA, HasDerivAt A dA t ∧
        dA ≤ -(∫ x, ∑ j, magneticResidual g dh (ρ t) (V.field t) (V.field t).spinor x j ^ 2 ∂g.vol) -
          deriv ρ t / 2 * energy g 0 (V.field t)) →
      finalValue - initial ≤ g.vol.real univ * (δ ^ 2 / 16 + δ / 2 * (2*L + C / 2)) +
        δ / 2 * |pairing g a dh| := by
  obtain ⟨C, hC, hbound⟩ := entire_trajectory_spinor_bound g h
  refine ⟨C, hC, ?_⟩
  intro dh hh ρ V L δ hL hδ hflat hB A initial finalValue hminus hplus hflow
  have hd : Differentiable ℝ A := fun t => (hflow t).choose_spec.1.differentiableAt
  have ht {t : ℝ} (hs : t < 0 ∨ 1 < t) : deriv A t ≤ 0 := by
    obtain ⟨D, hD, h⟩ := hflow t
    rw [hD.deriv, hflat t hs, zero_div, zero_mul, sub_zero] at *
    exact h.trans (neg_nonpos.mpr (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hm : AntitoneOn A (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic _) hd.continuous.continuousOn
    hd.differentiableOn (fun t ht₀ => ht (Or.inl (by simpa using ht₀)))
  have hp : AntitoneOn A (Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici _) hd.continuous.continuousOn
    hd.differentiableOn (fun t ht₁ => ht (Or.inr (by simpa using ht₁)))
  have hl : A 0 ≤ initial := ge_of_tendsto hminus ((eventually_le_atBot (0:ℝ)).mono
    fun _ h₀ => hm h₀ (mem_Iic.mpr le_rfl) h₀)
  have hr : finalValue ≤ A 1 := le_of_tendsto hplus ((eventually_ge_atTop (1:ℝ)).mono
    fun _ h₁ => hp (mem_Ici.mpr le_rfl) h₁ h₁)
  have hL₀ := (abs_nonneg _).trans (hL 0)
  have hgain := continuation_action_gain g dh ρ A V.field (fun t => (V.field t).spinor)
    (2*L+C) L δ (by positivity) hd.continuous.continuousOn (fun t _ => (V.smooth t).continuous)
    (fun t _ => hbound hh V L hL hB t) (fun t _ => hL t) hδ (fun t _ => hflow t)
  rw [show (2*L+C)/2+L = 2*L+C/2 by ring] at hgain
  exact (sub_le_sub hr hl).trans hgain

end Submission.Lib.FramedRampEstimate
