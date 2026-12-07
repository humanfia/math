import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.AffineRampWork
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MarkedFamily

/-! The complete clocks on a fixed ordered pair of samples. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric

open CappedProfile HarmonicWall Filter Set
open scoped Topology NNReal ContDiff

def sampleDriver (L η a b : ℝ) (t : unitInterval) : C(ℝ,Driver) :=
  ⟨fun s => (1,blend a b s,markWeight L η t),
    continuous_const.prodMk ((blend_smooth a b).continuous.prodMk continuous_const)⟩

theorem sample_driver_compact (L η a b : ℝ) :
    Continuous (sampleDriver L η a b) ∧
    (∃ k : ℝ≥0, ∀ t, LipschitzWith k (sampleDriver L η a b t)) ∧
    ∃ U : Set Driver, IsCompact U ∧ ∀ t s, sampleDriver L η a b t s ∈ U := by
  have sw : Continuous (fun t : unitInterval => markWeight L η t) :=
    (smooth_markWeight L η).continuous.comp continuous_subtype_val
  have cf : Continuous (sampleDriver L η a b) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_const.prodMk (((blend_smooth a b).continuous.comp continuous_snd).prodMk
      (sw.comp continuous_fst))
  let k := 2*‖b-a‖₊
  have lr : LipschitzWith k (blend a b) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun s => (blend_rate a b s).differentiableAt)
    intro s
    change ‖deriv (blend a b) s‖ ≤ (2:ℝ)*‖b-a‖
    rw [(blend_rate a b s).deriv,norm_mul,Real.norm_eq_abs,abs_of_nonneg (speed s).1]
    exact mul_le_mul_of_nonneg_right (speed s).2 (norm_nonneg _)
  have fixed (v : ℝ) : LipschitzWith k (fun _ : ℝ => v) := (LipschitzWith.const v).weaken (by positivity)
  let val := fun z : unitInterval × unitInterval =>
    ((1:ℝ),(1-(z.2:ℝ)) • a+(z.2:ℝ) • b,markWeight L η z.1)
  have cv : Continuous val := by
    apply continuous_const.prodMk
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)).prodMk (sw.comp continuous_fst)
  refine ⟨cf,⟨k,fun t => ?_⟩,range val,isCompact_range cv,fun t s => ⟨(t,⟨step s,range_step s⟩),rfl⟩⟩
  change LipschitzWith k (fun s : ℝ => ((1:ℝ),blend a b s,markWeight L η t))
  simpa only [max_self] using (fixed 1).prodMk (lr.prodMk (fixed (markWeight L η t)))

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric
