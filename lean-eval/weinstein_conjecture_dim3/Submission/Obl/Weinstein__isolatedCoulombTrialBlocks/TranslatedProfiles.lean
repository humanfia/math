-- Adapted from this LOT tree, o063/x0159 at 91e5630, TranslatedProfiles.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CappedProfile
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Time translations of the drivers on growing trajectory collars. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CappedProfile

open Filter Set
open scoped Topology ContDiff

variable {Z : Type*}

/-- The limits at the two ends of the translation parameter are the constant tails. -/
def translated (s : EReal) (f : ℝ → Z) (a b : Z) : ℝ → Z :=
  EReal.rec (motive := fun _ => ℝ → Z) (fun _ => a) (fun r t => f (t+r)) (fun _ => b) s

/-- A single subsequence of shifts works for all continuous profiles and their continuous
derivatives whenever they are constant outside the unit interval. -/
theorem translated_tendsto [PseudoMetricSpace Z] {c : ℕ → ℝ} {s : EReal}
    (hc : Tendsto (fun n => (c n : EReal)) atTop (𝓝 s))
    (f : ℝ → Z) (a b : Z) (hf : Continuous f)
    (hl : ∀ t ≤ 0, f t = a) (hr : ∀ t ≥ 1, f t = b) :
    TendstoLocallyUniformly (fun n t => f (t+c n)) (translated s f a b) atTop := by
  cases s with
  | bot =>
    have tail := EReal.tendsto_coe_nhds_bot_iff.mp hc
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    refine ⟨Iio (x+1), Iio_mem_nhds (by linarith), ?_⟩
    filter_upwards [tail.eventually_le_atBot (-(x+1))] with n hn
    intro t ht
    change t < x+1 at ht
    simpa only [translated,EReal.rec_bot,hl (t+c n) (by linarith),dist_self] using hε
  | coe s =>
    have conv := EReal.tendsto_coe.mp hc
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro x
    have time : Tendsto (@Prod.snd ℕ ℝ) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have shift : Tendsto (fun p : ℕ × ℝ => c p.1) (atTop ×ˢ 𝓝 x) (𝓝 s) :=
      conv.comp tendsto_fst
    have a₀ := hf.continuousAt.tendsto.comp (time.add (tendsto_const_nhds (x := s)))
    have b₀ := hf.continuousAt.tendsto.comp (time.add shift)
    exact (a₀.prodMk_nhds b₀).mono_right (nhds_le_uniformity _)
  | top =>
    have tail := EReal.tendsto_coe_nhds_top_iff.mp hc
    apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε x
    refine ⟨Ioi (x-1), Ioi_mem_nhds (by linarith), ?_⟩
    filter_upwards [tail.eventually_ge_atTop (2-x)] with n hn
    intro t ht
    change x-1 < t at ht
    simpa only [translated,EReal.rec_top,hr (t+c n) (by linarith),dist_self] using hε

/-- The translated cutoff converges on compact time intervals to a smooth profile
whose range and derivative bounds are independent of the choice of time centers. -/
theorem translated_steps (c : ℕ → ℝ) :
    ∃ (k : ℕ → ℕ) (s : EReal), StrictMono k ∧
      Tendsto (fun n => (c (k n) : EReal)) atTop (𝓝 s) ∧
      let θ := translated s step 0 1
      ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Icc 0 1) ∧
      (∀ t, 0 ≤ deriv θ t ∧ deriv θ t ≤ 2) ∧
      TendstoLocallyUniformly (fun n t => step (t+c (k n))) θ atTop := by
  obtain ⟨s,k,hk,hc⟩ := CompactSpace.tendsto_subseq (fun n => (c n : EReal))
  refine ⟨k,s,hk,hc,?_⟩
  have conv := translated_tendsto (c := c ∘ k) hc step 0 1 smooth.continuous
    (fun _ => left) (fun _ => right)
  refine ⟨?_,?_,?_,conv⟩
  · cases s with
    | bot => exact contDiff_const
    | coe s => exact smooth.comp (contDiff_id.add contDiff_const)
    | top => exact contDiff_const
  · intro t
    cases s with
    | bot => exact left_mem_Icc.mpr zero_le_one
    | coe s => exact range_step (t+s)
    | top => exact right_mem_Icc.mpr zero_le_one
  · intro t
    cases s with
    | bot => simp [translated]
    | coe s =>
      change 0 ≤ deriv (fun v => step (v+s)) t ∧ deriv (fun v => step (v+s)) t ≤ 2
      simpa only [deriv_comp_add_const] using speed (t+s)
    | top => simp [translated]

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CappedProfile
