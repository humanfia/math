import Submission.Obl.iharm_propagation_envelope_tests.Slopes

/-!
# The terminal slope criterion

At a fixed point both envelope slopes are monotone in the length. A backward optimizer
is the base point of a forward competitor through the given point, so every backward slope
is at most a forward slope at a nearby base point; the optimizers localize as the length
tends to zero and the forward slope at a fixed length is continuous. Hence a lower bound for
the backward slopes bounds the forward slopes, and time reflection gives the converse. When
the mean slopes are bounded below, both monotone limits are finite and therefore equal.
-/

set_option linter.unusedSectionVars false

open Filter
open scoped Topology

namespace Submission.Obl.iharm_propagation_envelope_tests

open Submission.Obl.iharm_constant_slope_comparison

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Half of the slope identification (Lemma 4.4): a lower bound for every backward slope at
a point is a lower bound for every forward slope there. -/
theorem backward_lower_le_forward {v : E × ℝ → ℝ} (hc : Continuous v) (hg : HasLogGrowth v)
    (hmono : ∀ (x : E) (t r R : ℝ), 0 < r → r ≤ R →
      (forwardEnvelope v x t r - v (x, t)) / r ≤ (forwardEnvelope v x t R - v (x, t)) / R)
    (b : E) (t₀ h : ℝ) (hh : 0 < h)
    (hcont : ContinuousAt (fun z : E × ℝ => forwardEnvelope v z.1 z.2 h) (b, t₀))
    (B : ℝ) (hB : ∀ ℓ : ℝ, 0 < ℓ → B ≤ (v (b, t₀) - backwardEnvelope v b t₀ ℓ) / ℓ) :
    B ≤ (forwardEnvelope v b t₀ h - v (b, t₀)) / h := by
  classical
  have hq := hg.quartic
  let y : ℝ → E := fun ℓ => if hℓ : 0 < ℓ then
    (backwardEnvelope_attained hq hc b t₀ ℓ hℓ).choose else b
  have hy (ℓ : ℝ) (hℓ : 0 < ℓ) :
      backwardEnvelope v b t₀ ℓ = v (y ℓ, t₀ - ℓ) + ‖y ℓ - b‖ ^ 2 / (2 * ℓ) := by
    simpa only [y, hℓ, ↓reduceDIte] using (backwardEnvelope_attained hq hc b t₀ ℓ hℓ).choose_spec
  obtain ⟨C, hC, hdist⟩ :=
    (hasLogGrowth_reflect hg).quartic.optimizer_distance_bound b (-t₀) 1 one_pos
  have hloc (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : ‖y ℓ - b‖ ^ 2 ≤ C * ℓ := by
    apply hdist ℓ hℓ hℓ1 (y ℓ)
    have hle := backwardEnvelope_le hq hc b b t₀ ℓ hℓ
    rw [hy ℓ hℓ] at hle
    simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      add_zero] at hle
    have e : -(-t₀ + ℓ) = t₀ - ℓ := by ring
    change -v (b, -(-t₀ + ℓ)) ≤ -v (y ℓ, -(-t₀ + ℓ)) - ‖y ℓ - b‖ ^ 2 / (2 * ℓ)
    rw [e]
    linarith only [hle]
  have hsmall : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ ∧ ℓ ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ℓ hℓ hℓ1
    exact ⟨hℓ, hℓ1.le⟩
  have hzero : Tendsto (fun ℓ : ℝ => ℓ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsq : Tendsto (fun ℓ => ‖y ℓ - b‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall (fun ℓ => sq_nonneg ‖y ℓ - b‖))
      (hsmall.mono fun ℓ hℓ => hloc ℓ hℓ.1 hℓ.2)
    simpa using tendsto_const_nhds.mul hzero
  have hnorm : Tendsto (fun ℓ => ‖y ℓ - b‖) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 b) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have htime : Tendsto (fun ℓ : ℝ => t₀ - ℓ) (𝓝[>] 0) (𝓝 t₀) := by
    simpa using tendsto_const_nhds.sub hzero
  have hz_lim : Tendsto (fun ℓ => (y ℓ, t₀ - ℓ)) (𝓝[>] 0) (𝓝 (b, t₀)) :=
    hy_lim.prodMk_nhds htime
  let g : E × ℝ → ℝ := fun z => (forwardEnvelope v z.1 z.2 h - v z) / h
  have hgc : ContinuousAt g (b, t₀) := (hcont.sub hc.continuousAt).div_const h
  have hlim : Tendsto (fun ℓ => g (y ℓ, t₀ - ℓ)) (𝓝[>] 0) (𝓝 (g (b, t₀))) :=
    hgc.tendsto.comp hz_lim
  have hev : ∀ᶠ ℓ in 𝓝[>] 0, B ≤ g (y ℓ, t₀ - ℓ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)]
      with ℓ hℓ hℓh
    change 0 < ℓ at hℓ
    change ℓ < h at hℓh
    have h1 := hmono (y ℓ) (t₀ - ℓ) ℓ h hℓ hℓh.le
    have h2 := le_forwardEnvelope hq hc (y ℓ) b (t₀ - ℓ) ℓ hℓ
    rw [sub_add_cancel, norm_sub_rev] at h2
    have h3 := hy ℓ hℓ
    have h5 : (v (b, t₀) - backwardEnvelope v b t₀ ℓ) / ℓ ≤
        (forwardEnvelope v (y ℓ) (t₀ - ℓ) ℓ - v (y ℓ, t₀ - ℓ)) / ℓ := by
      apply div_le_div_of_nonneg_right _ hℓ.le
      rw [h3]
      linarith only [h2]
    exact (hB ℓ hℓ).trans (h5.trans h1)
  exact ge_of_tendsto hlim hev

/-- Conclusion (9): a lower bound for the mean slopes at a point gives a finite common
limit of the forward and backward slopes there. -/
theorem terminal_slope {C0 : ℝ} {v : E × ℝ → ℝ} (hv : Admissible C0 v) (hg : HasLogGrowth v)
    (hPc : ∀ h : ℝ, 0 < h → Continuous (fun z : E × ℝ => forwardEnvelope v z.1 z.2 h))
    (hMc : ∀ h : ℝ, 0 < h → Continuous (fun z : E × ℝ => backwardEnvelope v z.1 z.2 h))
    (b : E) (t₀ : ℝ)
    (hlow : ∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      L ≤ (forwardEnvelope v b t₀ ℓ - backwardEnvelope v b t₀ ℓ) / (2 * ℓ)) :
    ∃ H : ℝ,
      Tendsto (fun ℓ => (forwardEnvelope v b t₀ ℓ - v (b, t₀)) / ℓ) (𝓝[>] 0) (𝓝 H) ∧
      Tendsto (fun ℓ => (v (b, t₀) - backwardEnvelope v b t₀ ℓ) / ℓ) (𝓝[>] 0) (𝓝 H) := by
  obtain ⟨L, hL⟩ := hlow
  let Sp : ℝ → ℝ := fun ℓ => (forwardEnvelope v b t₀ ℓ - v (b, t₀)) / ℓ
  let Sm : ℝ → ℝ := fun ℓ => (v (b, t₀) - backwardEnvelope v b t₀ ℓ) / ℓ
  have hSp_mono : MonotoneOn Sp (Set.Ioi 0) := fun r hr R _ hrR =>
    forward_slope_mono hv hg b t₀ r R hr hrR
  have hSm_mono : MonotoneOn Sm (Set.Ioi 0) := fun r hr R _ hrR =>
    backward_slope_mono hv hg b t₀ r R hr hrR
  have hsum (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) : 2 * L ≤ Sp ℓ + Sm ℓ := by
    have h := hL ℓ hℓ hℓ1
    rw [mean_slope_eq v b t₀ ℓ hℓ] at h
    change 2 * L ≤ (forwardEnvelope v b t₀ ℓ - v (b, t₀)) / ℓ +
      (v (b, t₀) - backwardEnvelope v b t₀ ℓ) / ℓ
    linarith only [h]
  have h1 : (1 : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr one_pos
  have hSp_low (ℓ : ℝ) (hℓ : 0 < ℓ) : 2 * L - Sm 1 ≤ Sp ℓ := by
    rcases le_or_gt ℓ 1 with hℓ1 | hℓ1
    · have h₁ := hsum ℓ hℓ hℓ1
      have h₂ := hSm_mono hℓ h1 hℓ1
      linarith only [h₁, h₂]
    · have h₁ := hsum 1 one_pos le_rfl
      have h₂ := hSp_mono h1 hℓ hℓ1.le
      have h₃ := hSm_mono h1 h1 le_rfl
      linarith only [h₁, h₂, h₃]
  have hSm_low (ℓ : ℝ) (hℓ : 0 < ℓ) : 2 * L - Sp 1 ≤ Sm ℓ := by
    rcases le_or_gt ℓ 1 with hℓ1 | hℓ1
    · have h₁ := hsum ℓ hℓ hℓ1
      have h₂ := hSp_mono hℓ h1 hℓ1
      linarith only [h₁, h₂]
    · have h₁ := hsum 1 one_pos le_rfl
      have h₂ := hSm_mono h1 hℓ hℓ1.le
      linarith only [h₁, h₂]
  have hSp_bdd : BddBelow (Sp '' Set.Ioi 0) :=
    ⟨2 * L - Sm 1, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hSp_low ℓ hℓ⟩
  have hSm_bdd : BddBelow (Sm '' Set.Ioi 0) :=
    ⟨2 * L - Sp 1, by rintro _ ⟨ℓ, hℓ, rfl⟩; exact hSm_low ℓ hℓ⟩
  have hlimA := hSp_mono.tendsto_nhdsGT hSp_bdd
  have hlimB := hSm_mono.tendsto_nhdsGT hSm_bdd
  have hA_le (ℓ : ℝ) (hℓ : 0 < ℓ) : sInf (Sp '' Set.Ioi 0) ≤ Sp ℓ :=
    csInf_le hSp_bdd ⟨ℓ, hℓ, rfl⟩
  have hB_le (ℓ : ℝ) (hℓ : 0 < ℓ) : sInf (Sm '' Set.Ioi 0) ≤ Sm ℓ :=
    csInf_le hSm_bdd ⟨ℓ, hℓ, rfl⟩
  have hne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, h1⟩
  have hBA : sInf (Sm '' Set.Ioi 0) ≤ sInf (Sp '' Set.Ioi 0) := by
    apply le_csInf (hne.image Sp)
    rintro _ ⟨h, hh, rfl⟩
    exact backward_lower_le_forward hv.1 hg (forward_slope_mono hv hg) b t₀ h hh
      (hPc h hh).continuousAt _ (fun ℓ hℓ => hB_le ℓ hℓ)
  have hAB : sInf (Sp '' Set.Ioi 0) ≤ sInf (Sm '' Set.Ioi 0) := by
    apply le_csInf (hne.image Sm)
    rintro _ ⟨h, hh, rfl⟩
    have hw := admissible_reflect hv
    have hwg := hasLogGrowth_reflect hg
    have hfun : (fun z : E × ℝ => forwardEnvelope (reflect v) z.1 z.2 h) =
        fun z => -(fun w : E × ℝ => backwardEnvelope v w.1 w.2 h) (z.1, -z.2) := by
      funext z
      rw [forwardEnvelope_reflect]
    have hcont : ContinuousAt (fun z : E × ℝ => forwardEnvelope (reflect v) z.1 z.2 h)
        (b, -t₀) := by
      rw [hfun]
      exact ((hMc h hh).comp (continuous_fst.prodMk continuous_snd.neg)).neg.continuousAt
    have key := backward_lower_le_forward hw.1 hwg (forward_slope_mono hw hwg) b (-t₀) h hh
      hcont (sInf (Sp '' Set.Ioi 0)) (fun ℓ hℓ => by
        rw [backwardEnvelope_reflect, reflect_apply, neg_neg]
        have h' := hA_le ℓ hℓ
        change _ ≤ (forwardEnvelope v b t₀ ℓ - v (b, t₀)) / ℓ at h'
        convert h' using 2
        ring)
    rw [forwardEnvelope_reflect, reflect_apply, neg_neg] at key
    change _ ≤ (v (b, t₀) - backwardEnvelope v b t₀ h) / h
    convert key using 2
    ring
  refine ⟨sInf (Sp '' Set.Ioi 0), hlimA, ?_⟩
  rw [← le_antisymm hBA hAB]
  exact hlimB

end Submission.Obl.iharm_propagation_envelope_tests
