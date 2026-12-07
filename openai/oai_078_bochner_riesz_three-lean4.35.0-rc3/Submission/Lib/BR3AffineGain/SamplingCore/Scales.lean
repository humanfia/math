-- Packaged from this workspace: x0114-sampling_lib, commit 537c09190a12, Submission/Lib/BR3Sampling/Scales.lean.
import Mathlib
import Submission.Lib.BR3ScalarExpansion

namespace Submission.Lib.BR3AffineGain.SamplingCore

open Filter Set
open scoped Topology

/-- Exponentially small sampling errors beat every polynomial number of
constraints as the underlying geometric scale tends to zero. -/
theorem exists_power_exp_small (C K τ b ε : ℝ) (hτ : 0 < τ)
    (hb : 0 < b) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      C * δ ^ (-K) * Real.exp (-b * δ ^ (-τ)) < ε := by
  have hpow : Tendsto (fun δ : ℝ => δ ^ (-τ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by linarith)
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K / τ) b hb).comp hpow
  have hid : (fun δ : ℝ => (δ ^ (-τ)) ^ (K / τ) * Real.exp (-b * δ ^ (-τ))) =ᶠ[𝓝[>] 0]
      (fun δ : ℝ => δ ^ (-K) * Real.exp (-b * δ ^ (-τ))) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    have heq : (δ ^ (-τ)) ^ (K / τ) = δ ^ (-K) := by
      rw [← Real.rpow_mul hδpos.le]
      congr 1
      field_simp [hτ.ne']
    rw [heq]
  have hlim' : Tendsto (fun δ : ℝ => C * δ ^ (-K) * Real.exp (-b * δ ^ (-τ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using (hlim.congr' hid).const_mul C
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      C * δ ^ (-K) * Real.exp (-b * δ ^ (-τ)) < ε := hlim'.eventually (gt_mem_nhds hε)
  obtain ⟨D, hD, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨D, hD, fun δ hδ hδD => hsub ⟨hδ, hδD⟩⟩

/-- The finite sampling budget holds for any fixed power of the global population,
and uniformly for all planar
populations obeying the polynomial packing bounds. -/
theorem exists_sampling_budget_power (n : ℕ) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
        A ≤ 64 * δ ^ (-2 : ℝ) → B ≤ 4096 * δ ^ (-4 : ℝ) →
        A * Real.exp (-(δ ^ (-s)) / 4) +
          A * B ^ n * Real.exp (-(δ ^ (-h)) / 4) +
            Real.exp (-2 * δ ^ (-s)) < 1 := by
  obtain ⟨D₁, hD₁, h₁⟩ := exists_power_exp_small 64 2 s (1 / 4) (1 / 3) hs
    (by norm_num) (by norm_num)
  obtain ⟨D₂, hD₂, h₂⟩ := exists_power_exp_small (64 * 4096 ^ n) (2 + 4 * (n : ℝ)) h (1 / 4) (1 / 3) hh
    (by norm_num) (by norm_num)
  obtain ⟨D₃, hD₃, h₃⟩ := exists_power_exp_small 1 0 s 2 (1 / 3) hs
    (by norm_num) (by norm_num)
  refine ⟨min D₁ (min D₂ D₃), lt_min hD₁ (lt_min hD₂ hD₃), ?_⟩
  intro δ hδ hδD A B hA hB hAb hBb
  have h₁' := h₁ δ hδ (hδD.trans_le (min_le_left _ _))
  have h₂' := h₂ δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h₃' := h₃ δ hδ (hδD.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  simp only [neg_zero, Real.rpow_zero, mul_one, one_mul] at h₃'
  have hAB : A * B ^ n ≤ (64 * 4096 ^ n) * δ ^ (-(2 + 4 * (n : ℝ))) := by
    calc
      _ ≤ (64 * δ ^ (-2 : ℝ)) * (4096 * δ ^ (-4 : ℝ)) ^ n := by gcongr
      _ = (64 * 4096 ^ n) * (δ ^ (-2 : ℝ) * (δ ^ (-4 : ℝ)) ^ n) := by ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hδ.le, ← Real.rpow_add hδ]
        rw [show (-2 : ℝ) + (-4) * (n : ℝ) = -(2 + 4 * (n : ℝ)) by ring]
  have he₁ : A * Real.exp (-(δ ^ (-s)) / 4) < 1 / 3 := by
    calc
      _ ≤ (64 * δ ^ (-2 : ℝ)) * Real.exp (-(1 / 4) * δ ^ (-s)) := by
        rw [show -(1 / 4 : ℝ) * δ ^ (-s) = -(δ ^ (-s)) / 4 by ring]
        exact mul_le_mul_of_nonneg_right hAb (Real.exp_nonneg _)
      _ < _ := h₁'
  have he₂ : A * B ^ n * Real.exp (-(δ ^ (-h)) / 4) < 1 / 3 := by
    calc
      _ ≤ (64 * 4096 ^ n) * δ ^ (-(2 + 4 * (n : ℝ))) * Real.exp (-(1 / 4) * δ ^ (-h)) := by
        rw [show -(1 / 4 : ℝ) * δ ^ (-h) = -(δ ^ (-h)) / 4 by ring]
        exact mul_le_mul_of_nonneg_right hAB (Real.exp_nonneg _)
      _ < _ := h₂'
  linarith

/-- The quadratic endpoint-count budget for interval sampling. -/
theorem exists_sampling_budget {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
      ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
        A ≤ 64 * δ ^ (-2 : ℝ) → B ≤ 4096 * δ ^ (-4 : ℝ) →
        A * Real.exp (-(δ ^ (-s)) / 4) +
          A * B ^ 2 * Real.exp (-(δ ^ (-h)) / 4) +
            Real.exp (-2 * δ ^ (-s)) < 1 :=
  exists_sampling_budget_power 2 hs hh

/-- A convenient multiplicative form of the accepted scalar power budget. -/
theorem exists_small_power {t C : ℝ} (ht : 0 < t) (_hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → C * ρ ^ t ≤ 1 := by
  obtain ⟨D, hD, hD1, h⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound C ht
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD
  calc
    C * ρ ^ t ≤ ρ ^ (-t) * ρ ^ t :=
      mul_le_mul_of_nonneg_right (h ρ hρ hρD.le) (by positivity)
    _ = 1 := by rw [← Real.rpow_add hρ, neg_add_cancel, Real.rpow_zero]

end Submission.Lib.BR3AffineGain.SamplingCore
