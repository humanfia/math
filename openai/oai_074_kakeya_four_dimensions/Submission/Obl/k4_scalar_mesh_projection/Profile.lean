import Mathlib

/-!
The deterministic tilted-profile maximization used to create angular gain in
the scalar model, Section 8 of the supplied paper.
-/

namespace Submission.Obl.k4_scalar_mesh_projection

open Set

/-- Maximizing the tilted joint profile simultaneously gives the scalar slope
cap, a positive angular gain, and a terminal depth close to the original one. -/
theorem tilted_profile_maximizer {s M U d C R ε : ℝ}
    (hs : 0 ≤ s) (hM : 0 ≤ M) (hU : 0 ≤ U) (hd : 0 ≤ d)
    (hR : 0 < R) (hRd : 2 * R = 1 - d) (hε : 0 < ε) (hε₁ : ε < 1)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc 0 s ×ˢ Icc 0 U))
    (hlower : ∀ r ∈ Icc (0 : ℝ) s, ∀ u ∈ Icc (0 : ℝ) U,
      d * r - C + max 0 (u - M) ≤ f (r, u))
    (hterminal : f (s, 0) = d * s - C) :
    ∃ r₀ ∈ Icc (0 : ℝ) s, ∃ u₀ ∈ Icc (0 : ℝ) U,
      R * (s - r₀) ≤ ε * U ∧ (1 - ε) * u₀ ≤ M ∧
      f (r₀, u₀) ≤ f (s, 0) + ε * U ∧
      (∀ r ∈ Icc (0 : ℝ) r₀,
        f (r₀, u₀) - f (r, u₀) ≤ (1 - R) * (r₀ - r)) ∧
      (∀ b : ℝ, 0 ≤ b → u₀ + b ≤ U →
        ε * b ≤ f (r₀, u₀ + b) - f (r₀, u₀)) := by
  let g : ℝ × ℝ → ℝ := fun p => (1 - R) * p.1 - f p + ε * p.2
  have hg : ContinuousOn g (Icc 0 s ×ˢ Icc 0 U) := by
    exact ((continuousOn_const.mul continuousOn_fst).sub hf).add
      (continuousOn_const.mul continuousOn_snd)
  have hne : (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) U).Nonempty :=
    ⟨(s, 0), ⟨⟨hs, le_rfl⟩, ⟨le_rfl, hU⟩⟩⟩
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne hg
  rw [isMaxOn_iff] at hmax
  obtain ⟨hr₀, hu₀⟩ := hp
  have hcomp : (1 - R) * s - f (s, 0) ≤ (1 - R) * p.1 - f p + ε * p.2 := by
    simpa only [g, mul_zero, add_zero] using hmax (s, 0) ⟨⟨hs, le_rfl⟩, ⟨le_rfl, hU⟩⟩
  have hlo := hlower p.1 hr₀ p.2 hu₀
  have hmax₀ : 0 ≤ max 0 (p.2 - M) := le_max_left _ _
  have hmax₁ : p.2 - M ≤ max 0 (p.2 - M) := le_max_right _ _
  have hεU : ε * p.2 ≤ ε * U := mul_le_mul_of_nonneg_left hu₀.2 hε.le
  have hRs : R * p.1 ≤ R * s := mul_le_mul_of_nonneg_left hr₀.2 hR.le
  have hR₁ : 0 ≤ 1 - R := by linarith
  have hterm : R * (s - p.1) + max 0 (p.2 - M) ≤ ε * p.2 := by
    rw [hterminal] at hcomp
    nlinarith [hRd]
  refine ⟨p.1, hr₀, p.2, hu₀, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · have hrs : 0 ≤ R * (s - p.1) := mul_nonneg hR.le (sub_nonneg.mpr hr₀.2)
    linarith
  · have hrs : (1 - R) * p.1 ≤ (1 - R) * s :=
      mul_le_mul_of_nonneg_left hr₀.2 hR₁
    linarith
  · intro r hr
    have h := hmax (r, p.2) (show (r, p.2) ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) U from
      ⟨⟨hr.1, hr.2.trans hr₀.2⟩, hu₀⟩)
    dsimp only [g] at h
    nlinarith
  · intro b hb hbu
    have h := hmax (p.1, p.2 + b) (show (p.1, p.2 + b) ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) U from
      ⟨hr₀, ⟨by linarith [hu₀.1], hbu⟩⟩)
    dsimp only [g] at h
    nlinarith

/-- With a small enough tilt, the maximizing depth is positive. The slope
noise also leaves the full relative angular depth range available. -/
theorem tilted_profile_range {s M U R ε r u : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M) (hR : 0 < R)
    (hε : ε ≤ 1 / 2) (hsmall : ε * U < R * s)
    (hU : 2 * M + s ≤ U) (hr : r ∈ Icc (0 : ℝ) s) (hu : 0 ≤ u)
    (hdepth : R * (s - r) ≤ ε * U) (hnoise : (1 - ε) * u ≤ M) :
    0 < r ∧ u + r ≤ U := by
  have hrpos : 0 < r := by
    by_contra h
    have : r = 0 := le_antisymm (le_of_not_gt h) hr.1
    rw [this, sub_zero] at hdepth
    exact (not_le_of_gt hsmall) hdepth
  refine ⟨hrpos, ?_⟩
  have huM : u ≤ 2 * M := by nlinarith
  linarith [hr.2]

end Submission.Obl.k4_scalar_mesh_projection
