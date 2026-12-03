import Mathlib

/-! Adapted from: here:o009
Original proofs developed for Theorem 2.17 of the supplied Kakeya paper. -/

/-!
The endpoint maximization in the supplied paper, Theorem 2.17, equations
`a01:endpoint-maximization`--`a01:crop-cap`. This is a statement about the
limiting logarithmic density profile, before the geometric crop is made.
-/

namespace Submission.Lib.K4ModelReduction

open Set

/-- A continuous joint density profile with the three bounds from the model
reduction has an endpoint with both a strict endpoint cap and angular decay. -/
theorem select_profile_endpoint
    (f : ℝ × ℝ → ℝ) (σ R S : ℝ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hR : 0 < R) (hS : 0 < S) (hsmall : R + 4 * S < σ / 2)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4))
    (hterminal : f (1, 0) ≤ 1 - σ)
    (hinitial : 0 ≤ f (0, 0))
    (hangular : ∀ u ∈ Icc (0 : ℝ) 4, f (0, 0) ≤ f (0, u))
    (hceiling : ∀ r ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 4,
      2 * u - 2 ≤ f (r, u)) :
    ∃ r₀ u₀ : ℝ,
      0 < r₀ ∧ r₀ ≤ 1 ∧ 0 ≤ u₀ ∧ u₀ < 4 ∧
      σ / 2 ≤ r₀ - f (r₀, u₀) ∧
      (∀ r ∈ Icc (0 : ℝ) r₀,
        f (r₀, u₀) - f (r, u₀) ≤ (1 - R) * (r₀ - r)) ∧
      (∀ u ∈ Icc (0 : ℝ) (4 - u₀),
        S * u ≤ f (r₀, u₀ + u) - f (r₀, u₀)) := by
  let F : ℝ × ℝ → ℝ := fun p => p.1 - f p - R * p.1 + S * p.2
  have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4) :=
    ((continuous_fst.continuousOn.sub hf).sub
      (continuous_const.mul continuous_fst).continuousOn).add
      (continuous_const.mul continuous_snd).continuousOn
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4).Nonempty from
      ⟨(1, 0), by norm_num⟩) hF
  obtain ⟨hr, hu⟩ := hp
  have hbase := hmax (show (1, 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4 by norm_num)
  change 1 - f (1, 0) - R * 1 + S * 0 ≤
    p.1 - f p - R * p.1 + S * p.2 at hbase
  have hrpos : 0 < p.1 := by
    by_contra hn
    have heq : p.1 = 0 := le_antisymm (le_of_not_gt hn) hr.1
    have hh := hangular p.2 hu
    have hpzero : p = (0, p.2) := by ext <;> simp [heq]
    rw [hpzero] at hbase
    nlinarith [hu.2]
  have hult : p.2 < 4 := by
    by_contra hn
    have heq : p.2 = 4 := le_antisymm hu.2 (le_of_not_gt hn)
    have hh := hceiling p.1 hr p.2 hu
    change 2 * p.2 - 2 ≤ f p at hh
    rw [heq] at hh hbase
    nlinarith [hr.2, mul_nonneg hR.le hr.1]
  refine ⟨p.1, p.2, hrpos, hr.2, hu.1, hult, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hR.le hr.1]
  · intro r hrr
    have hm := hmax (show (r, p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4 from
      ⟨⟨hrr.1, hrr.2.trans hr.2⟩, hu⟩)
    change r - f (r, p.2) - R * r + S * p.2 ≤
      p.1 - f p - R * p.1 + S * p.2 at hm
    nlinarith
  · intro u huu
    have hm := hmax (show (p.1, p.2 + u) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 4 from
      ⟨hr, ⟨by linarith [hu.1, huu.1], by linarith [huu.2]⟩⟩)
    change p.1 - f (p.1, p.2 + u) - R * p.1 + S * (p.2 + u) ≤
      p.1 - f p - R * p.1 + S * p.2 at hm
    nlinarith

end Submission.Lib.K4ModelReduction
