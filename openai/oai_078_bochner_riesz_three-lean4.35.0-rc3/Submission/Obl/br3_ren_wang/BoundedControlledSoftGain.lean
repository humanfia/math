import Submission.Obl.br3_ren_wang.BinaryControlledSoftGain

/-! A uniformly bounded actual controlled gain on a dimension interval. -/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- The actual compact controlled gain may be capped at one quarter,
with the same pre-source quantifier order and no cardinality caps. -/
theorem uniform_binary_controlled_soft_gain_bounded {γ s lo hi : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hγs : γ ≤ s / 2)
    (hlo : s + 2 * γ < lo) (hlohi : lo ≤ hi) (hhi : hi < 2 - s) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ e ≤ 1 / 4 ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ d ∈ Set.Icc lo hi,
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨eB, ψ, η, D, c, heB, hψ, hη, hD, hc, hB⟩ :=
    uniform_binary_controlled_soft_gain hγ hbase hs hs1 hγs hlo hlohi hhi
  let e := min eB (1 / 4)
  have he : 0 < e := lt_min heB (by norm_num)
  have heB' : e ≤ eB := min_le_left _ _
  refine ⟨e, ψ, η, D, c, he, min_le_right _ _, hψ, hη, hD, hc, ?_⟩
  intro d hd ρ hρ hρD hρ1 P m T cfg hprefix
  have hpow : ρ ^ (-(((d + s) / 2 - γ) + e)) ≤
      ρ ^ (-(((d + s) / 2 - γ) + eB)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [heB'])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le)
    (Nat.cast_nonneg _)).trans (hB d hd ρ hρ hρD hρ1 P m T cfg hprefix)

end Submission.Obl.br3_ren_wang.SoftProfiles
