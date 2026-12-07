import Submission.Obl.br3_ren_wang.BinaryControlledWolffGain
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledUniform

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- A single unconditional Wolff gain and a single set of constants work
on every closed interior interval of point dimensions, for all pencil
dimensions bounded below by a fixed positive number. The dimensions may
follow the source and its scale. -/
theorem uniform_controlled_wolff_gain {s₀ lo hi : ℝ}
    (hs₀ : 0 < s₀) (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi : hi < 2) :
    ∃ e ψ η D c : ℝ, 0 < e ∧ 0 < ψ ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ s d : ℝ, s₀ ≤ s → d ∈ Set.Icc lo hi →
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-(d / 2 + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let σ := min s₀ (1 / 2)
  have hσ : 0 < σ := lt_min hs₀ (by norm_num)
  have hσs₀ : σ ≤ s₀ := min_le_left _ _
  have hσ2 : σ ≤ 2 := (min_le_right _ _).trans (by norm_num)
  have hgain (d : ℝ) (hd : d ∈ Set.Icc lo hi) :
      ∃ e : ℝ, 0 < e ∧ B σ d ((d + σ) / 2 - σ / 2 + e) := by
    obtain ⟨e, he, hB⟩ := controlled_wolff_gain_all hσ (hlo.trans_le hd.1)
      (hd.2.trans_lt hhi)
    refine ⟨e, he, ?_⟩
    have heq : (d + σ) / 2 - σ / 2 + e = d / 2 + e := by ring
    rw [heq]
    exact MI.b_of_bfrozen hB
  obtain ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, hbound⟩ :=
    uniform_controlledB_on_interval hσ hσ2 hlo hlohi hhi.le hgain
  refine ⟨e, ψ, η, D, c, he, hψ, hη, hD, hc, ?_⟩
  intro s d hss hd ρ hρ hρD hρ1 P m T cfg hprefix
  have cfg' : Cfg ρ η σ d P m T := cfg.shift_dimensions hρ le_rfl
    (by have hh := hσs₀.trans hss; linarith only [hh]) (by linarith only [])
  have hh := hbound d hd ρ hρ hρD hρ1 P m T cfg' hprefix
  have heq : (d + σ) / 2 - σ / 2 + e = d / 2 + e := by ring
  simpa only [heq] using hh

end Submission.Obl.br3_ren_wang.SoftProfiles
