import Submission.Obl.br3_ren_wang.SoftProfiles.Predicates

namespace Submission.Obl.br3_ren_wang.SoftProfiles

open Submission.Lib.BR3TwoSided
open Submission.Obl.br3_ren_wang.SharpInputs (SoftWindow)

/-- The accepted original epsilon gain in the exact natural-fibre rate form. -/
theorem actual_epsilon_rates :
    ∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      k ≤ s → s ≤ 1 - k → s + k ≤ d → d ≤ 2 - s → Rate s d (s + e) := by
  intro k hk
  obtain ⟨e, he, h⟩ := SharpInputs.uniform_epsilon_raw_incidence hk
  exact ⟨e, he, fun s d hs hs1 hsd hd =>
    SharpSoft.rate_of_raw (h s d hs hs1 hsd hd)⟩

theorem actual_endpoint_rates :
    ∀ s : ℝ, 0 < s → s < 1 → Rate s (2 - s) 1 :=
  fun s hs hs1 => SharpSoft.rate_of_raw (SharpInputs.critical_raw_incidence hs hs1)

/-- A global soft baseline allows the compact core to be chosen separately
at each strict pair. Both dual margins are then inside the supplied core. -/
theorem prepared_gain_of_global_soft (hCore : CorePreparedInput)
    {γ s d θ : ℝ} (hγ : 0 < γ) (hbase : SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hstrict : γ < s / 2) (hθ : 0 < θ) :
    PreparedPower s d ((d + s) / 2 - γ) θ := by
  let t := (d + s) / 2 - γ
  let κ := min (s / 4) (min ((1 - s) / 4)
    (min ((d - s) / 4) (min ((d - t) / 4) ((s - 2 * γ) / 4))))
  have hsd : s < d := by linarith
  have hσ : 0 < d - t := by dsimp [t]; linarith
  have hsγ : 0 < s - 2 * γ := by linarith
  have hκ : 0 < κ := by
    dsimp [κ]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hκs : κ ≤ s / 4 := min_le_left _ _
  have hκ1 : κ ≤ (1 - s) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : κ ≤ (d - s) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκσ : κ ≤ (d - t) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hκgap : κ ≤ (s - 2 * γ) / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hR : ∀ u v : ℝ, κ ≤ u → u ≤ 1 - κ → u + κ ≤ v → v ≤ 2 - u →
      Rate u v ((v + u) / 2 - γ) := by
    intro u v hu hu1 huv hv
    exact hbase u v (by linarith) (by linarith) (by linarith) hv
  have hA : ∀ u v : ℝ, κ ≤ u → u ≤ 1 - κ → u + κ ≤ v → v < 2 - u →
      γ < (v - u) / 2 → γ ≤ u / 2 →
      ∃ e : ℝ, 0 < e ∧ SharpSoft.AhlforsPower u v ((v + u) / 2 - γ + e) := by
    intro u v hu hu1 _huv hv hγv hγu
    exact SharpSoft.ahlfors_power_of_fixed_gain
      (SharpInputs.homogeneous_gain hγ hbase (by linarith) (by linarith) hv hγv hγu)
  exact hCore actual_epsilon_rates actual_endpoint_rates Submission.br3_discrete_high_low
    κ γ hκ hγ hR hA s d θ (by linarith) (by linarith) (by linarith) hd hgap
    hstrict.le hθ (by linarith) (by linarith)

end Submission.Obl.br3_ren_wang.SoftProfiles
