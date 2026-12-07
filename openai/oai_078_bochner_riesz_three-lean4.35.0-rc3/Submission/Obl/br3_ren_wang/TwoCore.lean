/-
Adapted from this LOT tree, o208, x0807, commit 813cab2ee76e282c00f089b4f5624adc0810d75e.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer_lower_boundary/TwoCore.lean.
Its existing source provenance and accepted-helper imports are retained.
-/
import Submission.Obl.br3_ren_wang.PlanarTransfer
import Submission.Obl.br3_ren_wang.SoftProfiles.PointWindowInputs
import Submission.Obl.br3_ren_wang.SharpSoftAssembly

/-!
The single-cap assembly is adapted from o191/x0712, commit 93ddfb27.
The global sparse case split below strengthens the three-input assembly
adapted from o005/x0114, commit fad25d11 (SoftProfiles/SparseAssembly.lean
and SoftProfiles/Conclusion.lean). The classical-cap case is absorbed into
the strengthened interior transfer. All original attributions are retained
in the imported modules.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.TwoCore

open Submission.Obl.br3_ren_wang
open Submission.Obl.br3_ren_wang.SoftProfiles
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
  (rawIncidenceBound_iff)

/-- A global soft baseline permits a strict interior window at every hard
pair. Only the planar cap is required on its actual input configuration. -/
theorem planar_gain_of_global {γ s d θ : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hB : GlobalControlledGain γ) (hs : 0 < s) (hs1 : s < 1)
    (hd : d < 2 - s) (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2)
    (hθ : 0 < θ) : PlanarTransfer.PlanarGain s d θ γ := by
  have hsd : s < d := by linarith
  let κ := min (s / 2) (min ((1 - s) / 2) ((d - s) / 2))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκs : κ ≤ s / 2 := min_le_left _ _
  have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : κ ≤ (d - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hR : RateWindow κ γ := by
    intro u v hu hu1 huv hv
    exact hbase u v (by linarith) (by linarith) (by linarith) hv
  have hB' : ControlledGainWindow κ γ := by
    intro u v hu hu1 _huv hv hγv hγu
    obtain ⟨e, he, h⟩ := hB u v (by linarith) (by linarith) hv hγv hγu
    exact ⟨e, he, MI.b_of_bfrozen h⟩
  exact PlanarTransfer.gain_of_planar_caps actual_epsilon_rates actual_endpoint_rates
    hκ hγ hR hB' (by linarith) (by linarith) (by linarith) hd hgap hγs hθ

/-- The remaining cap failure uses only the frozen supercritical input. -/
theorem supercritical_gain_of_global (hSuper : SupercriticalInput)
    {γ s d θ τ : ℝ} (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2)
    (hθ : 0 < θ) (hτ : 0 < τ) (hτcap : τ ≤ min θ γ / 100) :
    SupercriticalPower s d θ τ γ := by
  have hsd : s < d := by linarith
  let κ := min (s / 2) (min ((1 - s) / 2) ((d - s) / 2))
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hκs : κ ≤ s / 2 := min_le_left _ _
  have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : κ ≤ (d - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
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
  exact hSuper actual_epsilon_rates actual_endpoint_rates Submission.br3_discrete_high_low
    κ γ hκ hγ hR hA s d θ τ (by linarith) (by linarith) (by linarith)
    hd hgap hγs hθ hτ hτcap

private theorem lower_output {ρ t e e' c c' : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hcc : c' ≤ c) (he : e' ≤ e) :
    c' * ρ ^ (-(t + e')) * m ≤ c * ρ ^ (-(t + e)) * m := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcc (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
      (Real.rpow_nonneg hρ.le _) hc) (Nat.cast_nonneg m)

/-- The point-controlled branch uses the prepared core; a point excess
uses either the single-cap transfer or the supercritical cap failure.
The gain and tolerance are fixed before the block length. -/
theorem sparse_power_of_two_inputs (hCore : CorePreparedInput)
    (hSuper : SupercriticalInput) {γ s d : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2) :
    ∃ e η : ℝ, 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      SharpSoft.SparseRegularPower s d (((d + s) / 2 - γ) + e) η N := by
  classical
  have hBglobal := controlled_gain hCore hγ hbase
  obtain ⟨eB, heB, ψ, ηB, hψ, hηB, hB⟩ := hBglobal s d hs hs1 hd hgap hγs
  obtain ⟨τ, eW, ηW, hτ, hτcap, heW, hηW, hW⟩ :=
    planar_gain_of_global hγ hbase hBglobal hs hs1 hd hgap hγs hψ
  obtain ⟨eS, ηS, heS, hηS, hS⟩ :=
    supercritical_gain_of_global hSuper hγ hbase hs hs1 hd hgap hγs hψ hτ hτcap
  let e := min eB (min eW eS)
  let η := min ηB (min ηW ηS)
  have he : 0 < e := lt_min heB (lt_min heW heS)
  have hη : 0 < η := lt_min hηB (lt_min hηW hηS)
  have heB' : e ≤ eB := min_le_left _ _
  have heW' : e ≤ eW := (min_le_right _ _).trans (min_le_left _ _)
  have heS' : e ≤ eS := (min_le_right _ _).trans (min_le_right _ _)
  have hηB' : η ≤ ηB := min_le_left _ _
  have hηW' : η ≤ ηW := (min_le_right _ _).trans (min_le_left _ _)
  have hηS' : η ≤ ηS := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, η, he, hη, ?_⟩
  intro N hN
  obtain ⟨DB, cB, hDB, hcB, hBN⟩ := hB N hN
  obtain ⟨DW, cW, hDW, hcW, hWN⟩ := hW N hN
  obtain ⟨DS, cS, hDS, hcS, hSN⟩ := hS N hN
  let c := min cB (min cW cS)
  have hc : 0 < c := lt_min hcB (lt_min hcW hcS)
  have hcB' : c ≤ cB := min_le_left _ _
  have hcW' : c ≤ cW := (min_le_right _ _).trans (min_le_left _ _)
  have hcS' : c ≤ cS := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min DB (min DW DS), c, by positivity, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P hP hbox hsep hnc hPcap m T hm hT
    hmcap hregP hregT
  obtain ⟨hρDB, hρDW, hρDS⟩ : ρ < DB ∧ ρ < DW ∧ ρ < DS := by
    simpa only [lt_min_iff] using hρD
  have hcfg : Configuration ρ η s d P m T := ⟨hP, hbox, hsep, hnc, hm, hT⟩
  have hcap {v b z : ℝ} (hz : z ≤ ρ ^ (-b - η)) (hv : η ≤ v) :
      z ≤ ρ ^ (-b - v) := hz.trans
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  by_cases hprefix : ∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
      ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d
  · have hb := hBN ρ hρ hρDB hρ1 n hscale hprev q hq P m T
      (hcfg.weaken hρ hρ1.le hηB') (hcap hPcap hηB') (hcap hmcap hηB')
      hregP hregT hprefix
    exact (lower_output m hρ hρ1.le hcB.le hcB' heB').trans hb
  · have hexcess : ∃ k : ℕ, k ≤ n ∧ ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d <
        ((P.image (q k)).card : ℝ) := by
      push Not at hprefix
      exact hprefix
    by_cases hupper : ∀ a b : ℕ, a < b → b ≤ n → ∀ x ∈ P,
        ((P.image (q b)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) ≤
          ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
            ((P.image (q a)).card : ℝ) * (((T x).image (q 0)).card : ℝ)
    · have hw := hWN ρ hρ hρDW hρ1 n hscale hprev q hq P m T
        ⟨hcfg.weaken hρ hρ1.le hηW', hcap hPcap hηW', hcap hmcap hηW',
          hregP, hregT, hexcess, hupper⟩
      exact (lower_output m hρ hρ1.le hcW.le hcW' heW').trans hw
    · have hfail : ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ x ∈ P,
          ρ ^ (-τ) * ((2 : ℝ) ^ (N * (b - a))) ^ 2 *
              ((P.image (q a)).card : ℝ) * (((T x).image (q 0)).card : ℝ) <
            ((P.image (q b)).card : ℝ) * (((T x).image (q (b - a))).card : ℝ) := by
        push Not at hupper
        exact hupper
      have hs := hSN ρ hρ hρDS hρ1 n hscale hprev q hq P m T
        (hcfg.weaken hρ hρ1.le hηS') (hcap hPcap hηS') (hcap hmcap hηS')
        hregP hregT hexcess hfail
      exact (lower_output m hρ hρ1.le hcS.le hcS' heS').trans hs

/-- The complete soft recurrence now needs only the two independent
geometric engines o204 and o157. -/
theorem soft_core_of_two_inputs (hCore : CorePreparedInput)
    (hSuper : SupercriticalInput) : SharpSoft.SoftCore := by
  intro γ hγ hbase s d hs hs1 hsd hd hγd hγs
  by_cases hstrict : γ < (d - s) / 2
  · apply SharpSoft.gain_of_sparse_regular_power hs (by linarith)
      (hs.trans hsd) (by linarith)
    exact sparse_power_of_two_inputs hCore hSuper hγ hbase hs hs1 hd hstrict hγs
  · let κ := min (s / 2) (min ((1 - s) / 2) ((d - s) / 2))
    have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hκs : κ ≤ s / 2 := min_le_left _ _
    have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hκd : κ ≤ (d - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨e, he, h⟩ := SharpInputs.uniform_epsilon_raw_incidence hκ
    refine ⟨e / 2, half_pos he, rawIncidenceBound_iff.mpr ?_⟩
    exact (rawIncidenceBound_iff.mp
      (h s d (by linarith) (by linarith) (by linarith) hd.le)).mono (by linarith)

end Submission.Obl.br3_ren_wang.TwoCore
