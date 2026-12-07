import Submission.Obl.br3_ren_wang.SharpSoftAssembly
import Submission.Obl.br3_ren_wang.SoftProfiles.ActualControlled
import Submission.Obl.br3_ren_wang.SoftProfiles.ActualCore
import Submission.Obl.br3_ren_wang.Supercritical.Tolerances

/-!
The sparse case split follows this LOT tree, o005/x0114, TwoCore.lean
(adapted there from o208/x0807, commit 813cab2ee76e). Here a direct
point-prefix excess gain supplies the entire excess case.
-/
set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.PointSourceAssembly

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open SoftProfiles
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
  (rawIncidenceBound_iff)

/-- A positive gain from an excess in the actual original point profile.
Both the gain and source tolerance precede the arbitrary original block size. -/
def PointPrefixPower (s d θ γ : ℝ) : Prop :=
  ∃ e η : ℝ, 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Supercritical.Source ρ η s d N n P m T →
      Supercritical.PointExcess ρ θ d N n P →
      c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ)

private theorem lower_output {ρ t e e' c c' : ℝ} (m : ℕ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hcc : c' ≤ c) (he : e' ≤ e) :
    c' * ρ ^ (-(t + e')) * m ≤ c * ρ ^ (-(t + e)) * m := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hcc (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
      (Real.rpow_nonneg hρ.le _) hc) (Nat.cast_nonneg m)

/-- The prepared core handles controlled point prefixes, and the actual
point-prefix gain handles their failure. Together they give the sparse
regular power required by the soft recurrence. -/
theorem sparse_power_of_point_prefix_gains {γ s d : ℝ}
    (hγ : 0 < γ) (hbase : SharpInputs.SoftWindow γ)
    (hs : 0 < s) (hs1 : s < 1) (hd : d < 2 - s)
    (hgap : γ < (d - s) / 2) (hγs : γ ≤ s / 2)
    (hGain : ∀ θ : ℝ, 0 < θ → PointPrefixPower s d θ γ) :
    ∃ e η : ℝ, 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      SharpSoft.SparseRegularPower s d (((d + s) / 2 - γ) + e) η N := by
  classical
  have hBglobal := controlled_gain actual_prepared_core hγ hbase
  obtain ⟨eB, heB, ψ, ηB, hψ, hηB, hB⟩ := hBglobal s d hs hs1 hd hgap hγs
  obtain ⟨eP, ηP, heP, hηP, hPfamily⟩ := hGain ψ hψ
  let e := min eB eP
  let η := min ηB ηP
  have he : 0 < e := lt_min heB heP
  have hη : 0 < η := lt_min hηB hηP
  have heB' : e ≤ eB := min_le_left _ _
  have heP' : e ≤ eP := min_le_right _ _
  have hηB' : η ≤ ηB := min_le_left _ _
  have hηP' : η ≤ ηP := min_le_right _ _
  refine ⟨e, η, he, hη, ?_⟩
  intro N hN
  obtain ⟨DB, cB, hDB, hcB, hBN⟩ := hB N hN
  obtain ⟨DP, cP, hDP, hcP, hPN⟩ := hPfamily N hN
  let c := min cB cP
  have hc : 0 < c := lt_min hcB hcP
  have hcB' : c ≤ cB := min_le_left _ _
  have hcP' : c ≤ cP := min_le_right _ _
  refine ⟨min DB DP, c, lt_min hDB hDP, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P hP hbox hsep hnc hPcap m T hm hT
    hmcap hregP hregT
  have hcfg : Configuration ρ η s d P m T := ⟨hP, hbox, hsep, hnc, hm, hT⟩
  have hcap {v b z : ℝ} (hz : z ≤ ρ ^ (-b - η)) (hv : η ≤ v) :
      z ≤ ρ ^ (-b - v) := hz.trans
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  by_cases hprefix : ∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
      ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d
  · have hb := hBN ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n hscale hprev q hq P m T
      (hcfg.weaken hρ hρ1.le hηB') (hcap hPcap hηB') (hcap hmcap hηB')
      hregP hregT hprefix
    exact (lower_output m hρ hρ1.le hcB.le hcB' heB').trans hb
  · have hexcess : ∃ k : ℕ, k ≤ n ∧ ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d <
        ((P.image (q k)).card : ℝ) := by
      push Not at hprefix
      exact hprefix
    have hqeq : q = blockGrid N := by
      funext k x i
      exact hq k x i
    subst q
    have src : Supercritical.Source ρ ηP s d N n P m T :=
      ⟨hcfg.weaken hρ hρ1.le hηP', hcap hPcap hηP', hcap hmcap hηP', hregP, hregT⟩
    have hp := hPN ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1 n hscale hprev P m T src hexcess
    exact (lower_output m hρ hρ1.le hcP.le hcP' heP').trans hp

/-- Closing the actual global point-prefix gain closes the full soft
recurrence, with the accepted prepared core supplied internally. -/
theorem soft_core_of_point_prefix_gains
    (hGain : ∀ γ : ℝ, 0 < γ → SharpInputs.SoftWindow γ →
      ∀ s d : ℝ, 0 < s → s < 1 → d < 2 - s →
      γ < (d - s) / 2 → γ ≤ s / 2 →
      ∀ θ : ℝ, 0 < θ → PointPrefixPower s d θ γ) : SharpSoft.SoftCore := by
  intro γ hγ hbase s d hs hs1 hsd hd hγd hγs
  by_cases hstrict : γ < (d - s) / 2
  · apply SharpSoft.gain_of_sparse_regular_power hs (by linarith)
      (hs.trans hsd) (by linarith)
    exact sparse_power_of_point_prefix_gains hγ hbase hs hs1 hd hstrict hγs
      (hGain γ hγ hbase s d hs hs1 hd hstrict hγs)
  · let κ := min (s / 2) (min ((1 - s) / 2) ((d - s) / 2))
    have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hκs : κ ≤ s / 2 := min_le_left _ _
    have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hκd : κ ≤ (d - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨e, he, h⟩ := SharpInputs.uniform_epsilon_raw_incidence hκ
    refine ⟨e / 2, half_pos he, rawIncidenceBound_iff.mpr ?_⟩
    exact (rawIncidenceBound_iff.mp
      (h s d (by linarith) (by linarith) (by linarith) hd.le)).mono (by linarith)

end Submission.Obl.br3_ren_wang.PointSourceAssembly
