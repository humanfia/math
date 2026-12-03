-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/UniformIntegerTubeCount.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformFullBranchCount
import Submission.Obl.br3_ren_wang.WeightedChart.FullIntegerTubeCost

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- One ALL-NATURAL-cut tube gain gives a count of the ORIGINAL union.
The allowance precedes the original block size and every source, scalar
profile and window. Dyadic chart scales, native block sizes, laws,
retained events and all integer-clock errors are constructed internally.
The fine pencil certificate is needed only on the selected point horizon. -/
theorem uniform_integer_tube_count {γ sH sC β ε ℓ : ℝ}
    (hγ : 0 < γ) (hsH : 0 < sH) (hsH1 : sH ≤ 1)
    (hsC : 0 < sC) (hsC1 : sC ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hℓ : 0 < ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → d ≤ 2 → Supercritical.Source ρ η s₀ d N n P m T →
      ∀ a k qL : ℕ, qL ≤ n → ρ ≤ mesh N qL → a + k ≤ qL →
      ℓ * Real.log (1 / ρ) ≤ ((qL : ℝ) - a - k) * ((N : ℝ) * Real.log 2) →
      (∀ x ∈ P, ∀ j ≤ a,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sH * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sC * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ u : ℕ, k ≤ u → a + u ≤ qL →
        (((T x).image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) →
      ∀ (h : ℕ → ℝ) (C G : ℝ),
      (∀ j ≤ qL, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ qL →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        G ≤ fullIntegerBallCost h sH sC γ (β / 2 - γ) qL a k oP oQ u v p q r z) →
      Real.log (m : ℝ) + ((N : ℝ) * Real.log 2) * G - ε * Real.log (1 / ρ) ≤
        Real.log ((P.biUnion T).card : ℝ) := by
  have heps : 0 < ε / 2 := half_pos hε
  obtain ⟨η, J, hη, hJ, hfamily⟩ := uniform_full_branch_count_small_error
    hγ hsH hsH1 hsC hsC1 hβ hβ1 hbase hend heps hℓ
  obtain ⟨Dscale, hDscale, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ℓ) (B := 1 / 16) hℓ (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Dcount, hDcount, hchoice⟩ := hfamily N hN
  let E : ℝ := 3 * J + 1
  let K : ℝ := ((|β / 2 - γ| + 1) * N + E) * Real.log 2
  obtain ⟨Dclock, hDclock, hclock⟩ :=
    Submission.Lib.BR3Transport.exists_precision_threshold (C := K) heps
  refine ⟨min Dcount (min Dscale Dclock), lt_min hDcount (lt_min hDscale hDclock), ?_⟩
  intro ρ hρ hρD hρ1 n hscale s₀ d P m T hs₀ hs₀1 hd src a k qL
    hqn hρq hfit hdepth hhead hcoarse htail h C G hmatch hgain
  have hρCount : ρ < Dcount := hρD.trans_le (min_le_left _ _)
  have hρScale : ρ ≤ Dscale := hρD.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρClock : ρ < Dclock := hρD.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  let σ := tubeClockScale N a k qL
  obtain ⟨hσ, hρσ, hchart, hwidth⟩ := tubeClockScale_geometry hρ hρq hfit
  have hσhigh : σ ≤ ρ ^ ℓ := tubeClockScale_le_rpow hρ hfit hdepth
  have hσsmall : σ ≤ 1 / 16 := hσhigh.trans (hsmall ρ hρ hρScale)
  have hσlow : ρ / 4 ≤ σ := by linarith only [hρσ, hρ.le]
  obtain ⟨v, hmesh, hprev, hsource⟩ :=
    hchoice ρ σ hρ hρCount hρ1 hσ hσlow hσhigh
  have hprev' : 2 * σ < mesh J (v - 1) := by linarith only [hprev]
  have hresolved : 8 * σ ≤ mesh J (v - 3) :=
    native_reserved_endpoint_resolved hJ (by linarith only [hσsmall]) hprev'
  have hfitNative : σ ≤ mesh J (v - 3) := by linarith only [hresolved, hσ.le]
  have hrecovery : mesh N qL ≤ twidth N a k * mesh J (v - 3) := by
    simpa only [one_mul] using tubeClockScale_recovery_fit hfit hfitNative
  have hbits : N * (qL - (a + k)) ≤ J * (v - 3) + 3 * J + 1 :=
    native_reserved_endpoint_bits (by
      change mesh J v ≤ 2 * mesh N (qL - (a + k))
      dsimp only [σ, tubeClockScale] at hmesh
      linarith only [hmesh])
  have hendClock : (N : ℝ) * (qL - (a + k) : ℕ) ≤ (J : ℝ) * (v - 3 : ℕ) + E := by
    dsimp only [E]
    exact_mod_cast hbits
  have hprofile := full_integer_gain_realizes_original_profiles hN hfit hfitNative P h
    hendClock hmatch hgain
  haveI := incΩ_nonempty src.cfg.1 src.cfg.2.2.2.2.1
    (fun x hx => (src.cfg.2.2.2.2.2 x hx).1)
  have hcount := hsource n hscale s₀ d P m T hs₀ hs₀1 hd src inferInstance
    a k qL (v - 3) hqn hρq hfit hchart hwidth (Nat.sub_le _ _) hresolved hrecovery
    hhead hcoarse htail
  have hclockError : K ≤ ε / 2 * Real.log (1 / ρ) :=
    ((div_lt_iff₀ hlog).mp (hclock ρ hρ (lt_min hρClock hρ1))).le
  dsimp only [K] at hclockError
  dsimp only at hcount
  linarith only [hcount, hprofile, hclockError]

end Submission.Obl.br3_ren_wang.WeightedChart
