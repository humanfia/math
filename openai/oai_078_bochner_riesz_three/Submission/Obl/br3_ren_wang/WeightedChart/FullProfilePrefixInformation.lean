-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullProfilePrefixInformation.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullProfileSelection
import Submission.Obl.br3_ren_wang.WeightedChart.TubeSourceFamily
import Submission.Obl.br3_ren_wang.WeightedChart.NativeFamilyPrefixInformation
import Submission.Obl.br3_ren_wang.WeightedChart.CountBudgets
import Submission.Obl.br3_ren_wang.WeightedChart.DyadicTubeClock

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- The literal ORIGINAL full-profile tube estimate. All original event
selection, information binning, regular native sources, original law
mixture and information cancellation are constructed internally.
The result retains the ORIGINAL intermediate point prefix and returns
one old law, so further ordinary windows can be appended.
Tolerances and density powers precede BOTH grids; original block-size
rounding factors affect only the final original precision threshold. -/
theorem uniform_full_profile_prefix_information {γ sH sC β εH εP εF εbin : ℝ}
    (hγ : 0 < γ) (hsH : 0 < sH) (hsH1 : sH < 1)
    (hsC : 0 < sC) (hsC1 : sC < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hεH : 0 < εH) (hεP : 0 < εP) (hεF : 0 < εF) (hεbin : 0 < εbin) :
    let θ : ℝ := 1 / (32 * (⌊10 / εbin⌋₊ + 1 : ℕ))
    ∃ η ζH ηF : ℝ, 0 < η ∧ 0 < ζH ∧ 0 < ηF ∧
      ∀ C τ κ ℓ ηTail χ w : ℝ,
      0 < C → 0 < τ → τ ≤ 1 → 0 < κ → 0 < ℓ → 0 ≤ ηTail → 0 < χ → 0 ≤ w →
      5 ≤ ℓ * C → τ + 2 * κ < ζH → ηTail + χ ≤ ℓ * w → τ + 4 * κ + w < ηF →
      ∃ J : ℕ, 0 < J ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ σ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 → 0 < σ → ρ / 4 ≤ σ → σ ≤ ρ ^ ℓ →
      ∃ v : ℕ, mesh J v ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (v - 1) ∧
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → d ≤ 2 → Supercritical.Source ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (a₀ k qL t : ℕ),
      qL ≤ n → ρ ≤ mesh N qL → a₀ + k ≤ qL →
      ρ / (4 * twidth N a₀ k) ≤ σ → ρ ≤ twidth N a₀ k → t ≤ v → 8 * σ ≤ mesh J t →
      mesh N qL ≤ twidth N a₀ k * mesh J t →
      (∀ x ∈ P, ∀ j ≤ a₀,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sH * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ j ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N j) ^ sC * ((T x).image (blockGrid N j)).card) →
      (∀ x ∈ P, ∀ u : ℕ, k ≤ u → a₀ + u ≤ qL →
        (((T x).image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-ηTail) * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) →
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        originalWindowProfile N P (sC / 2 - γ) (chartParentLevel N a₀ k qL J j) k
      ∃ q : IΩ P T → ℝ, (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ (σ ^ (-(τ + 2 * κ)) / θ) * unif P m) ∧
        originalWindowProfile N P (sH / 2 - γ) 0 a₀ +
          inheritedWindowProfile J H (β / 2 - γ) 0 t -
          ((εH + εP + εbin) * Real.log (1 / ρ) + (τ + 2 * κ) * Real.log (1 / σ) +
            εF * Real.log (1 / (8 * σ)) + Real.log 2 + Real.log 16 +
            Real.log (σ ^ (-(τ + 2 * κ)) / θ) + Real.log 567) ≤
              Submission.Lib.BR3PacketFinite.Information.mutualInformation
                (Submission.Lib.BR3PacketFinite.Information.tableMeasure q)
                (lineLab P T) (cLab N qL P T) := by
  dsimp only
  let θ : ℝ := 1 / (32 * (⌊10 / εbin⌋₊ + 1 : ℕ))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨ηS, ζS, hηS, hζS, hselection⟩ :=
    uniform_full_profile_tube_selection_of_matched_tail hγ hsC hsC1 hbase hend hεP hεbin
  obtain ⟨ηH, ζH, ηF, hηH, hζH, hηF, hcountFamily⟩ :=
    uniform_native_family_prefix_information hγ hsH hsH1 hβ hβ1 hbase hend hεH hεF
  let η := min ηS (min ηH 1)
  have hη : 0 < η := lt_min hηS (lt_min hηH zero_lt_one)
  have hηS' : η ≤ ηS := min_le_left _ _
  have hηH' : η ≤ ηH := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, ζH, ηF, hη, hζH, hηF, ?_⟩
  intro C τ κ ℓ ηTail χ w hC hτ hτ1 hκ hℓ hηTail hχ hw hCℓ hDensity hTail hFine
  obtain ⟨J, hJ, Dreg, hDreg, _, hreg⟩ := exists_certified_tube_source_family hC hτ hτ1 hκ
  obtain ⟨Dmass, hDmass, hmass⟩ := exists_original_count_budgets
    hζS hχ hκ hℓ (show 0 ≤ τ + 2 * κ by positivity) hDensity hθ
  refine ⟨J, hJ, ?_⟩
  intro N hN
  obtain ⟨Dsel, hDsel, hselect⟩ := hselection N hN
  obtain ⟨Dhead, Dfine, hDhead, hDfine, hcount⟩ := hcountFamily N J hN hJ
  obtain ⟨Dangular, hDangular, hangular⟩ := exists_native_pencil_budget (β := β) N hw hTail hFine
  let Bσ := min (Dreg / 2) (min (Dfine / 16) (min Dangular (1 / 16)))
  have hBσ : 0 < Bσ := by dsimp only [Bσ]; positivity
  obtain ⟨Dscale, hDscale, hscaleSmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := ℓ) (B := Bσ) hℓ hBσ
  let Δ := min Dsel (min Dhead (min Dmass Dscale))
  have hΔ : 0 < Δ := by dsimp only [Δ]; positivity
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ σ hρ hρΔ hρ1 hσ hσlow hσhigh
  have hρDsel : ρ < Dsel := hρΔ.trans_le (min_le_left _ _)
  have hρDhead : ρ < Dhead := hρΔ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρDmass : ρ < Dmass := hρΔ.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρDscale : ρ ≤ Dscale := hρΔ.le.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hσB : σ ≤ Bσ := hσhigh.trans (hscaleSmall ρ hρ hρDscale)
  have hσReg : σ < Dreg := by
    have hh := hσB.trans (min_le_left _ _)
    linarith only [hh, hDreg]
  have hδ : 0 < 8 * σ := by positivity
  have hδFine : 8 * σ < Dfine := by
    have hh := hσB.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hh, hDfine]
  have hσAngular : σ ≤ Dangular := hσB.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ1 : 8 * σ < 1 := by
    have hh := hσB.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [hh]
  obtain ⟨v, hmesh, hprev, hconstruct⟩ := hreg σ hσ hσReg
  refine ⟨v, hmesh, hprev, ?_⟩
  intro n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ a₀ k qL t hqn hρq hlength
    hchart hwidth ht hδt hprefixFit hprefixHead hprefixCoarse htail
  haveI := hΩ
  let g := tubeObservation N a₀ k P T
  let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
  let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    originalWindowProfile N P (sC / 2 - γ) (chartParentLevel N a₀ k qL J j) k
  let A := fun j => (28 * ρ ^ (-ηTail) / ρ ^ χ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β
  have hbud := hmass ρ σ hρ hρDmass hρ1 hσ hσlow hσhigh
  have hlevelBudget : ((t : ℝ) + 1) * ρ ^ ζS ≤ θ := by
    have hh := hbud.2.2.2 J v hJ (by convert hprev using 1 <;> ring)
    exact (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.add_le_add_right ht 1) (Real.rpow_nonneg hρ.le _)).trans hh
  have hprefixSel : ∀ x ∈ P, ∀ j ≤ k,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηS) * (mesh N j) ^ sC * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    exact (hprefixCoarse x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηS']))
        (Real.rpow_nonneg (mesh_pos N j).le _)) (Nat.cast_nonneg _))
  have hAold : 1 ≤ ρ ^ (-ηTail) := by
    have hh : ρ ^ (0 : ℝ) ≤ ρ ^ (-ηTail) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηTail])
    simpa only [Real.rpow_zero] using hh
  obtain ⟨G, R, I, hRG, hRlarge, hGcard, hclass, hrows, hpoint, hball⟩ := hselect
    ρ hρ hρDsel hρ1 n hscale s₀ d P m T hs₀ hs₀1 hd (src.mono_eta hρ hρ1.le hηS') hΩ
    a₀ k J qL t σ β (ρ ^ (-ηTail)) (ρ ^ χ) κ hqn hρq hlength hσ hchart hwidth
    (by linarith only [hδt, hσ]) hβ.le hAold (Real.rpow_pos_of_pos hρ _) hbud.1 hbud.2.1
    hlevelBudget hprefixSel (by
      intro x hx j hj hbits
      exact htail x hx (pencilParentLevel N k J j)
        (pencilParentLevel_geometry (k := k) hN hbits).1
        (pencil_parent_le_original_terminal hN hlength hj hprefixFit))
  have hR : R.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos hθ (mul_pos (Nat.cast_pos.mpr src.cfg.1.card_pos)
      (Nat.cast_pos.mpr src.cfg.2.2.2.2.1))).trans_le hRlarge))
  have hGcap : (G.card : ℝ) ≤ σ ^ (-C) :=
    hGcard.trans ((original_incidence_count_le src hρ hρ1.le hη1 hs₀1 hd).trans
      (Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.LikelihoodBudget.point_cost
        hρ hρ1.le hσ hσhigh hC.le hCℓ))
  have hNativeBudget := hangular ρ σ hρ hρ1.le hσ hσAngular hσhigh
  obtain ⟨Q, m₁, W, qb, hcert⟩ := hconstruct N a₀ k ρ P T hΩ G R H A I
    (εP * Real.log (1 / ρ)) ηF β t hGcap hRG hwidth hchart
    (fun x hx l hl => (src.cfg.2.2.2.2.2 x hx).2.2.2.2 l hl)
    hηF.le hδ1.le ht hrows hpoint (by
      intro j hj
      dsimp only [A]
      have hr := mesh_pos J j
      positivity)
    (by
      intro b hb j hj y hy z
      exact hball b (image_subset_image hRG hb) j hj y z)
    (fun j hj => hNativeBudget J j)
  have hprefixH : ∀ x ∈ P, ∀ j ≤ a₀,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-ηH) * (mesh N j) ^ sH * ((T x).image (blockGrid N j)).card := by
    intro x hx j hj
    exact (hprefixHead x hx j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hηH']))
        (Real.rpow_nonneg (mesh_pos N j).le _)) (Nat.cast_nonneg _))
  have hfinal := hcount ρ σ hρ hρDhead hρ1 hδ hδFine hδ1 n v hscale hmesh s₀ d P m T
    hs₀ hs₀1 (src.regular.mono_eta hρ hρ1.le hηH') hΩ a₀ k qL t
    (by omega) (by omega) (hρq.trans (mesh_mono N (by omega))) ht hδt hprefixFit hprefixH
    R (σ ^ (-(τ + 2 * κ))) θ I (εbin * Real.log (1 / ρ))
      (εP * Real.log (1 / ρ) + Real.log 2 + (τ + 2 * κ) * Real.log (1 / σ))
    hR (Real.rpow_pos_of_pos hσ _) hθ hRlarge hbud.2.2.1 hclass
    H Q m₁ W qb (fun b hb => (hcert b hb).1)
    (fun b hb => (hcert b hb).2.2.2.2.2.2)
    (fun b hb => (hcert b hb).2.2.2.2.2.1)
    (fun b hb => (hcert b hb).2.1)
    (fun b hb => (hcert b hb).2.2.1)
    (fun b hb => (hcert b hb).2.2.2.1)
    (fun b hb => (hcert b hb).2.2.2.2.1)
  obtain ⟨q, hq, hq1, hdom, _hsupport, hinfo⟩ := hfinal
  refine ⟨q, hq, hq1, hdom, ?_⟩
  dsimp only [H, θ] at hinfo ⊢
  linarith only [hinfo]

end Submission.Obl.br3_ren_wang.WeightedChart
