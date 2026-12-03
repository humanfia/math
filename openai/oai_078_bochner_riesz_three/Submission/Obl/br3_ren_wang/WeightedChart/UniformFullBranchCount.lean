-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/UniformFullBranchCount.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformFullBranchPrefixInformation
import Submission.Obl.br3_ren_wang.WeightedChart.PrefixTailChain

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- The actual ORIGINAL union pays the full four-branch ordinary head
and coarse profiles, and the complete inherited fine profile. Every law,
restriction and chart is constructed internally. All pencil dimensions
range over the closed positive interval (0,1]. -/
theorem uniform_full_branch_count_small_error {γ sH sC β ε ℓ : ℝ}
    (hγ : 0 < γ) (hsH : 0 < sH) (hsH1 : sH ≤ 1)
    (hsC : 0 < sC) (hsC1 : sC ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) (hℓ : 0 < ℓ) :
    ∃ (η : ℝ) (J : ℕ), 0 < η ∧ 0 < J ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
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
          ρ ^ (-η) * (mesh N (u - k)) ^ β * ((T x).image (blockGrid N u)).card) →
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        fullOriginalWindowProfile N P sC γ (chartParentLevel N a₀ k qL J j) k
      Real.log (m : ℝ) + fullOriginalWindowProfile N P sH γ 0 a₀ +
        inheritedWindowProfile J H (β / 2 - γ) 0 t - ε * Real.log (1 / ρ) ≤
          Real.log ((P.biUnion T).card : ℝ) := by
  have heps : 0 < ε / 2 := by positivity
  obtain ⟨η, J, hη, hJ, hfamily⟩ :=
    uniform_full_branch_prefix_information_small_error hγ hsH hsH1 hsC hsC1 hβ hβ1
      hbase hend heps hℓ heps
  refine ⟨η, J, hη, hJ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ σ hρ hρΔ hρ1 hσ hσlow hσhigh
  obtain ⟨v, hmesh, hprev, hchoice⟩ := hchoice ρ σ hρ hρΔ hρ1 hσ hσlow hσhigh
  refine ⟨v, hmesh, hprev, ?_⟩
  intro n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ a₀ k qL t hqn hρq hlength
    hchart hwidth ht hδt hprefixFit hhead hcoarse htail
  haveI := hΩ
  obtain ⟨q, hq, hq1, hdom, hinfo⟩ := hchoice n hscale s₀ d P m T hs₀ hs₀1 hd src hΩ
    a₀ k qL t hqn hρq hlength hchart hwidth ht hδt hprefixFit hhead hcoarse htail
  have hcount := log_union_ge_of_original_prefix_information P T src.cfg.1 src.cfg.2.2.2.2.1
    (fun x hx => (src.cfg.2.2.2.2.2 x hx).1) q hq hq1
    (Real.rpow_pos_of_pos hρ _) hdom hinfo
  have hlog : Real.log (ρ ^ (-(ε / 2))) = ε / 2 * Real.log (1 / ρ) := by
    rw [Real.log_rpow hρ]
    simp only [one_div, Real.log_inv]
    ring
  rw [hlog] at hcount
  linarith only [hcount]

end Submission.Obl.br3_ren_wang.WeightedChart
