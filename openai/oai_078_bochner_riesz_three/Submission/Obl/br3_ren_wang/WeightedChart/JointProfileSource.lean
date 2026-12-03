-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/JointProfileSource.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.LargeSpreadSource
import Submission.Obl.br3_ren_wang.WeightedChart.PointProfileTransport

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Supercritical (RegularSource)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (incPairs mem_incPairs)
open scoped Classical

/-- One actual regularized chart inherits both complete original profiles.
The point caps belong to the selected event; the pencil caps keep their
larger ORIGINAL reference rows. All selection losses are explicit powers.
The clock and cutoff are chosen before the original sets and profiles. -/
theorem exists_regular_chart_with_both_profiles {C τ κ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (G F : Finset Ω) (pt ln : Ω → Plane) (H A : ℕ → ℝ),
        G.Nonempty → (G.card : ℝ) ≤ σ ^ (-C) → F ⊆ G →
        σ ^ κ * G.card ≤ (F.card : ℝ) →
        (∀ y ∈ G.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ y' ∈ G.image pt, y ≠ y' → σ ≤ dist y y') →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (G.image (fun x => (pt x, ln x))) y,
          l ≠ l' → σ ≤ dist l l') →
        (∀ x ∈ G, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ 8 * σ) →
        (∀ j ≤ n, ∀ b : Fin 2 → ℤ,
          ((F.filter (fun ω => blockGrid J j (pt ω) = b)).card : ℝ) ≤
            Real.exp (-H j) * F.card) →
        (∀ j ≤ n, 0 < A j) →
        (∀ j ≤ n, ∀ y ∈ G.image pt, ∀ z : Plane,
          ((G.filter (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
            A j * (G.filter (fun ω => pt ω = y)).card) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ RegularSource (8 * σ) 0 0 0 J n Q m W ∧ Q ⊆ G.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ G.image (fun x => (pt x, ln x)) ∧
          K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        σ ^ (τ + 2 * κ) * G.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤
          (386 * σ ^ (-(2 * κ))) * G.card) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-(τ + 2 * κ)) * atomLaw G ω) ∧
        (∀ ω, 0 < q ω → ω ∈ F) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) ∧
        (∀ j ≤ n, H j - (τ + 2 * κ) * Real.log (1 / σ) ≤
          Real.log ((Q.image (blockGrid J j)).card : ℝ)) ∧
        (∀ j ≤ n, ∀ y ∈ Q,
          -Real.log (A j) - (τ + 4 * κ) * Real.log (1 / σ) - Real.log 386 ≤
            Real.log (((W y).image (blockGrid J j)).card : ℝ)) := by
  classical
  obtain ⟨J, hJ, D, hD, hD1, hreg⟩ :=
    exists_regular_chart_of_large_subset_with_spread hC hτ hτ1 hκ
  refine ⟨J, hJ, D, hD, hD1, ?_⟩
  intro σ hσ hσD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg σ hσ hσD
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ G F pt ln H A hG hcap hFG hlarge hbox hsep hlbox hlsep hinc hpoint hA hball
  obtain ⟨Q, m, K, W, q, hm, hK, hsrc, hQG, hpair, hret, hspread,
      hq0, hq1, hqdom, hqF, hqpair⟩ :=
    hchoice G F pt ln hG hcap hFG hlarge hbox hsep hlbox hlsep hinc
  have hF : F.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Real.rpow_pos_of_pos hσ κ) (Nat.cast_pos.mpr hG.card_pos)).trans_le hlarge))
  have hdomF := domination_on_supported_subset G F hFG hF q
    (Real.rpow_nonneg hσ.le (-(τ + 2 * κ))) hqdom hqF
  have himage : incPairs Q W ⊆ univ.image (fun ω => (pt ω, ln ω)) := by
    intro e he
    obtain ⟨hy, hl⟩ := mem_incPairs.mp he
    obtain ⟨ω, hω, hωe⟩ := mem_image.mp (hpair e.1 hy e.2 hl).1
    exact mem_image.mpr ⟨ω, mem_univ _, hωe⟩
  refine ⟨Q, m, K, W, q, hm, hK, hsrc, hQG, hpair, hret, hspread,
    hq0, hq1, hqdom, hqF, hqpair, ?_, ?_⟩
  · intro j hj
    have hh := regular_point_profile_of_dominated_law F hF pt ln q hsrc hj
      (Real.rpow_pos_of_pos hσ (-(τ + 2 * κ))) (Real.exp_pos (-H j))
      (by intro e he; simpa only [Finset.mem_image] using himage he)
      hqpair hdomF (hpoint j hj)
    rw [Real.log_exp, Real.log_rpow hσ] at hh
    rw [one_div, Real.log_inv]
    linarith only [hh]
  · intro j hj y hy
    have hh := log_pencil_prefix_ge_of_original_ball_bound G pt ln hsrc hj hK
      (Real.rpow_pos_of_pos hσ (τ + 2 * κ))
      (mul_pos (by norm_num : (0 : ℝ) < 386) (Real.rpow_pos_of_pos hσ (-(2 * κ))))
      (hA j hj) (fun y hy l hl => (hpair y hy l hl).2) hret hspread
      (fun y hy z => hball j hj y (hQG hy) z) y hy
    rw [Real.log_rpow hσ, Real.log_mul (by norm_num : (386 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos hσ (-(2 * κ))).ne', Real.log_rpow hσ] at hh
    rw [one_div, Real.log_inv]
    linarith only [hh]

end Submission.Obl.br3_ren_wang.WeightedChart
