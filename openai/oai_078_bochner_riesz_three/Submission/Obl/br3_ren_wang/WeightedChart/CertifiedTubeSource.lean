-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/CertifiedTubeSource.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.ActualJointProfileSource
import Submission.Obl.br3_ren_wang.Supercritical.Tolerances

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Supercritical (RegularSource)
open SupercriticalChart.Chart
open scoped Classical

/-- The literal retained point-prefix caps and original-reference pencil
ball caps produce a certified native chart on the SAME old atom law.
Only the selected resolved levels need nontrivial caps. Unselected levels
use their automatic whole-set bounds. -/
theorem exists_certified_actual_tube_source {C τ κ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ (N a k : ℕ) (ρ : ℝ) (P : Finset Plane),
      ∀ {Ω : Type} [Fintype Ω] (G F : Finset Ω) (oldPt oldLn : Ω → Plane)
        (H A : ℕ → ℝ) (I E η β : ℝ) (t : ℕ),
        G.Nonempty → (G.card : ℝ) ≤ σ ^ (-C) → F ⊆ G →
        σ ^ κ * G.card ≤ (F.card : ℝ) →
        ρ ≤ twidth N a k → ρ / (4 * twidth N a k) ≤ σ →
        (∀ ω ∈ G, oldPt ω ∈ P) →
        (∀ ω ∈ G, |residual (oldPt ω) (oldLn ω)| ≤ ρ) →
        0 ≤ η → 8 * σ ≤ 1 → t ≤ n →
      let pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
      let ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
      (∀ j ≤ t, ∀ b : Fin 2 → ℤ,
        ((F.filter (fun ω => blockGrid J j (pt ω) = b)).card : ℝ) ≤
          2 * Real.exp (-(H j - I - E)) * F.card) →
      (∀ j ≤ t, 0 < A j) →
      (∀ j ≤ t, ∀ y ∈ G.image pt, ∀ z : Plane,
        ((G.filter (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
          A j * (G.filter (fun ω => pt ω = y)).card) →
      (∀ j ≤ t, 16 * ((386 * σ ^ (-(2 * κ))) * A j / σ ^ (τ + 2 * κ)) ≤
        (8 * σ) ^ (-η) * (mesh J j) ^ β) →
      ∃ (Q : Finset Plane) (m : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        RegularSource (8 * σ) η 0 0 J n Q m W ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-(τ + 2 * κ)) * atomLaw F ω) ∧
        (∀ ω, 0 < q ω → ω ∈ F) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) ∧
        (∀ j ≤ t, H j - I - (E + Real.log 2 + (τ + 2 * κ) * Real.log (1 / σ)) ≤
          Real.log ((Q.image (blockGrid J j)).card : ℝ)) ∧
        (∀ y ∈ Q, ∀ j ≤ t,
          (((W y).image (blockGrid J 0)).card : ℝ) ≤
            (8 * σ) ^ (-η) * (mesh J j) ^ β * ((W y).image (blockGrid J j)).card) := by
  obtain ⟨J, hJ, D, hD, hD1, hfamily⟩ :=
    exists_actual_tube_source_with_both_profiles hC hτ hτ1 hκ
  refine ⟨J, hJ, D, hD, hD1, ?_⟩
  intro σ hσ hσD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hfamily σ hσ hσD
  refine ⟨n, hscale, hprev, ?_⟩
  intro N a k ρ P Ω _ G F oldPt oldLn H A I E η β t hG hcard hFG hlarge
    hwidth hchart hpt hinc hη hδ1 ht
  dsimp only
  intro hpoint hA hball hbudget
  let pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
  let ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
  let H₀ := fun j => if j ≤ t then H j - I - E - Real.log 2 else 0
  let A₀ := fun j => if j ≤ t then A j else 1
  have hpoint₀ : ∀ j ≤ n, ∀ b : Fin 2 → ℤ,
      ((F.filter (fun ω => blockGrid J j (pt ω) = b)).card : ℝ) ≤
        Real.exp (-H₀ j) * F.card := by
    intro j hj b
    by_cases hjt : j ≤ t
    · have he : Real.exp (-H₀ j) = 2 * Real.exp (-(H j - I - E)) := by
        dsimp only [H₀]
        rw [if_pos hjt]
        have ha : -(H j - I - E - Real.log 2) = Real.log 2 + -(H j - I - E) := by ring
        rw [ha, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [he]
      exact hpoint j hjt b
    · simp only [H₀, if_neg hjt, neg_zero, Real.exp_zero, one_mul]
      exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have hA₀ : ∀ j ≤ n, 0 < A₀ j := by
    intro j hj
    by_cases hjt : j ≤ t
    · simpa only [A₀, if_pos hjt] using hA j hjt
    · simp only [A₀, if_neg hjt]; norm_num
  have hball₀ : ∀ j ≤ n, ∀ y ∈ G.image pt, ∀ z : Plane,
      ((G.filter (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
        A₀ j * (G.filter (fun ω => pt ω = y)).card := by
    intro j hj y hy z
    by_cases hjt : j ≤ t
    · simpa only [A₀, if_pos hjt] using hball j hjt y hy z
    · simp only [A₀, if_neg hjt, one_mul]
      exact Nat.cast_le.mpr (card_le_card (by
        intro ω hω
        exact mem_filter.mpr ⟨(mem_filter.mp hω).1, (mem_filter.mp hω).2.1⟩))
  obtain ⟨Q, m, K, W, q, hm, hK, src, hQ, hpair, hret, hspread,
      hq, hq1, hqdom, hsupport, hpush, hpointQ, _⟩ :=
    hchoice N a k ρ P G F oldPt oldLn H₀ A₀ hG hcard hFG hlarge hwidth hchart hpt hinc
      hpoint₀ hA₀ hball₀
  have hF : F.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((mul_pos (Real.rpow_pos_of_pos hσ κ) (Nat.cast_pos.mpr hG.card_pos)).trans_le hlarge))
  refine ⟨Q, m, W, q, src.mono_eta (by positivity) hδ1 hη, hq, hq1,
    domination_on_supported_subset G F hFG hF q (Real.rpow_nonneg hσ.le _) hqdom hsupport,
    hsupport, hpush, ?_, ?_⟩
  · intro j hj
    have hh := hpointQ j (hj.trans ht)
    simp only [H₀, if_pos hj] at hh
    linarith only [hh]
  · exact pencil_prefix_certificate_of_original_ball_bounds G pt ln src ht hK
      (Real.rpow_pos_of_pos hσ _) (by positivity) A (fun j hj => (hA j hj).le)
      (fun y hy l hl => (hpair y hy l hl).2) hret hspread
      (fun j hj y hy z => hball j hj y (hQ hy) z) hbudget

end Submission.Obl.br3_ren_wang.WeightedChart
