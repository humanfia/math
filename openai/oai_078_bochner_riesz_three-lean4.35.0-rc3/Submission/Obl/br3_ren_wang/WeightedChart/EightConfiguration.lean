-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/EightConfiguration.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.RegularSource
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteThinning
import Submission.Obl.br3_ren_wang.WeightedChart.ThinNonconcentration
import Submission.Obl.br3_ren_wang.WeightedChart.EightBudgets
import Submission.Obl.br3_ren_wang.Supercritical.Tolerances

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- The actual rounded tube chart has sigma separation and incidence
error at most eight sigma. Finite residue thinning and the dominated
regularizer turn it into an exactly regular source at eight sigma, with
only the prescribed input loss and domination on the ORIGINAL atoms. -/
theorem exists_eight_chart_regularization {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (H : Finset Ω) (pt ln : Ω → Plane)
        (η s d : ℝ), 0 ≤ η → η ≤ 1 → H.Nonempty → (H.card : ℝ) ≤ σ ^ (-C) →
        (∀ y ∈ H.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ y' ∈ H.image pt, y ≠ y' → σ ≤ dist y y') →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (H.image (fun x => (pt x, ln x))) y,
          l ≠ l' → σ ≤ dist l l') →
        (∀ x ∈ H, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ 8 * σ) →
        (∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
          ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤
            σ ^ (-η) * r ^ d * H.card) →
        (∀ y ∈ H.image pt, ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
          ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
            σ ^ (-η) * r ^ s * (H.filter (fun x => pt x = y)).card) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ Supercritical.RegularSource (8 * σ) (η + τ) s d J n Q m W ∧
        Q ⊆ H.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ H.image (fun x => (pt x, ln x)) ∧
          K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        σ ^ τ * H.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-τ) * atomLaw H ω) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
          (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  obtain ⟨J, hJ, D₁, hD₁, hD₁1, hreg⟩ := exists_regular_chart_source
    (show 0 < 2 * C by positivity) (show 0 < τ / 2 by positivity)
  obtain ⟨D₂, hD₂, hD₂64, hbudget⟩ := exists_eight_chart_budgets hτ hτ1
  refine ⟨J, hJ, min (D₁ / 8) D₂, lt_min (by positivity) hD₂,
    (min_le_right _ _).trans (hD₂64.trans (by norm_num)), ?_⟩
  intro σ hσ hσD
  have hδ : 0 < 8 * σ := by positivity
  have hδD : 8 * σ < D₁ := by
    have hh := hσD.trans_le (min_le_left _ _)
    linarith
  have hδ1 : 8 * σ ≤ 1 := hδD.le.trans hD₁1
  have hσδ : σ ≤ 8 * σ := by linarith
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg (8 * σ) hδ hδD
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ H pt ln η s d hη hη1 hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  have hbud := hbudget σ hσ (hσD.le.trans (min_le_right _ _))
  obtain ⟨A, hAH, hA, hmassN, hrowN, hsepA, hlsepA⟩ :=
    exists_eight_separated_atoms H pt ln hσ hH hsep hlsep
  have hmass : (H.card : ℝ) ≤ 83521 * A.card := by exact_mod_cast hmassN
  have hrow : ∀ y ∈ A.image pt, ((H.filter (fun x => pt x = y)).card : ℝ) ≤
      83521 * (A.filter (fun x => pt x = y)).card := by
    intro y hy
    have hh := (hrowN y hy).trans (Nat.mul_le_mul_right _ (show 289 ≤ 83521 by norm_num))
    exact_mod_cast hh
  have hNC := weighted_counts_subset H A pt ln hσ (Real.rpow_nonneg hσ.le (-η))
    hAH hmass hrow hpoint hline
  have hcoef := hbud.1 η hη hη1
  have hcapA : (A.card : ℝ) ≤ (8 * σ) ^ (-(2 * C)) :=
    (Nat.cast_le.mpr (card_le_card hAH)).trans (hcap.trans (hbud.2.2.2 C hC))
  have hpoints : A.image pt ⊆ H.image pt := image_subset_image hAH
  have hrows (y : Plane) : row (A.image (fun x => (pt x, ln x))) y ⊆
      row (H.image (fun x => (pt x, ln x))) y := by
    intro l hl
    exact (mem_row _ _ _).mpr (image_subset_image hAH ((mem_row _ _ _).mp hl))
  have hpointA : ∀ (z : Plane) (r : ℝ), 8 * σ ≤ r → r ≤ 1 →
      ((A.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤
        (8 * σ) ^ (-(η + τ / 4)) * r ^ d * A.card := by
    intro z r hδr hr1
    exact (hNC.1 z r (hσδ.trans hδr) hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hδ.le.trans hδr) _))
        (Nat.cast_nonneg _))
  have hlineA : ∀ y ∈ A.image pt, ∀ (z : Plane) (r : ℝ), 8 * σ ≤ r → r ≤ 1 →
      ((A.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
        (8 * σ) ^ (-(η + τ / 4)) * r ^ s * (A.filter (fun x => pt x = y)).card := by
    intro y hy z r hδr hr1
    exact (hNC.2 y hy z r (hσδ.trans hδr) hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (hδ.le.trans hδr) _))
        (Nat.cast_nonneg _))
  obtain ⟨Q, m, K, W, q, hm, hK, hsrc, hQA, hpair, hret,
      hq0, hq1, hqdom, hqpair, hregQ, hregW⟩ :=
    hchoice A pt ln (η + τ / 4) s d hA hcapA
      (fun y hy => hbox y (hpoints hy)) hsepA
      (fun y hy l hl => hlbox y (hpoints hy) l (hrows y hl)) hlsepA
      (fun x hx => hinc x (hAH hx)) hpointA hlineA
  refine ⟨Q, m, K, W, q, hm, hK,
    hsrc.mono_eta hδ hδ1 (by linarith), hQA.trans hpoints,
    ?_, ?_, hq0, hq1, ?_, hqpair, hregQ, hregW⟩
  · intro y hy l hl
    have hh := hpair y hy l hl
    exact ⟨image_subset_image hAH hh.1,
      hh.2.trans (card_le_card (filter_subset_filter _ hAH))⟩
  · calc
      _ ≤ σ ^ τ * (83521 * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hσ.le _)
      _ = (83521 * σ ^ τ) * (A.card : ℝ) := by ring
      _ ≤ (8 * σ) ^ (τ / 2) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hbud.2.2.1 (Nat.cast_nonneg _)
      _ ≤ K * m * (Q.card : ℝ) := hret
  · intro ω
    calc
      _ ≤ (8 * σ) ^ (-(τ / 2)) * atomLaw A ω := hqdom ω
      _ ≤ (8 * σ) ^ (-(τ / 2)) * (83521 * atomLaw H ω) :=
        mul_le_mul_of_nonneg_left
          (atomLaw_le_of_retention H A hH hA hAH (by norm_num) hmass ω)
          (Real.rpow_nonneg hδ.le _)
      _ = (83521 * (8 * σ) ^ (-(τ / 2))) * atomLaw H ω := by ring
      _ ≤ σ ^ (-τ) * atomLaw H ω :=
        mul_le_mul_of_nonneg_right hbud.2.1 (atomLaw_nonneg H ω)

end Submission.Obl.br3_ren_wang.WeightedChart
