-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/EightSpreadSource.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartRegular/EightSpreadSource.lean.
-- Original attribution and proof retained; owned namespaces/imports adapted.
import Submission.Obl.br3_ren_wang.WeightedChart.SpreadSource
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteThinning
import Submission.Obl.br3_ren_wang.WeightedChart.EightBudgets

/-!
Actual eight-width tube charts, regularized with no fixed point or
pencil exponent. The original row-spread certificate is retained with
an absolute constant, so arbitrary old conditional pencil profiles can
be transported after this SAME chart has been constructed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_ren_wang.Supercritical (RegularSource)
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open scoped Classical

/-- Eight-width charts yield genuine regular configurations with the
old point-row spread, total retention and original-atom probability law.
No single pencil nonconcentration exponent is required as input. -/
theorem exists_eight_regular_chart_with_spread {C τ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (G : Finset Ω) (pt ln : Ω → Plane),
        G.Nonempty → (G.card : ℝ) ≤ σ ^ (-C) →
        (∀ y ∈ G.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ y' ∈ G.image pt, y ≠ y' → σ ≤ dist y y') →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (G.image (fun x => (pt x, ln x))) y,
          l ≠ l' → σ ≤ dist l l') →
        (∀ x ∈ G, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ 8 * σ) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ RegularSource (8 * σ) 0 0 0 J n Q m W ∧ Q ⊆ G.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ G.image (fun x => (pt x, ln x)) ∧
          K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        σ ^ τ * G.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤ 386 * G.card) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-τ) * atomLaw G ω) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) := by
  classical
  obtain ⟨J, hJ, D₁, hD₁, hD₁1, hreg⟩ := exists_regular_chart_with_spread
    (show 0 < 2 * C by positivity) (show 0 < τ / 2 by positivity)
  obtain ⟨D₂, hD₂, hD₂64, hbudget⟩ := exists_eight_chart_budgets hτ hτ1
  refine ⟨J, hJ, min (D₁ / 8) D₂, lt_min (by positivity) hD₂,
    (min_le_right _ _).trans (hD₂64.trans (by norm_num)), ?_⟩
  intro σ hσ hσD
  have hδ : 0 < 8 * σ := by positivity
  have hδD : 8 * σ < D₁ := by
    have hh := hσD.trans_le (min_le_left _ _)
    linarith
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg (8 * σ) hδ hδD
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ G pt ln hG hcap hbox hsep hlbox hlsep hinc
  obtain ⟨A, hAG, hA, hmassN, hrowN, hsepA, hlsepA⟩ :=
    exists_eight_separated_atoms G pt ln hσ hG hsep hlsep
  have hmass : (G.card : ℝ) ≤ 83521 * A.card := by exact_mod_cast hmassN
  have hbud := hbudget σ hσ (hσD.le.trans (min_le_right _ _))
  have hcapA : (A.card : ℝ) ≤ (8 * σ) ^ (-(2 * C)) :=
    (Nat.cast_le.mpr (card_le_card hAG)).trans (hcap.trans (hbud.2.2.2 C hC))
  have hpoints : A.image pt ⊆ G.image pt := image_subset_image hAG
  have hrows (y : Plane) : row (A.image (fun x => (pt x, ln x))) y ⊆
      row (G.image (fun x => (pt x, ln x))) y := by
    intro l hl
    exact (mem_row _ _ _).mpr (image_subset_image hAG ((mem_row _ _ _).mp hl))
  obtain ⟨Q, m, K, W, q, hm, hK, hsrc, hQA, hpair, hret,
      hspread, hq0, hq1, hqdom, hqpair⟩ := hchoice A pt ln hA hcapA
        (fun y hy => hbox y (hpoints hy)) hsepA
        (fun y hy l hl => hlbox y (hpoints hy) l (hrows y hl)) hlsepA
        (fun ω hω => hinc ω (hAG hω))
  refine ⟨Q, m, K, W, q, hm, hK, hsrc, hQA.trans hpoints, ?_, ?_, ?_, hq0, hq1, ?_, hqpair⟩
  · intro y hy l hl
    have hh := hpair y hy l hl
    exact ⟨image_subset_image hAG hh.1,
      hh.2.trans (card_le_card (filter_subset_filter _ hAG))⟩
  · calc
      _ ≤ σ ^ τ * (83521 * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hσ.le _)
      _ = (83521 * σ ^ τ) * (A.card : ℝ) := by ring
      _ ≤ (8 * σ) ^ (τ / 2) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right hbud.2.2.1 (Nat.cast_nonneg _)
      _ ≤ K * m * (Q.card : ℝ) := hret
  · intro y hy
    have hr : ((G.filter (fun ω => pt ω = y)).card : ℝ) ≤
        289 * (A.filter (fun ω => pt ω = y)).card := by exact_mod_cast hrowN y (hQA hy)
    have hG' : (A.card : ℝ) ≤ G.card := Nat.cast_le.mpr (card_le_card hAG)
    have h₁ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg Q.card)
    have h₂ := mul_le_mul_of_nonneg_left (hspread y hy) (show (0 : ℝ) ≤ 289 by norm_num)
    nlinarith only [h₁, h₂, hG', Nat.cast_nonneg (α := ℝ) G.card]
  · intro ω
    calc
      _ ≤ (8 * σ) ^ (-(τ / 2)) * atomLaw A ω := hqdom ω
      _ ≤ (8 * σ) ^ (-(τ / 2)) * (83521 * atomLaw G ω) :=
        mul_le_mul_of_nonneg_left
          (atomLaw_le_of_retention G A hG hA hAG (by norm_num) hmass ω)
          (Real.rpow_nonneg hδ.le _)
      _ = (83521 * (8 * σ) ^ (-(τ / 2))) * atomLaw G ω := by ring
      _ ≤ σ ^ (-τ) * atomLaw G ω :=
        mul_le_mul_of_nonneg_right hbud.2.1 (atomLaw_nonneg G ω)

end Submission.Obl.br3_ren_wang.WeightedChart
