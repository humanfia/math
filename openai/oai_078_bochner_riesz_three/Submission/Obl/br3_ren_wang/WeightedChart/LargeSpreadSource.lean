-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/LargeSpreadSource.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartRegular/LargeSpreadSource.lean.
-- Original attribution and proof retained; owned namespaces/imports adapted.
import Submission.Obl.br3_ren_wang.WeightedChart.EightSpreadSource
import Submission.Obl.br3_ren_wang.WeightedChart.DenseSubset
import Submission.Obl.br3_ren_wang.WeightedChart.PencilTransport

/-!
An arbitrary large event in a tube can be regularized while retaining
the ORIGINAL point-row spread. The same chart then inherits all old
conditional pencil profile bounds through PencilTransport. No affine
pencil profile or positive global tail dimension is assumed.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_ren_wang.Supercritical (RegularSource)
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open scoped Classical

/-- Actual regularization of a large original event, with enough
original count data to transfer BOTH complete profiles afterwards. -/
theorem exists_regular_chart_of_large_subset_with_spread {C τ κ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (G F : Finset Ω) (pt ln : Ω → Plane),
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
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) := by
  classical
  obtain ⟨J, hJ, D₁, hD₁, hD₁1, hreg⟩ := exists_eight_regular_chart_with_spread hC hτ hτ1
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := κ) (B := 1 / 2) hκ (by norm_num)
  refine ⟨J, hJ, min D₁ D₂, lt_min hD₁ hD₂,
    (min_le_left _ _).trans hD₁1, ?_⟩
  intro σ hσ hσD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg σ hσ (hσD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ G F pt ln hG hcap hFG hlarge hbox hsep hlbox hlsep hinc
  have hσpow : σ ^ κ ≤ 1 / 2 := hsmall σ hσ (hσD.le.trans (min_le_right _ _))
  let β := σ ^ κ / 2
  have hβ : 0 < β := by dsimp only [β]; positivity
  obtain ⟨H, hHF, hH, hretH, hrowsH⟩ := exists_row_retained_subset G F hFG hG pt hβ.le
    (show β < σ ^ κ by dsimp only [β]; linarith [Real.rpow_pos_of_pos hσ κ]) hlarge
  have hHG : H ⊆ G := hHF.trans hFG
  have hpow : σ ^ (2 * κ) ≤ β := by
    rw [show 2 * κ = κ + κ by ring, Real.rpow_add hσ]
    dsimp only [β]
    nlinarith only [hσpow, Real.rpow_nonneg hσ.le κ]
  have hretH' : σ ^ (2 * κ) * G.card ≤ (H.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (by
      convert hretH using 1; dsimp only [β]; ring)
  have hmass : (G.card : ℝ) ≤ σ ^ (-(2 * κ)) * H.card := by
    have hh := mul_le_mul_of_nonneg_left hretH' (Real.rpow_nonneg hσ.le (-(2 * κ)))
    simpa only [← mul_assoc, ← Real.rpow_add hσ, neg_add_cancel, Real.rpow_zero, one_mul] using hh
  have hrow : ∀ y ∈ H.image pt, ((G.filter (fun x => pt x = y)).card : ℝ) ≤
      σ ^ (-(2 * κ)) * (H.filter (fun x => pt x = y)).card := by
    intro y hy
    have hh := (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans (hrowsH y hy)
    have hd := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hσ.le (-(2 * κ)))
    simpa only [← mul_assoc, ← Real.rpow_add hσ, neg_add_cancel, Real.rpow_zero, one_mul] using hd
  have hpointH : H.image pt ⊆ G.image pt := image_subset_image hHG
  have hrows (y : Plane) : row (H.image (fun x => (pt x, ln x))) y ⊆
      row (G.image (fun x => (pt x, ln x))) y := by
    intro l hl
    exact (mem_row _ _ _).mpr (image_subset_image hHG ((mem_row _ _ _).mp hl))
  obtain ⟨Q, m, K, W, q, hm, hK, hsrc, hQH, hpair, hret,
      hspread, hq0, hq1, hqdom, hqpair⟩ := hchoice H pt ln hH
        ((Nat.cast_le.mpr (card_le_card hHG)).trans hcap)
        (fun y hy => hbox y (hpointH hy))
        (fun y hy y' hy' hne => hsep y (hpointH hy) y' (hpointH hy') hne)
        (fun y hy l hl => hlbox y (hpointH hy) l (hrows y hl))
        (fun y hy l hl l' hl' hne => hlsep y (hpointH hy) l (hrows y hl) l' (hrows y hl') hne)
        (fun ω hω => hinc ω (hHG hω))
  refine ⟨Q, m, K, W, q, hm, hK, hsrc, hQH.trans hpointH, ?_, ?_, ?_,
    hq0, hq1, ?_, ?_, hqpair⟩
  · intro y hy l hl
    have hh := hpair y hy l hl
    exact ⟨image_subset_image hHG hh.1,
      hh.2.trans (card_le_card (filter_subset_filter _ hHG))⟩
  · calc
      _ = σ ^ τ * (σ ^ (2 * κ) * G.card) := by rw [← mul_assoc, ← Real.rpow_add hσ]
      _ ≤ σ ^ τ * H.card := mul_le_mul_of_nonneg_left hretH' (Real.rpow_nonneg hσ.le _)
      _ ≤ _ := hret
  · intro y hy
    calc
      _ ≤ Q.card * (σ ^ (-(2 * κ)) * (H.filter (fun x => pt x = y)).card) :=
        mul_le_mul_of_nonneg_left (hrow y (hQH hy)) (Nat.cast_nonneg _)
      _ = σ ^ (-(2 * κ)) * (Q.card * ((H.filter (fun x => pt x = y)).card : ℝ)) := by ring
      _ ≤ σ ^ (-(2 * κ)) * (386 * H.card) :=
        mul_le_mul_of_nonneg_left (hspread y hy) (Real.rpow_nonneg hσ.le _)
      _ ≤ σ ^ (-(2 * κ)) * (386 * G.card) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hσ.le _)
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hHG)) (by norm_num)
      _ = _ := by ring
  · intro ω
    calc
      _ ≤ σ ^ (-τ) * atomLaw H ω := hqdom ω
      _ ≤ σ ^ (-τ) * (σ ^ (-(2 * κ)) * atomLaw G ω) :=
        mul_le_mul_of_nonneg_left (atomLaw_le_of_retention G H hG hH hHG (by positivity) hmass ω)
          (Real.rpow_nonneg hσ.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hσ]; congr 1; ring
  · intro ω hω
    by_contra hn
    have hnH : ω ∉ H := fun h => hn (hHF h)
    have hz : atomLaw H ω = 0 := by simp only [atomLaw, hnH, ite_false]
    have hh := hqdom ω
    rw [hz, mul_zero] at hh
    exact (not_lt_of_ge hh) hω

end Submission.Obl.br3_ren_wang.WeightedChart
