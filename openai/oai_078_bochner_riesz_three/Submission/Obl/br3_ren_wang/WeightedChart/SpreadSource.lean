-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/SpreadSource.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0826, commit 028dcf8400f2aa2126ef54c04435bef51b4b8bda.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartRegular/SpreadSource.lean.
-- Original attribution and proof retained; owned namespaces/imports adapted.
import Submission.Obl.br3_ren_wang.WeightedChart.RegularConfiguration
import Submission.Obl.br3_ren_wang.WeightedChart.AtomLaw
import Submission.Obl.br3_ren_wang.Supercritical.Model

/-!
Keep the original point-fibre spread certificate of the ACTUAL chart
graph regularizer. Both zero-dimensional Frostman conditions are automatic;
all substantive point and pencil profile bounds can be inherited later,
at every scale, through the original count certificates.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_ren_wang.Supercritical (RegularSource)
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open scoped Classical

/-- Genuine regular chart configurations can be constructed before any
point or pencil exponent is chosen. The original row spread, pair floor,
total retention and exact old-atom probability pushforward are retained. -/
theorem exists_regular_chart_with_spread {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        mesh J n ≤ δ / 4 ∧ δ / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (G : Finset Ω) (pt ln : Ω → Plane),
        G.Nonempty → (G.card : ℝ) ≤ δ ^ (-C) →
        (∀ y ∈ G.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ y' ∈ G.image pt, y ≠ y' → δ ≤ dist y y') →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ G.image pt, ∀ l ∈ row (G.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (G.image (fun x => (pt x, ln x))) y,
          l ≠ l' → δ ≤ dist l l') →
        (∀ x ∈ G, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ δ) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ RegularSource δ 0 0 0 J n Q m W ∧ Q ⊆ G.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ G.image (fun x => (pt x, ln x)) ∧
          K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        δ ^ τ * G.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤
          (4 / 3 : ℝ) * G.card) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ δ ^ (-τ) * atomLaw G ω) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) := by
  classical
  obtain ⟨J, hJ, D₁, hD₁, hD₁1, hgraph⟩ :=
    exists_regular_chart_graph hC (show 0 < τ / 10 by positivity)
  obtain ⟨D₂, hD₂, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      (a := τ / 2) (B := 1 / 4) (by positivity) (by norm_num)
  refine ⟨J, hJ, min D₁ D₂, lt_min hD₁ hD₂,
    (min_le_left _ _).trans hD₁1, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hgraph δ hδ (hδD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ G pt ln hG hcap hbox hsep hlbox hlsep hinc
  obtain ⟨Q, m, K, W, hQ, hQG, hm, hK, hW, hret0, hspread, hregQ, hregW⟩ :=
    hchoice G pt ln hG hcap hbox hsep hlbox hlsep
  have hpow : δ ^ (τ / 2) ≤ 1 / 4 :=
    hsmall δ hδ (hδD.le.trans (min_le_right _ _))
  rw [show 5 * (τ / 10) = τ / 2 by ring] at hret0
  have hretθ : (δ ^ (τ / 2) / 4) * G.card ≤ K * m * (Q.card : ℝ) := by
    nlinarith only [hret0]
  have hpowτ : δ ^ τ ≤ δ ^ (τ / 2) / 4 := by
    calc
      _ = δ ^ (τ / 2) * δ ^ (τ / 2) := by rw [← Real.rpow_add hδ]; congr 1; ring
      _ ≤ δ ^ (τ / 2) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hδ.le _)
      _ = _ := by ring
  have hret := (mul_le_mul_of_nonneg_right hpowτ (Nat.cast_nonneg G.card)).trans hretθ
  have hsrc : RegularSource δ 0 0 0 J n Q m W := by
    refine ⟨⟨hQ, (fun y hy => hbox y (hQG hy)),
      (fun y hy y' hy' hne => hsep y (hQG hy) y' (hQG hy') hne), ?_, hm, ?_⟩,
      hregQ, hregW⟩
    · intro z r _ _
      simpa only [neg_zero, Real.rpow_zero, mul_one, one_mul] using
        (Nat.cast_le.mpr (card_filter_le Q (fun x => dist x z ≤ r)) :
          ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ Q.card)
    · intro y hy
      have hrow : W y ⊆ row (G.image (fun x => (pt x, ln x))) y := by
        intro l hl
        exact (mem_row _ _ _).mpr ((hW y hy).2 l hl).1
      refine ⟨(hW y hy).1, (fun l hl => hlbox y (hQG hy) l (hrow hl)),
        (fun l hl l' hl' hne => hlsep y (hQG hy) l (hrow hl) l' (hrow hl') hne), ?_, ?_⟩
      · intro z r _ _
        simpa only [neg_zero, Real.rpow_zero, mul_one, one_mul] using
          (Nat.cast_le.mpr (card_filter_le (W y) (fun l => dist l z ≤ r)) :
            (((W y).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ (W y).card)
      · intro l hl
        obtain ⟨ω, hω, he⟩ := mem_image.mp ((hW y hy).2 l hl).1
        have hpt : pt ω = y := congrArg Prod.fst he
        have hln : ln ω = l := congrArg Prod.snd he
        simpa only [hpt, hln] using hinc ω hω
  let E := graph Q W
  have hcard : E.card = m * Q.card := card_graph_constant Q W m (fun y hy => (hW y hy).1)
  have hE : E.Nonempty := card_pos.mp (by rw [hcard]; exact Nat.mul_pos hm hQ.card_pos)
  have hmin : ∀ e ∈ E, K ≤ (G.filter (fun ω => (pt ω, ln ω) = e)).card := by
    intro e he
    have hh := (mem_graph Q W e.1 e.2).mp he
    exact ((hW e.1 hh.1).2 e.2 hh.2).2
  have hretE : δ ^ τ * G.card ≤ K * (E.card : ℝ) := by
    simpa only [hcard, Nat.cast_mul, mul_assoc] using hret
  obtain ⟨q, hq0, hq1, hqdom, hqpair⟩ :=
    exists_dominated_uniform_image_law G (fun ω => (pt ω, ln ω)) E K hδ hG hE hK
      (by
        intro e he
        apply (hmin e he).trans
        apply le_of_eq
        congr 1
        ext ω
        simp only [mem_filter]) hretE
  refine ⟨Q, m, K, W, q, hm, hK, hsrc, hQG,
    (fun y hy l hl => (hW y hy).2 l hl), hret, hspread, hq0, hq1, hqdom, ?_⟩
  intro y l
  simpa only [E, mem_graph, card_graph_constant Q W m (fun y hy => (hW y hy).1), Nat.cast_mul] using
    hqpair (y, l)

end Submission.Obl.br3_ren_wang.WeightedChart
