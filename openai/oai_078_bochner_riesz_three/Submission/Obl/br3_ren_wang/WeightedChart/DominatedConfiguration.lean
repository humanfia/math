-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/DominatedConfiguration.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.RegularConfiguration
import Submission.Obl.br3_ren_wang.WeightedChart.AtomLaw

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Actual weighted-chart regularization together with its probability
law on the ORIGINAL atoms. The geometric pair pushforward is exactly
uniform, and every old atom has at most the prescribed power increase. -/
theorem exists_dominated_weighted_chart_regularization {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∃ n : ℕ,
        mesh J n ≤ δ / 4 ∧ δ / 4 < mesh J (n - 1) ∧
      ∀ {Ω : Type} [Fintype Ω] (H : Finset Ω) (pt ln : Ω → Plane)
        (η s d : ℝ), H.Nonempty → (H.card : ℝ) ≤ δ ^ (-C) →
        (∀ y ∈ H.image pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ y' ∈ H.image pt, y ≠ y' → δ ≤ dist y y') →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          |l 0| ≤ 1 ∧ |l 1| ≤ 1) →
        (∀ y ∈ H.image pt, ∀ l ∈ row (H.image (fun x => (pt x, ln x))) y,
          ∀ l' ∈ row (H.image (fun x => (pt x, ln x))) y,
          l ≠ l' → δ ≤ dist l l') →
        (∀ x ∈ H, |(pt x) 1 - (ln x) 0 * (pt x) 0 - (ln x) 1| ≤ δ) →
        (∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
          ((H.filter (fun x => dist (pt x) z ≤ r)).card : ℝ) ≤
            δ ^ (-η) * r ^ d * H.card) →
        (∀ y ∈ H.image pt, ∀ (z : Plane) (r : ℝ), δ ≤ r → r ≤ 1 →
          ((H.filter (fun x => pt x = y ∧ dist (ln x) z ≤ r)).card : ℝ) ≤
            δ ^ (-η) * r ^ s * (H.filter (fun x => pt x = y)).card) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ Configuration δ (η + τ) s d m Q W ∧
        Q ⊆ H.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ H.image (fun x => (pt x, ln x)) ∧
          K ≤ (H.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        δ ^ τ * H.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ δ ^ (-τ) * atomLaw H ω) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
          (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
        (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
          ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  obtain ⟨J, hJ, D, hD, hD1, hreg⟩ := exists_weighted_chart_regularization hC hτ
  refine ⟨J, hJ, D, hD, hD1, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg δ hδ hδD
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ H pt ln η s d hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  obtain ⟨Q, m, K, W, hm, hK, hcfg, hQH, hpair, hret, hregQ, hregW⟩ :=
    hchoice H pt ln η s d hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  let E := graph Q W
  have hcard : E.card = m * Q.card := card_graph_constant Q W m hcfg.card_eq
  have hE : E.Nonempty := card_pos.mp (by rw [hcard]; exact Nat.mul_pos hm hcfg.nonempty.card_pos)
  have hmin : ∀ e ∈ E, K ≤ (H.filter (fun ω => (pt ω, ln ω) = e)).card := by
    intro e he
    have hh := (mem_graph Q W e.1 e.2).mp he
    exact (hpair e.1 hh.1 e.2 hh.2).2
  have hretE : δ ^ τ * H.card ≤ K * (E.card : ℝ) := by
    simpa only [hcard, Nat.cast_mul, mul_assoc] using hret
  obtain ⟨q, hq0, hq1, hqdom, hqpair⟩ :=
    exists_dominated_uniform_image_law H (fun ω => (pt ω, ln ω)) E K hδ hH hE hK (by
      intro e he
      apply (hmin e he).trans
      apply le_of_eq
      congr 1
      ext ω
      simp only [Finset.mem_filter]) hretE
  refine ⟨Q, m, K, W, q, hm, hK, hcfg, hQH, hpair, hret,
    hq0, hq1, hqdom, ?_, hregQ, hregW⟩
  intro y l
  simpa only [E, mem_graph, card_graph_constant Q W m hcfg.card_eq, Nat.cast_mul] using
    hqpair (y, l)

end Submission.Obl.br3_ren_wang.WeightedChart
