-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/RegularSource.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.DominatedConfiguration
import Submission.Obl.br3_ren_wang.Supercritical.Model
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.ModelBridge

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Exact natural configurations and their actual populations give the
uncapped regular source used by the complete ordinary-profile bound. -/
theorem regular_source_of_configuration {δ η s d : ℝ} {J n m : ℕ}
    {Q : Finset Plane} {W : Plane → Finset Plane} (hm : 0 < m)
    (hcfg : Configuration δ η s d m Q W)
    (hpoint : ∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
      (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
        (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card)
    (hpencil : ∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
      ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
        ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) :
    Supercritical.RegularSource δ η s d J n Q m W :=
  ⟨⟨hcfg.nonempty, hcfg.point_bound, hcfg.point_sep, hcfg.point_nc, hm,
      hcfg.frozen_fibers⟩, hpoint, hpencil⟩

/-- The actual dominated chart constructor supplies exactly the
uncapped regular source, together with the uniform pair pushforward on
the old atom space. No sparse chart cardinality assumption is needed. -/
theorem exists_regular_chart_source {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) :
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
        0 < m ∧ 0 < K ∧ Supercritical.RegularSource δ (η + τ) s d J n Q m W ∧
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
  obtain ⟨J, hJ, D, hD, hD1, hreg⟩ := exists_dominated_weighted_chart_regularization hC hτ
  refine ⟨J, hJ, D, hD, hD1, ?_⟩
  intro δ hδ hδD
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg δ hδ hδD
  refine ⟨n, hscale, hprev, ?_⟩
  intro Ω _ H pt ln η s d hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  obtain ⟨Q, m, K, W, q, hm, hK, hcfg, hQH, hpair, hret,
      hq0, hq1, hqdom, hqpair, hregQ, hregW⟩ :=
    hchoice H pt ln η s d hH hcap hbox hsep hlbox hlsep hinc hpoint hline
  exact ⟨Q, m, K, W, q, hm, hK, regular_source_of_configuration hm hcfg hregQ hregW,
    hQH, hpair, hret, hq0, hq1, hqdom, hqpair, hregQ, hregW⟩

end Submission.Obl.br3_ren_wang.WeightedChart
