/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/RegularizeBalanced.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
-- Generalized from this LOT tree, o005/x0114, afabd596,
-- SoftProfiles/ConfigurationRegularization.lean: the input degree is real
-- and only lies in a common factor-two band. The output is still exact.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.ConfigurationRegularization

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (Configuration)

/-- Actual simultaneous regularization of a genuine real-degree
configuration. Both retained normalizations and the original row
inclusions are exposed for a later transpose. -/
theorem regularize_balanced_configuration {χ : ℝ} (hχ : 0 < χ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 → ∃ n : ℕ,
        mesh J n ≤ ρ / 4 ∧ ρ / 4 < mesh J (n - 1) ∧
        ∀ (η s d M : ℝ) (P : Finset Plane) (T : Plane → Finset Plane),
          0 < M → Submission.Lib.BR3Incidence.Configuration ρ η s d M P T →
          ∃ (Q : Finset Plane) (m : ℕ) (W : Plane → Finset Plane),
            Q ⊆ P ∧ Q.Nonempty ∧ ρ ^ χ * P.card ≤ (Q.card : ℝ) ∧
            0 < m ∧ ρ ^ χ * M ≤ (m : ℝ) ∧
            (∀ x ∈ Q, W x ⊆ T x ∧ ρ ^ χ * ((T x).card : ℝ) ≤ m) ∧
            Configuration ρ (η + χ) s d m Q W ∧
            (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q,
              (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
                (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
            (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
              ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
                ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) := by
  classical
  obtain ⟨J, hJ, D, hD, hchoice⟩ := Submission.br3_rw_regularize χ hχ
  refine ⟨J, hJ, D, hD, ?_⟩
  intro ρ hρ hρD hρ1
  obtain ⟨n, hscale, hprev, hreg⟩ := hchoice ρ hρ hρD
  refine ⟨n, hscale, hprev, ?_⟩
  intro η s d M P T hM cfg
  obtain ⟨Q, W, m, hQP, hQ, hQret, hm, hW, hregQ, hregW⟩ :=
    hreg (blockGrid J) (fun _ _ _ => rfl) P T cfg.nonempty cfg.point_bound cfg.point_sep (by
      intro x hx
      refine ⟨cfg.fiber_nonempty hM hx, ?_, cfg.line_bound x hx, cfg.line_sep x hx⟩
      intro y hy
      exact_mod_cast (show ((T x).card : ℝ) ≤ 2 * (T y).card by
        linarith only [cfg.card_upper x hx, cfg.card_lower y hy]))
  have hret (x : Plane) (hx : x ∈ Q) : ρ ^ χ * ((T x).card : ℝ) ≤ m := (hW x hx).2.2
  obtain ⟨x₀, hx₀⟩ := hQ
  have hmret : ρ ^ χ * M ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (cfg.card_lower x₀ (hQP hx₀)) (by positivity)).trans (hret x₀ hx₀)
  refine ⟨Q, m, W, hQP, ⟨x₀, hx₀⟩, hQret, hm, hmret,
    (fun x hx => ⟨(hW x hx).1, hret x hx⟩), ?_, hregQ, hregW⟩
  apply Configuration.of_frozen ⟨x₀, hx₀⟩
    (fun x hx => cfg.point_bound x (hQP hx))
    (fun x hx y hy hne => cfg.point_sep x (hQP hx) y (hQP hy) hne)
    (Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.nonconcentrated_subset_with_loss
      hρ cfg.point_nc hQP hQret)
  intro x hx
  refine ⟨(hW x hx).2.1, (fun l hl => cfg.line_bound x (hQP hx) l ((hW x hx).1 hl)),
    (fun l hl l' hl' hne => cfg.line_sep x (hQP hx) l ((hW x hx).1 hl) l' ((hW x hx).1 hl') hne),
    ?_, (fun l hl => cfg.incident x (hQP hx) l ((hW x hx).1 hl))⟩
  apply Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.nonconcentrated_subset_with_loss
    hρ (cfg.line_nc x (hQP hx)) (hW x hx).1
  simpa only [(hW x hx).2.1] using hret x hx

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
