/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/ConfigurationRegularization.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_regularize
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.Pruning

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- Apply actual simultaneous regularization to a natural-degree
configuration. Point and pencil normalizations lose only the chosen
retention power; source inclusion is retained explicitly. -/
theorem regularize_natural_configuration {χ : ℝ} (hχ : 0 < χ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 → ∃ n : ℕ,
        mesh J n ≤ ρ / 4 ∧ ρ / 4 < mesh J (n - 1) ∧
        ∀ (η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
          0 < m → Configuration ρ η s d m P T →
          ∃ (Q : Finset Plane) (m' : ℕ) (W : Plane → Finset Plane),
            Q ⊆ P ∧ (∀ x ∈ Q, W x ⊆ T x) ∧ Q.Nonempty ∧
            ρ ^ χ * P.card ≤ (Q.card : ℝ) ∧ ρ ^ χ * m ≤ (m' : ℝ) ∧ 0 < m' ∧
            Configuration ρ (η + χ) s d m' Q W ∧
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
  intro η s d P m T hm hcfg
  obtain ⟨Q, W, m', hQP, hQ, hQret, hm', hW, hregQ, hregW⟩ :=
    hreg (blockGrid J) (fun _ _ _ => rfl) P T hcfg.nonempty hcfg.point_bound hcfg.point_sep (by
      intro x hx
      refine ⟨card_pos.mp (by rw [hcfg.card_eq x hx]; exact hm), ?_,
        hcfg.line_bound x hx, hcfg.line_sep x hx⟩
      intro y hy
      rw [hcfg.card_eq x hx, hcfg.card_eq y hy]
      omega)
  obtain ⟨x₀, hx₀⟩ := hQ
  have hmret : ρ ^ χ * m ≤ (m' : ℝ) := by
    simpa only [hcfg.card_eq x₀ (hQP hx₀), (hW x₀ hx₀).2.1] using (hW x₀ hx₀).2.2
  refine ⟨Q, m', W, hQP, (fun x hx => (hW x hx).1), ⟨x₀, hx₀⟩,
    hQret, hmret, hm', ?_, hregQ, hregW⟩
  apply Configuration.of_frozen ⟨x₀, hx₀⟩
    (fun x hx => hcfg.point_bound x (hQP hx))
    (fun x hx y hy hne => hcfg.point_sep x (hQP hx) y (hQP hy) hne)
    (Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.nonconcentrated_subset_with_loss
      hρ hcfg.point_nc hQP hQret)
  intro x hx
  refine ⟨(hW x hx).2.1, (fun l hl => hcfg.line_bound x (hQP hx) l ((hW x hx).1 hl)),
    (fun l hl l' hl' hne => hcfg.line_sep x (hQP hx) l ((hW x hx).1 hl) l' ((hW x hx).1 hl') hne),
    ?_, (fun l hl => hcfg.incident x (hQP hx) l ((hW x hx).1 hl))⟩
  apply Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.nonconcentrated_subset_with_loss
    hρ (hcfg.line_nc x (hQP hx)) (hW x hx).1
  simpa only [hcfg.card_eq x (hQP hx), (hW x hx).2.1] using hmret

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
