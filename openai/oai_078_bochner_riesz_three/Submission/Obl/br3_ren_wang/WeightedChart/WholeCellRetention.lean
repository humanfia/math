-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/WholeCellRetention.lean; existing attribution follows.
import Submission.Obl.br3_rw_original_marginal_robust_completion.RichParts

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Obl.br3_rw_original_marginal_robust_completion
open scoped Classical

/-- Retain whole selected-event fibers that are large relative to the
FULL original reference fibers. The accepted richPart selector loses
only theta times the original total; every occupied selected fiber is
kept in FULL, preserving all simultaneous conditional prefix caps. -/
theorem exists_whole_reference_cells
    {Ω B : Type*} [DecidableEq Ω] [DecidableEq B]
    (G F : Finset Ω) (hFG : F ⊆ G) (z : Ω → B) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ R ⊆ F, (F.card : ℝ) - θ * G.card ≤ R.card ∧
      ∀ b : B, (R.filter (fun ω => z ω = b)).Nonempty →
        θ * ((G.filter (fun ω => z ω = b)).card : ℝ) ≤
          (R.filter (fun ω => z ω = b)).card ∧
        R.filter (fun ω => z ω = b) = F.filter (fun ω => z ω = b) := by
  let R := richPart G F (fun _ => (1 : ℝ)) z θ
  have hret := richPart_mass G F (fun _ => (1 : ℝ)) z hθ hFG (fun _ _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hret
  refine ⟨R, richPart_subset G F (fun _ => (1 : ℝ)) z θ, hret, ?_⟩
  intro b hb
  have hfib := richPart_fibre G F (fun _ => (1 : ℝ)) z θ b
  simp only [sum_const, nsmul_eq_mul, mul_one] at hfib
  by_cases hgood : θ * ((G.filter (fun ω => z ω = b)).card : ℝ) ≤
      (F.filter (fun ω => z ω = b)).card
  · rw [if_pos hgood] at hfib
    exact ⟨by simpa only [R, hfib] using hgood, hfib⟩
  · rw [if_neg hgood] at hfib
    have he : R.filter (fun ω => z ω = b) = ∅ := hfib
    exact False.elim ((not_nonempty_empty : ¬(∅ : Finset Ω).Nonempty) (he ▸ hb))

/-- Whole-fiber selection preserves ALL selected original joint caps
with exactly their original constants, without an inverse-theta loss. -/
theorem joint_caps_of_whole_cells
    {Ω B C : Type*} [DecidableEq Ω] [DecidableEq B] [DecidableEq C]
    (F R : Finset Ω) (hRF : R ⊆ F) (z : Ω → B) (κ : ℕ → Ω → C)
    (S : Finset ℕ) (δ : ℕ → ℝ)
    (hfib : ∀ b : B, (R.filter (fun ω => z ω = b)).Nonempty →
      R.filter (fun ω => z ω = b) = F.filter (fun ω => z ω = b))
    (hcaps : ∀ ω ∈ F, ∀ j ∈ S,
      ((F.filter (fun v => κ j v = κ j ω ∧ z v = z ω)).card : ℝ) ≤
        δ j * (F.filter (fun v => z v = z ω)).card) :
    ∀ ω ∈ R, ∀ j ∈ S,
      ((R.filter (fun v => κ j v = κ j ω ∧ z v = z ω)).card : ℝ) ≤
        δ j * (R.filter (fun v => z v = z ω)).card := by
  intro ω hω j hj
  have hh := hcaps ω (hRF hω) j hj
  rw [← hfib (z ω) ⟨ω, mem_filter.mpr ⟨hω, rfl⟩⟩] at hh
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hRF))).trans hh

end Submission.Obl.br3_ren_wang.WeightedChart
