import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.NeutralCritical
import Submission.Obl.simple_parabolic_five_component_gate.Assembly

/-!
# Attachment of a localized simple parabolic parameter to the marked component

If `c` is within `rhoB` of `cW`, has a simple parabolic `f_c^5`-fixed point `z` (`F'(z) = 1`,
`F''(z) ≠ 0`) and the point `f_c^4(z)` of its cycle lies in `closedBall 0 rV`, then `c` lies on the
frontier of the marked component `H` (`mem_frontier_component_of_localized`). The proof follows
the gate argument of the accepted obligation `simple_parabolic_five_component_gate`. Its estimates
localize `c` within `rhoL` and `f_c^4(z)` within `r0`. Transversality and the fold produce
parameters near `c` with attracting cycles near `z`, and these lie in `H`. On the other hand `c ∉ H`,
because no neutral cycle coexists with an attracting one (`not_neutral_of_attracting`).

The missing input for the exposed points of the characteristic wake is the localization
`‖c - cW‖ ≤ rhoB` itself.
-/

open Complex Filter Topology Set Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.simple_parabolic_five_component_gate (rhoB rhoL rV r0 param_localize
  nonrepelling_small fixed_iterate transversal fold_closure mem_component_of_attracting
  norm_deriv_ten_iterate deriv_ten_eq_one attractingFive rhoL_lt_rhoB)

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

open Submission.Seed.Mandelbar in
/-- **Attachment.** A simple parabolic parameter within `rhoB` of `cW`, whose cycle meets
`closedBall 0 rV` at `f_c^4(z)`, lies on the frontier of the marked component. -/
theorem mem_frontier_component_of_localized {c z : ℂ} (hcB : ‖c - cW‖ ≤ rhoB)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) (hz₄V : ‖(Tantibar c)^[4] z‖ ≤ rV) :
    c ∈ frontier (connectedComponentIn attractingFive cW) := by
  set H := connectedComponentIn attractingFive cW with hH
  set z₄ := (Tantibar c)^[4] z with hz₄def
  have hz₄fix : (Tantibar c)^[5] z₄ = z₄ := fixed_iterate hfix 4
  have hz₄m : ‖deriv ((Tantibar c)^[10]) z₄‖ = 1 := by
    rw [norm_deriv_ten_iterate hfix 4, hd1, norm_one]
  have hz₄small : ‖z₄‖ ≤ 9 / 250 := nonrepelling_small hcB hz₄V hz₄fix hz₄m.le
  have hz₄r0 : ‖z₄‖ ≤ r0 := hz₄small.trans (by norm_num [r0])
  have hz₄d1 : deriv ((Tantibar c)^[10]) z₄ = 1 := deriv_ten_eq_one hz₄fix hz₄m
  have hcL : ‖c - cW‖ ≤ rhoL := param_localize hcB hz₄r0 hz₄fix
  have hz : Tantibar c z₄ = z := by
    rw [hz₄def, ← Function.iterate_succ_apply' (Tantibar c) 4 z]
    exact hfix
  have htr := transversal hcL hz₄r0 hz₄fix hz₄d1
  rw [hz] at htr
  -- a radius keeping the fourth iterate in `closedBall 0 r0`
  have hcont4 : ContinuousAt (fun x : ℂ × ℂ => (Tantibar x.1)^[4] x.2) (c, z) :=
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar 4).continuousAt
  have hgap : 0 < r0 - 9 / 250 := by norm_num [r0]
  obtain ⟨ρ₁, hρ₁, hρ₁c⟩ := Metric.continuousAt_iff.1 hcont4 (r0 - 9 / 250) hgap
  set ρ := min ρ₁ (rhoB - rhoL) with hρ
  have hρ0 : 0 < ρ := lt_min hρ₁ (by linarith [rhoL_lt_rhoB])
  obtain ⟨ε, hε, hfold⟩ := fold_closure hfix hd1 hd2 htr ρ hρ0
  -- the attracting parameters produced by the fold belong to `H`
  have hsub : {a' : ℂ | dist a' c < ρ ∧ ∃ w' : ℂ, dist w' z < ρ ∧
      (Tantibar a')^[5] w' = w' ∧ ‖deriv ((Tantibar a')^[10]) w'‖ < 1} ⊆ H := by
    rintro a' ⟨ha', w', hw', hw'fix, hw'att⟩
    have ha'B : ‖a' - cW‖ ≤ rhoB := by
      have h1 : ‖a' - cW‖ ≤ ‖a' - c‖ + ‖c - cW‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 : ‖a' - c‖ < ρ := by rwa [← dist_eq_norm]
      have h3 : ρ ≤ rhoB - rhoL := min_le_right _ _
      linarith
    have hp' : ‖(Tantibar a')^[4] w'‖ ≤ r0 := by
      have hd : dist ((a', w') : ℂ × ℂ) (c, z) < ρ₁ := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le ha' (min_le_left _ _))
          (lt_of_lt_of_le hw' (min_le_left _ _))
      have h1 := hρ₁c hd
      simp only at h1
      rw [← hz₄def, dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' ((Tantibar a')^[4] w') z₄
      linarith
    exact mem_component_of_attracting ha'B hp' (fixed_iterate hw'fix 4)
      (by rw [norm_deriv_ten_iterate hw'fix 4]; exact hw'att)
  have hcl : c ∈ closure H :=
    closure_mono hsub (hfold c z (by rw [dist_self]; exact hε) (by rw [dist_self]; exact hε) hfix)
  have hnot : c ∉ H := by
    intro hcH
    obtain ⟨p, hp5, -, hpatt⟩ := connectedComponentIn_subset _ _ hcH
    have hz10 : (Tantibar c)^[10] z = z := by
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
    exact not_neutral_of_attracting hp5 hpatt hz10 hd1
  rw [frontier, mem_diff]
  exact ⟨hcl, fun h => hnot (interior_subset h)⟩

open Submission.Seed.Mandelbar in
/-- **Attachment from any small phase.** A simple parabolic parameter within `rhoB` of `cW`, one of
whose cycle points lies in `closedBall 0 rV`, lies on the frontier of the marked component. -/
theorem mem_frontier_component_of_small_phase {c z : ℂ} (hcB : ‖c - cW‖ ≤ rhoB)
    (hfix : (Tantibar c)^[5] z = z) (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) {i : ℕ}
    (hi : ‖(Tantibar c)^[i] z‖ ≤ rV) :
    c ∈ frontier (connectedComponentIn attractingFive cW) := by
  have h10 : (Tantibar c)^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hfix, hfix]
  obtain ⟨-, -, h1, h2⟩ := parabolic_data_iterate h10 hd1 hd2 (i + 1)
  have hfix' : (Tantibar c)^[5] ((Tantibar c)^[i + 1] z) = (Tantibar c)^[i + 1] z := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]
  have h4 : (Tantibar c)^[4] ((Tantibar c)^[i + 1] z) = (Tantibar c)^[i] z := by
    rw [← Function.iterate_add_apply, show 4 + (i + 1) = i + 5 by ring,
      Function.iterate_add_apply, hfix]
  exact mem_frontier_component_of_localized hcB hfix' h1 h2 (h4 ▸ hi)

end Submission.Obl.localized_attachment_simple_root
