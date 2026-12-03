-- Adapted from this LOT tree, o209/x0826, commit e4b79679d9efce04fa0ba33d8959a3ec99635070.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/ChartLawTransport.lean.
-- Original provenance retained; owned namespace/imports adapted.
import Submission.Obl.br3_ren_wang.WeightedChart.KeyLaws
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Pointwise

/-!
The actual chart regularizer supplies a law on original atoms with an
exact uniform geometric pair pushforward. These identities identify its
point-line information with the information of the genuine natural
configuration, including every zero-mass geometric label.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open scoped Classical BigOperators

/-- The literal geometric pair law of a natural incidence configuration. -/
theorem incidence_pair_key_law (Q : Finset Plane) (W : Plane → Finset Plane) (m : ℕ)
    (y l : Plane) :
    fiberMass (fun _ : IΩ Q W => unif Q m) (fun ω : IΩ Q W => (ω.1.1, ω.1.2)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0 := by
  classical
  unfold fiberMass
  by_cases h : y ∈ Q ∧ l ∈ W y
  · rw [ite_eq_left h]
    let ω₀ : IΩ Q W := ⟨(y, l), mem_incPairs.mpr h⟩
    rw [sum_eq_single ω₀]
    · simp only [ω₀, ite_true, unif, mul_comm]
    · intro ω _ hne
      apply ite_eq_right
      intro he
      exact hne (Subtype.ext he)
    · intro hn
      exact (hn (mem_univ ω₀)).elim
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro ω _
    apply ite_eq_right
    intro he
    have hh := mem_incPairs.mp ω.2
    change (ω.1.1, ω.1.2) = (y, l) at he
    have hy : ω.1.1 = y := congrArg Prod.fst he
    have hl : ω.1.2 = l := congrArg Prod.snd he
    exact h (by simpa only [hy, hl] using hh)

/-- The full point-line information computed on ORIGINAL atoms equals
that of the actual regularized geometric configuration. -/
theorem chart_information_eq_of_uniform_pair_law
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Nonempty Ω]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) (pt ln : Ω → Plane)
    {Q : Finset Plane} {m : ℕ} {W : Plane → Finset Plane} [Nonempty (IΩ Q W)]
    (hQ : Q.Nonempty) (hm : 0 < m) (hcard : ∀ y ∈ Q, (W y).card = m)
    (hpair : ∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
      if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) :
    mutualInformation (tableMeasure q) (lab pt) (lab ln) =
      mutualInformation (incLaw Q W m) (lineLab Q W) (pointLab Q W) := by
  have h := mutualInformation_lab_congr_of_joint_law q (fun _ : IΩ Q W => unif Q m)
    hq (fun _ => (unif_pos hQ hm).le) hq1 (sum_unif hQ hm hcard)
    pt ln (fun ω => ω.1.1) (fun ω => ω.1.2) (by
      intro yl
      rw [hpair yl.1 yl.2, incidence_pair_key_law])
  change mutualInformation (tableMeasure q) (lab pt) (lab ln) =
    mutualInformation (incLaw Q W m) (pointLab Q W) (lineLab Q W) at h
  apply h.trans
  unfold mutualInformation
  rw [entropy_swap (incLaw Q W m) Measurable.of_discrete Measurable.of_discrete]
  ring


end Submission.Obl.br3_ren_wang.WeightedChart
