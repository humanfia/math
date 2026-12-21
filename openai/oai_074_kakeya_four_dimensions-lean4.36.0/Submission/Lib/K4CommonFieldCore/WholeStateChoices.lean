/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/WholeStateChoices.lean. -/
import Submission.Lib.K4ScalarCoreTools.Finalization.FiniteBinChoice

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set
open Submission.Lib.K4ScalarCoreTools.Finalization
open scoped ENNReal Classical

/-- Two heterogeneous local model lists can be frozen on whole old
states. The original measure costs two list factors, independently of
the number of observation cells. -/
theorem exists_whole_state_model_choices {Ω Q I J A B : Type*}
    [MeasurableSpace Ω] [Fintype I] [Fintype J] [Nonempty A] [Nonempty B]
    (μ : Measure Ω) (state : SimpleFunc Ω Q) (keep : Q → Prop)
    (row : Q → I) (col : Q → J) (rows : I → Finset A) (cols : J → Finset B)
    (rowOK : Q → A → Prop) (colOK : Q → B → Prop) (K : ℝ≥0∞)
    (hrows : ∀ i, (rows i).Nonempty) (hcols : ∀ j, (cols j).Nonempty)
    (hrowCard : ∀ i, ((rows i).card : ℝ≥0∞) ≤ K)
    (hcolCard : ∀ j, ((cols j).card : ℝ≥0∞) ≤ K)
    (hrow : ∀ q, keep q → ∃ a ∈ rows (row q), rowOK q a)
    (hcol : ∀ q, keep q → ∃ b ∈ cols (col q), colOK q b) :
    ∃ (r : I → A) (c : J → B) (good : Q → Prop),
      (∀ i, r i ∈ rows i) ∧ (∀ j, c j ∈ cols j) ∧
      μ {p | keep (state p)} ≤ K^2*μ {p | good (state p)} ∧
      ∀ q, good q → keep q ∧ rowOK q (r (row q)) ∧ colOK q (c (col q)) := by
  classical
  have hrLabel (q : Q) : ∃ a : A, keep q → a ∈ rows (row q) ∧ rowOK q a := by
    by_cases hq : keep q
    · obtain ⟨a,ha,hfit⟩ := hrow q hq
      exact ⟨a,fun _ => ⟨ha,hfit⟩⟩
    · exact ⟨Classical.choice inferInstance,fun h => (hq h).elim⟩
  have hcLabel (q : Q) : ∃ b : B, keep q → b ∈ cols (col q) ∧ colOK q b := by
    by_cases hq : keep q
    · obtain ⟨b,hb,hfit⟩ := hcol q hq
      exact ⟨b,fun _ => ⟨hb,hfit⟩⟩
    · exact ⟨Classical.choice inferInstance,fun h => (hq h).elim⟩
  choose rLabel hrLabel using hrLabel
  choose cLabel hcLabel using hcLabel
  let E : Set Ω := {p | keep (state p)}
  have hEm : MeasurableSet E := state.measurableSet_preimage {q | keep q}
  let ro := state.map row
  let co := state.map col
  let rl := state.map rLabel
  let cl := state.map cLabel
  obtain ⟨r,hr,hE₁m,hμ₁⟩ := exists_original_observation_bin_choice μ E hEm ro
    (fun i => ro.measurableSet_fiber i) rl (fun a => rl.measurableSet_fiber a)
    rows hrows (fun p hp => (hrLabel (state p) hp).1) K hrowCard
  let E₁ : Set Ω := {p | p ∈ E ∧ rl p=r (ro p)}
  obtain ⟨c,hc,hE₂m,hμ₂⟩ := exists_original_observation_bin_choice μ E₁ hE₁m co
    (fun j => co.measurableSet_fiber j) cl (fun b => cl.measurableSet_fiber b)
    cols hcols (fun p hp => (hcLabel (state p) hp.1).1) K hcolCard
  let good (q : Q) := keep q ∧ rLabel q=r (row q) ∧ cLabel q=c (col q)
  have heq : {p | p ∈ E₁ ∧ cl p=c (co p)} = {p | good (state p)} := by
    ext p
    simp only [E₁,E,good,ro,co,rl,cl,SimpleFunc.coe_map,Function.comp_apply,mem_ofPred_eq]
    tauto
  refine ⟨r,c,good,hr,hc,?_,?_⟩
  · calc μ E ≤ K*μ E₁ := hμ₁
      _ ≤ K*(K*μ {p | p ∈ E₁ ∧ cl p=c (co p)}) := mul_le_mul' le_rfl hμ₂
      _ = K^2*μ {p | good (state p)} := by rw [heq]; ring
  · intro q hq
    refine ⟨hq.1,?_,?_⟩
    · simpa only [hq.2.1] using (hrLabel q hq.1).2
    · simpa only [hq.2.2] using (hcLabel q hq.1).2

end Submission.Lib.K4CommonFieldCore
