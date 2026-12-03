/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/EventListEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/EventListEntropy.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/EventListEntropy.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Lib.BR3PacketScore.ListBound
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω X Y Z : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Lists valid outside a rare exceptional event bound conditional entropy
by their log-size, the alphabet cost on that event, and one Boolean flag.
The exceptional mass is measured on the current original finite law. -/
theorem conditional_le_event_list (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (y : Ω → Y) (good : Ω → Prop) [DecidablePred good]
    (list : Y → Finset X) {M : ℕ} (hM : 0 < M)
    (hmem : ∀ ω, 0 < p ω → good ω → x ω ∈ list (y ω))
    (hcard : ∀ a, (list a).card ≤ M) :
    conditional (tableMeasure p) x y ≤ Real.log 2 + Real.log M +
      (∑ ω, if good ω then 0 else p ω) * Real.log (Fintype.card X) := by
  classical
  haveI := tableMeasure_probability p hp hp1
  let flag (ω : Ω) : Bool := decide (good ω)
  let lists (q : Bool × Y) : Finset X := if q.1 then list q.2 else univ
  have hlist := Submission.Lib.BR3PacketScore.conditional_le_mean_log_lists p hp hp1 x
    (fun ω => (flag ω, y ω)) lists (fun ω hω => by
      by_cases hg : good ω
      · simpa only [lists, flag, decide_eq_true hg, Bool.true_eq, ite_true] using hmem ω hω hg
      · simp only [lists, flag, decide_eq_false hg, Bool.false_eq_true, ite_false, mem_univ])
  have hflag : conditional (tableMeasure p) flag y ≤ Real.log 2 := by
    exact (conditional_le_entropy (tableMeasure p) Measurable.of_discrete Measurable.of_discrete).trans
      (by simpa only [Fintype.card_bool, Nat.cast_ofNat] using entropy_le_log_card (tableMeasure p) flag)
  have htri := conditional_triangle (tableMeasure p)
    (Measurable.of_discrete : Measurable x) (Measurable.of_discrete : Measurable flag)
    (Measurable.of_discrete : Measurable y)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hlog (a : Y) : Real.log ((list a).card : ℝ) ≤ Real.log M := by
    by_cases hz : (list a).card = 0
    · simpa only [hz, Nat.cast_zero, Real.log_zero] using hlogM
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) (by exact_mod_cast hcard a)
  have hpoint (ω : Ω) : Real.log ((lists (flag ω, y ω)).card : ℝ) ≤
      Real.log M + if good ω then 0 else Real.log (Fintype.card X) := by
    by_cases hg : good ω
    · simpa only [lists, flag, decide_eq_true hg, Bool.true_eq, hg, ite_true, add_zero] using hlog (y ω)
    · simpa only [lists, flag, decide_eq_false hg, Bool.false_eq_true, hg, ite_false, card_univ] using
        (le_add_of_nonneg_left hlogM : Real.log (Fintype.card X) ≤ Real.log M + Real.log (Fintype.card X))
  have hsum := sum_le_sum (s := univ) (fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hp ω))
  have hcost : (∑ ω, p ω * (Real.log M + if good ω then 0 else Real.log (Fintype.card X))) =
      Real.log M + (∑ ω, if good ω then 0 else p ω) * Real.log (Fintype.card X) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro ω _
    by_cases hg : good ω <;> simp only [hg, ite_true, ite_false, mul_zero, zero_mul]
  rw [hcost] at hsum
  exact (htri.trans (add_le_add hflag (hlist.trans hsum))).trans_eq (by ring)

/-- The same event/list estimate with residual conditional dependence
explicit. For conditional replicas the dependence term is zero. -/
theorem conditional_le_event_list_and_dependence
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → X) (y : Ω → Y) (z : Ω → Z) (good : Ω → Prop) [DecidablePred good]
    (list : Y × Z → Finset X) {M : ℕ} (hM : 0 < M)
    (hmem : ∀ ω, 0 < p ω → good ω → x ω ∈ list (y ω, z ω))
    (hcard : ∀ a, (list a).card ≤ M) {δ : ℝ}
    (hdep : information (tableMeasure p) x y z ≤ δ) :
    conditional (tableMeasure p) x z ≤ Real.log 2 + Real.log M +
      (∑ ω, if good ω then 0 else p ω) * Real.log (Fintype.card X) + δ := by
  have h := conditional_le_event_list p hp hp1 x (fun ω => (y ω, z ω)) good list hM hmem hcard
  rw [information_eq_conditional] at hdep
  linarith only [h, hdep]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
