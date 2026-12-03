/-
Adapted from: here:o044
Source: Submission/Obl/br3_endpoint_packet_moment_of_positive_transport/ConditionalCopies.lean
o044 branch x0225, revision 8e910c9. Earlier attributions are retained below.
-/

import Submission.Lib.BR3PacketCredit.Resampling
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketPreparation.Prediction

/-!
The actual two-copy law used in normal prediction. It is an instance of the
accepted faithful resampling construction, with the full first sample kept.
The identities below connect that law to finite selection and conditioning.
-/

namespace Submission.Lib.BR3PacketCut

open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

variable {P T D E : Type*} [Fintype P] [Fintype T]

/-- Adjoin a second observation independently inside its first sample's
coarse cell, retaining the whole first observation. -/
noncomputable def conditionalCopyLaw (w : P → T → ℝ) (z : (P × T) × T) : ℝ :=
  Submission.Lib.BR3PacketCredit.resampledLaw
    (fun u : P × T => w u.1 u.2) Prod.fst Prod.snd z.1 z.2

theorem conditionalCopyLaw_eq (w : P → T → ℝ) (z : (P × T) × T) :
    conditionalCopyLaw w z = w z.1.1 z.1.2 * w z.1.1 z.2 / (∑ t, w z.1.1 t) := by
  simp [conditionalCopyLaw, Submission.Lib.BR3PacketCredit.resampledLaw,
    Submission.Lib.BR3PacketCredit.resampleKernel,
    Submission.Lib.BR3Transport.fiberMass, Fintype.sum_prod_type,
    mul_div_assoc]

theorem conditionalCopyLaw_nonneg (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (z : (P × T) × T) : 0 ≤ conditionalCopyLaw w z :=
  (Submission.Lib.BR3PacketCredit.resampledLaw_spec
    (fun u : P × T => w u.1 u.2) Prod.fst Prod.snd
    (fun u => hw u.1 u.2)).1 z.1 z.2

theorem conditionalCopyLaw_row (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (u : P × T) : (∑ t, conditionalCopyLaw w (u, t)) = w u.1 u.2 :=
  (Submission.Lib.BR3PacketCredit.resampledLaw_spec
    (fun u : P × T => w u.1 u.2) Prod.fst Prod.snd
    (fun u => hw u.1 u.2)).2.1 u

theorem conditionalCopyLaw_sum (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (hprob : ∑ c, ∑ t, w c t = 1) : ∑ z, conditionalCopyLaw w z = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [conditionalCopyLaw_row w hw]
  simpa only [Fintype.sum_prod_type] using hprob

/-- Joint fibers of arbitrary observations of the two copies factor inside
the fixed coarse cell, including cells of zero mass. -/
theorem conditionalCopyLaw_fiber (w : P → T → ℝ) (f : P → T → D) (g : P → T → E)
    (c : P) (d : D) (e : E) :
    fiberMass (conditionalCopyLaw w)
      (fun z => (f z.1.1 z.1.2, g z.1.1 z.2, z.1.1)) (d, e, c) =
      (∑ t, if f c t = d then w c t else 0) *
      (∑ t, if g c t = e then w c t else 0) / (∑ t, w c t) := by
  simp only [fiberMass, Fintype.sum_prod_type, Prod.mk.injEq, conditionalCopyLaw_eq]
  have hcollapse (c' : P) :
      (∑ t, ∑ u, if f c' t = d ∧ g c' u = e ∧ c' = c then
        w c' t * w c' u / (∑ v, w c' v) else 0) =
      if c' = c then (∑ t, if f c t = d then w c t else 0) *
        (∑ t, if g c t = e then w c t else 0) / (∑ t, w c t) else 0 := by
    by_cases hc : c' = c
    · subst c'
      simp only [and_true, ite_true]
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp_all
    · simp [hc]
  simp_rw [hcollapse]
  simp

/-- Injectively recording an already known label does not change a fiber. -/
theorem fiberMass_injective_label {Ω S U : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → S) (f : S → U) (hf : Function.Injective f) (s : S) :
    fiberMass p (f ∘ X) (f s) = fiberMass p X s := by
  simp only [fiberMass, Function.comp_def, hf.eq_iff]

theorem conditionalCopyLaw_coarse (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (c : P) : fiberMass (conditionalCopyLaw w) (fun z => z.1.1) c = ∑ t, w c t := by
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u : P × T, if u.1 = c then w u.1 u.2 else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hc : u.1 = c
      · simp only [hc, ite_true, conditionalCopyLaw_row w hw]
      · simp [hc]
    _ = _ := by simp [Fintype.sum_prod_type]

theorem conditionalCopyLaw_left_fiber (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (f : P → T → D) (c : P) (d : D) :
    fiberMass (conditionalCopyLaw w) (fun z => (f z.1.1 z.1.2, z.1.1)) (d, c) =
      ∑ t, if f c t = d then w c t else 0 := by
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  trans ∑ u : P × T, if (f u.1 u.2, u.1) = (d, c) then w u.1 u.2 else 0
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hu : (f u.1 u.2, u.1) = (d, c)
    · simp only [hu, ite_true, conditionalCopyLaw_row w hw]
    · simp [hu]
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  have hpoint (c' : P) : (∑ t, if f c' t = d ∧ c' = c then w c' t else 0) =
      if c' = c then ∑ t, if f c t = d then w c t else 0 else 0 := by
    by_cases hc : c' = c <;> simp [hc]
  simp_rw [hpoint]
  simp

theorem conditionalCopyLaw_right_fiber (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (g : P → T → E) (c : P) (e : E) :
    fiberMass (conditionalCopyLaw w) (fun z => (g z.1.1 z.2, z.1.1)) (e, c) =
      ∑ t, if g c t = e then w c t else 0 := by
  have hcol (c' : P) (u : T) : (∑ t, conditionalCopyLaw w ((c', t), u)) = w c' u := by
    calc
      _ = ∑ t, conditionalCopyLaw w ((c', u), t) := by
        apply Finset.sum_congr rfl
        intro t _
        simp only [conditionalCopyLaw_eq]
        ring
      _ = _ := conditionalCopyLaw_row w hw (c', u)
  simp only [fiberMass, Fintype.sum_prod_type, Prod.mk.injEq]
  have hpoint (c' : P) :
      (∑ t, ∑ u, if g c' u = e ∧ c' = c then conditionalCopyLaw w ((c', t), u) else 0) =
      if c' = c then ∑ u, if g c u = e then w c u else 0 else 0 := by
    by_cases hc : c' = c
    · subst c'
      rw [Finset.sum_comm]
      simp only [and_true, Finset.sum_ite_irrel, hcol]
      simp
    · simp [hc]
  simp_rw [hpoint]
  simp

omit [Fintype P] in
/-- Deterministic coarsenings of a conditioning label add no fiber cost. -/
theorem fiberMass_known_condition {Ω A B : Type*} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → A) (coarse : Ω → P) (base : P → B) (a : A) (c : P) :
    fiberMass p (fun ω => (X ω, coarse ω, base (coarse ω))) (a, c, base c) =
      fiberMass p (fun ω => (X ω, coarse ω)) (a, c) := by
  simp only [fiberMass, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : coarse ω = c <;> simp [hc]

/-- The precise raw-fiber conditional product required by the accepted
event-conditioning information bound, with any coarsening of `P` adjoined. -/
theorem conditionalCopyLaw_factorization {B : Type*}
    (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t)
    (f : P → T → D) (g : P → T → E) (base : P → B)
    (z : (P × T) × T) (hz : 0 < conditionalCopyLaw w z) :
    fiberMass (conditionalCopyLaw w)
      (fun v => (f v.1.1 v.1.2, g v.1.1 v.2, v.1.1, base v.1.1))
      (f z.1.1 z.1.2, g z.1.1 z.2, z.1.1, base z.1.1) *
      fiberMass (conditionalCopyLaw w) (fun v => (v.1.1, base v.1.1))
        (z.1.1, base z.1.1) =
    fiberMass (conditionalCopyLaw w) (fun v => (f v.1.1 v.1.2, v.1.1, base v.1.1))
      (f z.1.1 z.1.2, z.1.1, base z.1.1) *
      fiberMass (conditionalCopyLaw w) (fun v => (g v.1.1 v.2, v.1.1, base v.1.1))
        (g z.1.1 z.2, z.1.1, base z.1.1) := by
  have hdrop := fiberMass_known_condition (conditionalCopyLaw w)
    (fun v => (f v.1.1 v.1.2, g v.1.1 v.2)) (fun v => v.1.1) base
    (f z.1.1 z.1.2, g z.1.1 z.2) z.1.1
  have hjoint : fiberMass (conditionalCopyLaw w)
      (fun v => (f v.1.1 v.1.2, g v.1.1 v.2, v.1.1, base v.1.1))
      (f z.1.1 z.1.2, g z.1.1 z.2, z.1.1, base z.1.1) =
      fiberMass (conditionalCopyLaw w)
        (fun v => (f v.1.1 v.1.2, g v.1.1 v.2, v.1.1))
        (f z.1.1 z.1.2, g z.1.1 z.2, z.1.1) := by
    simpa only [fiberMass, Prod.mk.injEq, and_assoc] using hdrop
  have hcoarse : fiberMass (conditionalCopyLaw w) (fun v => (v.1.1, base v.1.1))
      (z.1.1, base z.1.1) = fiberMass (conditionalCopyLaw w) (fun v => v.1.1) z.1.1 := by
    simpa only [fiberMass, Prod.mk.injEq, true_and] using
      (fiberMass_known_condition (conditionalCopyLaw w) (fun _ => ())
        (fun v => v.1.1) base () z.1.1)
  rw [hjoint, hcoarse, fiberMass_known_condition, fiberMass_known_condition,
    conditionalCopyLaw_fiber, conditionalCopyLaw_coarse w hw,
    conditionalCopyLaw_left_fiber w hw, conditionalCopyLaw_right_fiber w hw]
  have hpos : 0 < ∑ t, w z.1.1 t := by
    have hfirst : 0 < w z.1.1 z.1.2 := by
      by_contra! h
      have heq : w z.1.1 z.1.2 = 0 := le_antisymm h (hw _ _)
      rw [conditionalCopyLaw_eq, heq, zero_mul, zero_div] at hz
      exact (lt_irrefl 0 hz)
    exact hfirst.trans_le (Finset.single_le_sum (fun t _ => hw _ t) (Finset.mem_univ _))
  exact div_mul_cancel₀ _ hpos.ne'

section EventConditioning

variable [Fintype D] [Fintype E]
  [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace D] [MeasurableSpace E]
  [MeasurableSingletonClass P] [MeasurableSingletonClass T]
  [MeasurableSingletonClass D] [MeasurableSingletonClass E]

/-- Conditioning the actual two-copy law costs at most the logarithm of
the reciprocal event mass in the information increment used for prediction. -/
theorem conditionalCopyLaw_event_information_increment
    {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t) (hprob : ∑ c, ∑ t, w c t = 1)
    (event : (P × T) × T → Prop) [DecidablePred event]
    {a : ℝ} (ha : 0 < a)
    (hmass : (∑ z, if event z then conditionalCopyLaw w z else 0) = a)
    (f : P → T → D) (g : P → T → E) (base : P → B) :
    let q := fun z => if event z then conditionalCopyLaw w z / a else 0
    information (tableMeasure q) (fun z => z.1.1) (fun z => g z.1.1 z.2)
        (fun z => (f z.1.1 z.1.2, base z.1.1)) -
      information (tableMeasure q) (fun z => z.1.1) (fun z => g z.1.1 z.2)
        (fun z => base z.1.1) ≤ Real.log (1 / a) := by
  exact conditional_product_event_information_increment (conditionalCopyLaw w)
    (conditionalCopyLaw_nonneg w hw) (conditionalCopyLaw_sum w hw hprob)
    event ha hmass (fun z => z.1.1) (fun z => g z.1.1 z.2)
    (fun z => f z.1.1 z.1.2) (fun z => base z.1.1)
    (conditionalCopyLaw_factorization w hw f g base)

end EventConditioning

/-- The deterministic prediction step applies to the actual conditional
copy table. A far-pair event of mass less than one quarter gives a predicted
single-copy part of mass at least three quarters, without discarding cells. -/
theorem exists_predictor_of_small_far_copy_mass [Nonempty T]
    (w : P → T → ℝ) (hw : ∀ c t, 0 ≤ w c t) (hprob : ∑ c, ∑ t, w c t = 1)
    (near : T → T → Prop) [DecidableRel near]
    (hfar : (∑ z : (P × T) × T,
      if ¬ near z.1.2 z.2 then conditionalCopyLaw w z else 0) < (1 / 4 : ℝ)) :
    ∃ predict : P → T, (3 / 4 : ℝ) ≤
      ∑ c, ∑ t, if near (predict c) t then w c t else 0 := by
  obtain ⟨predict, hpredict⟩ :=
    Submission.Lib.BR3PacketPreparation.exists_predictor_of_conditional_copies w hw near
  refine ⟨predict, ?_⟩
  have hsplit : (∑ z : (P × T) × T,
        if near z.1.2 z.2 then conditionalCopyLaw w z else 0) +
      (∑ z : (P × T) × T,
        if ¬ near z.1.2 z.2 then conditionalCopyLaw w z else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    convert conditionalCopyLaw_sum w hw hprob using 1
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : near z.1.2 z.2 <;> simp [h]
  have hnear : (3 / 4 : ℝ) ≤ ∑ z : (P × T) × T,
      if near z.1.2 z.2 then conditionalCopyLaw w z else 0 := by linarith
  have hid : (∑ z : (P × T) × T,
      if near z.1.2 z.2 then conditionalCopyLaw w z else 0) =
      ∑ c, ∑ t, ∑ u, if near t u then w c t * w c u / (∑ v, w c v) else 0 := by
    simp only [Fintype.sum_prod_type, conditionalCopyLaw_eq]
  rw [hid] at hnear
  exact hnear.trans hpredict

end Submission.Lib.BR3PacketCut
