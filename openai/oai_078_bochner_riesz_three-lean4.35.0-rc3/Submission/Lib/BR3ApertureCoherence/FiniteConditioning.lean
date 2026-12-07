/-
Adapted from: here:o063
Written in this workspace using the accepted finite probability and root APIs.
-/

import Submission.Lib.BR3ApertureCoherence.CoarseScoreSplitting
import Submission.Lib.BR3PacketScore.TransportBridge
import Submission.Lib.BR3RootSupremum.Mixtures

namespace Submission.Lib.BR3ApertureCoherence

open scoped Classical

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3RootSupremum

section Finite

variable {Ω J X Y Z : Type*} [Fintype Ω] [Fintype J] [Fintype X]
  [Fintype Y] [Fintype Z] [MeasurableSpace Ω] [MeasurableSpace J]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]

omit [Fintype J] [Fintype Y] [Fintype Z] [MeasurableSpace J]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass J]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
/-- The canonical finite-observation entropy is the mass entropy of its
actual finite marginal. -/
theorem entropy_table_eq_massEntropy (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hprob : ∑ ω, p ω = 1) (x : Ω → X) :
    entropy (tableMeasure p) x =
      Submission.Lib.BR3Transport.massEntropy (fiberMass p x) := by
  rw [entropy_table p hp hprob x, massEntropy_eq_neg_sum, sum_neg_distrib]
  rfl

variable (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
  (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
  (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
  (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)

include hjoint hqprob in
omit [Fintype J] [MeasurableSpace Ω] [MeasurableSpace J]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
  [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass X]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
/-- Exact pointwise disintegration determines the tag marginal, including
the zero-mass tags. -/
theorem partition_fiberMass (j : J) : fiberMass p tag j = π j := by
  classical
  unfold fiberMass
  simp_rw [hjoint, ← mul_sum, hqprob, mul_one]

include hp hprob hq hqprob hjoint

omit [Fintype Y] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
/-- Retaining the conditioning tag gives the entropy chain rule for the
actual normalized conditional sample laws. -/
theorem entropy_partition_joint (x : Ω → X) :
    entropy (tableMeasure p) (fun ω => (tag ω, x ω)) =
      entropy (tableMeasure p) tag + ∑ j, π j * entropy (tableMeasure (q j)) x := by
  classical
  have htag : fiberMass p tag = π := funext (partition_fiberMass p tag π q hqprob hjoint)
  have hfiber (j : J) (a : X) :
      fiberMass p (fun ω => (tag ω, x ω)) (j, a) = π j * fiberMass (q j) x a := by
    unfold fiberMass
    rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    by_cases hx : x ω = a
    · simp only [Prod.mk.injEq, hx, and_true, ite_true]
      exact hjoint ω j
    · simp [Prod.mk.injEq, hx]
  have hsum (j : J) : ∑ a, fiberMass (q j) x a = 1 := by
    have hh := fiber_sum_mul (q j) x (fun _ => (1 : ℝ))
    simpa only [mul_one, hqprob] using hh
  rw [entropy_table_eq_massEntropy p hp hprob,
    entropy_table_eq_massEntropy p hp hprob]
  simp_rw [entropy_table_eq_massEntropy (q _) (hq _) (hqprob _), htag]
  have hf : fiberMass p (fun ω => (tag ω, x ω)) =
      (fun ja : J × X => π ja.1 * fiberMass (q ja.1) x ja.2) := by
    funext ja
    exact hfiber ja.1 ja.2
  rw [hf]
  exact massEntropy_join π (fun j => fiberMass (q j) x) hsum

omit [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
/-- Conditional entropy with the partition retained is the exact weighted
average on the conditional sample laws. -/
theorem conditional_partition_average (x : Ω → X) (y : Ω → Y) :
    conditional (tableMeasure p) x (fun ω => (tag ω, y ω)) =
      ∑ j, π j * conditional (tableMeasure (q j)) x y := by
  have hswap := entropy_comp_injective (tableMeasure p)
    (Measurable.of_discrete : Measurable (fun ω => (x ω, tag ω, y ω)))
    (fun z : X × J × Y => (z.2.1, z.1, z.2.2)) (by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2))
  simp only [Function.comp_def] at hswap
  unfold conditional
  rw [← hswap, entropy_partition_joint p tag π q hp hprob hq hqprob hjoint,
    entropy_partition_joint p tag π q hp hprob hq hqprob hjoint]
  simp only [mul_sub, sum_sub_distrib]
  ring

omit [Fintype Y] [Fintype Z] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
theorem conditional_partition_entropy (x : Ω → X) :
    conditional (tableMeasure p) x tag = ∑ j, π j * entropy (tableMeasure (q j)) x := by
  unfold conditional
  rw [entropy_swap (tableMeasure p) (Measurable.of_discrete : Measurable x)
      (Measurable.of_discrete : Measurable tag),
    entropy_partition_joint p tag π q hp hprob hq hqprob hjoint]
  ring

omit [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
/-- Conditional information is the average of the exact mutual
information on each normalized conditional sample law. -/
theorem information_partition_average (x : Ω → X) (y : Ω → Y) :
    information (tableMeasure p) x y tag =
      ∑ j, π j * mutualInformation (tableMeasure (q j)) x y := by
  have hswap := conditional_comp_injective (tableMeasure p)
    (Measurable.of_discrete : Measurable x)
    (Measurable.of_discrete : Measurable (fun ω => (y ω, tag ω)))
    Prod.swap Prod.swap_injective
  simp only [Function.comp_def, Prod.swap_prod_mk] at hswap
  rw [information_eq_conditional, ← hswap,
    conditional_partition_entropy p tag π q hp hprob hq hqprob hjoint,
    conditional_partition_average p tag π q hp hprob hq hqprob hjoint]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [← mul_sub]
  congr 1
  unfold mutualInformation conditional
  ring

/-- Averaging the actual conditional observation scores gives the
partitioned information score on the original sample law, exactly. -/
theorem partition_score_average (x : Ω → X) (y : Ω → Y) (time : Ω → Z) (ell weight : ℝ) :
    (∑ j, π j * (weight - mutualInformation (tableMeasure (q j)) x y / ell +
      2 * conditional (tableMeasure (q j)) time x / ell)) =
      weight - information (tableMeasure p) x y tag / ell +
        2 * conditional (tableMeasure p) time (fun ω => (tag ω, x ω)) / ell := by
  have hπsum : ∑ j, π j = 1 := by
    have hh := fiber_sum_mul p tag (fun _ => (1 : ℝ))
    simp only [mul_one, hprob, partition_fiberMass p tag π q hqprob hjoint] at hh
    exact hh
  rw [information_partition_average p tag π q hp hprob hq hqprob hjoint,
    conditional_partition_average p tag π q hp hprob hq hqprob hjoint]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, hπsum, one_mul, mul_div_assoc, mul_left_comm, sum_div, mul_sum]

end Finite

section Construction

variable {Ω J : Type*} [Fintype Ω] [Fintype J]
  [MeasurableSpace Ω] [MeasurableSpace J]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]

omit [Fintype J] [MeasurableSpace Ω] [MeasurableSpace J]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass J] in
/-- Every finite partition has normalized conditional laws on the SAME
sample space. A zero-mass class uses the original law as a harmless
completion, so all component laws are normalized. -/
theorem exists_normalized_partition_laws (p : Ω → ℝ) (tag : Ω → J)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    ∃ q : J → Ω → ℝ,
      (∀ j ω, 0 ≤ q j ω) ∧ (∀ j, ∑ ω, q j ω = 1) ∧
      ∀ ω j, (if tag ω = j then p ω else 0) = fiberMass p tag j * q j ω := by
  classical
  let π := fiberMass p tag
  let q := fun j ω => if 0 < π j then (if tag ω = j then p ω / π j else 0) else p ω
  have hπ (j : J) : 0 ≤ π j := by
    exact sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]
  have hq (j : J) (ω : Ω) : 0 ≤ q j ω := by
    dsimp only [q]
    split_ifs with hj hω
    · exact div_nonneg (hp ω) (hπ j)
    · exact le_rfl
    · exact hp ω
  have hqprob (j : J) : ∑ ω, q j ω = 1 := by
    by_cases hj : 0 < π j
    · simp only [q, hj, ite_true]
      have hh : (fun ω => if tag ω = j then p ω / π j else 0) =
          (fun ω => (if tag ω = j then p ω else 0) / π j) := by
        funext ω
        split_ifs <;> simp
      rw [hh, ← sum_div]
      exact div_self hj.ne'
    · simpa only [q, hj, ite_false] using hprob
  refine ⟨q, hq, hqprob, ?_⟩
  intro ω j
  by_cases hj : 0 < π j
  · dsimp only [q]
    rw [ite_eq_left hj]
    split_ifs with hω
    · exact (mul_div_cancel₀ (p ω) hj.ne').symm
    · simp
  · have hz : π j = 0 := le_antisymm (le_of_not_gt hj) (hπ j)
    have hzero : (if tag ω = j then p ω else 0) = 0 := by
      apply le_antisymm
      · have hh := single_le_sum
          (f := fun v => if tag v = j then p v else 0)
          (fun v _ => by split_ifs <;> simp [hp v]) (mem_univ ω)
        exact hh.trans_eq hz
      · split_ifs <;> simp [hp ω]
    change (if tag ω = j then p ω else 0) = π j * q j ω
    rw [hzero, hz, zero_mul]

end Construction

end Submission.Lib.BR3ApertureCoherence
