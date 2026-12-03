/-
Adapted from: here:o063
Finite observations, exact same-time replicas, and scores on the original law.
Written by x0237; canonical accepted BR3PacketAssembly APIs are imported.
-/

import Submission.Lib.BR3PacketCut.ConditionalCopies
import Submission.Lib.BR3PacketCut.AlignmentEntropy
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere
import Submission.Lib.BR3ApertureCoherence.CommonInformation

namespace Submission.Lib.BR3ApertureCoherence

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketCut

/-- Refine the particle by its actual finite time label before sampling
conditional replicas. The additional time coordinate is deterministic. -/
noncomputable def timeRefinedTable {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (u : Fin n × Fin k) (j : Fin m) : ℝ :=
  if c j = u.2 then p u.1 j else 0

/-- Two copies of the original aperture sampled at the SAME actual time
and particle, using the accepted faithful resampling construction. -/
noncomputable def sharedTimeReplicaLaw {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (z : ((Fin n × Fin k) × Fin m) × Fin m) : ℝ :=
  conditionalCopyLaw (timeRefinedTable p c) z

theorem timeRefinedTable_nonneg {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j) :
    ∀ u j, 0 ≤ timeRefinedTable p c u j := by
  intro u j
  exact ite_nonneg (hp _ _) le_rfl

theorem timeRefinedTable_time_sum {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (i : Fin n) (j : Fin m) :
    (∑ s, timeRefinedTable p c (i, s) j) = p i j := by
  classical
  simp [timeRefinedTable]

theorem sharedTimeReplicaLaw_nonneg {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (z : ((Fin n × Fin k) × Fin m) × Fin m) :
    0 ≤ sharedTimeReplicaLaw p c z :=
  conditionalCopyLaw_nonneg _ (timeRefinedTable_nonneg p c hp) z

/-- Each copy has exactly the original joint law, including repeated times
and zero rows. -/
theorem sharedTimeReplicaLaw_marginals {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j) (i : Fin n) (j : Fin m) :
    (∑ s, ∑ l, sharedTimeReplicaLaw p c (((i, s), j), l)) = p i j ∧
    (∑ s, ∑ l, sharedTimeReplicaLaw p c (((i, s), l), j)) = p i j := by
  have hrow := conditionalCopyLaw_row (timeRefinedTable p c) (timeRefinedTable_nonneg p c hp)
  constructor
  · simp only [sharedTimeReplicaLaw, hrow]
    exact timeRefinedTable_time_sum p c i j
  · have hswap (s : Fin k) (l : Fin m) :
        sharedTimeReplicaLaw p c (((i, s), l), j) =
          sharedTimeReplicaLaw p c (((i, s), j), l) := by
      simp only [sharedTimeReplicaLaw, conditionalCopyLaw_eq]
      ring
    simp_rw [hswap, sharedTimeReplicaLaw, hrow]
    exact timeRefinedTable_time_sum p c i j

theorem sharedTimeReplicaLaw_probability {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) :
    (∑ z, sharedTimeReplicaLaw p c z) = 1 := by
  apply conditionalCopyLaw_sum _ (timeRefinedTable_nonneg p c hp)
  rw [Fintype.sum_prod_type]
  calc
    (∑ i, ∑ s, ∑ j, timeRefinedTable p c (i, s) j) = ∑ i, ∑ j, p i j := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [timeRefinedTable_time_sum]
    _ = 1 := hprob

/-- Positive replicas are original positive edges at the same recorded time. -/
theorem sharedTimeReplicaLaw_support {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (z : ((Fin n × Fin k) × Fin m) × Fin m)
    (hz : 0 < sharedTimeReplicaLaw p c z) :
    0 < p z.1.1.1 z.1.2 ∧ 0 < p z.1.1.1 z.2 ∧
      c z.1.2 = z.1.1.2 ∧ c z.2 = z.1.1.2 := by
  have hpos (j : Fin m) (hj : j = z.1.2 ∨ j = z.2) :
      0 < timeRefinedTable p c z.1.1 j := by
    by_contra! hn
    have heq : timeRefinedTable p c z.1.1 j = 0 :=
      le_antisymm hn (timeRefinedTable_nonneg p c hp _ _)
    rcases hj with rfl | rfl
    · simp [sharedTimeReplicaLaw, conditionalCopyLaw_eq, heq] at hz
    · simp [sharedTimeReplicaLaw, conditionalCopyLaw_eq, heq] at hz
  have hleft := hpos _ (Or.inl rfl)
  have hright := hpos _ (Or.inr rfl)
  have hc₁ : c z.1.2 = z.1.1.2 := by
    by_contra hn
    simp [timeRefinedTable, hn] at hleft
  have hc₂ : c z.2 = z.1.1.2 := by
    by_contra hn
    simp [timeRefinedTable, hn] at hright
  exact ⟨by simpa [timeRefinedTable, hc₁] using hleft,
    by simpa [timeRefinedTable, hc₂] using hright, hc₁, hc₂⟩

/-- The exact conditional product on raw fibers, in the entropy API's
normalization. This is inherited from the accepted conditional-copy law. -/
theorem sharedTimeReplicaLaw_factorization {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (z : ((Fin n × Fin k) × Fin m) × Fin m)
    (hz : 0 < sharedTimeReplicaLaw p c z) :
    fiberMass (sharedTimeReplicaLaw p c) (fun u => (u.1.2, u.2, u.1.1))
        (z.1.2, z.2, z.1.1) *
      fiberMass (sharedTimeReplicaLaw p c) (fun u => u.1.1) z.1.1 =
    fiberMass (sharedTimeReplicaLaw p c) (fun u => (u.1.2, u.1.1)) (z.1.2, z.1.1) *
      fiberMass (sharedTimeReplicaLaw p c) (fun u => (u.2, u.1.1)) (z.2, z.1.1) := by
  classical
  have hh := conditionalCopyLaw_factorization (timeRefinedTable p c)
    (timeRefinedTable_nonneg p c hp) (fun _ j => j) (fun _ j => j) (fun _ => ()) z hz
  simp only [sharedTimeReplicaLaw, fiberMass, Prod.mk.injEq, and_true] at hh ⊢
  convert hh using 2
  apply sum_congr rfl
  intro u _
  by_cases hu : u.1.1 = z.1.1 <;> simp [hu]

/-- The replicas have zero conditional information over (particle,time).
Over the particle alone, their entire dependence is the shared time. -/
theorem sharedTimeReplicaLaw_information_zero {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) :
    information (tableMeasure (sharedTimeReplicaLaw p c))
      (fun z => z.1.2) Prod.snd (fun z => z.1.1) = 0 := by
  exact information_eq_zero_of_fiber_factorization (sharedTimeReplicaLaw p c)
    (sharedTimeReplicaLaw_nonneg p c hp) (sharedTimeReplicaLaw_probability p c hp hprob)
    (fun z => z.1.2) Prod.snd (fun z => z.1.1) (sharedTimeReplicaLaw_factorization p c hp)

/-- Any table supported on positive replica edges retains the common time
almost everywhere, including after selection of an angular bin. -/
theorem sharedTimeReplicaLaw_ae_time {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (q : (((Fin n × Fin k) × Fin m) × Fin m) → ℝ) (hq : ∀ z, 0 ≤ q z)
    (hsupport : ∀ z, 0 < q z → 0 < sharedTimeReplicaLaw p c z) :
    ∀ᵐ z ∂tableMeasure q, c z.1.2 = z.1.1.2 ∧ c z.2 = z.1.1.2 := by
  filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive q hq] with z hz
  exact (sharedTimeReplicaLaw_support p c hp z (hsupport z hz)).2.2


/-- Forgetting the time in the conditioning leaves exactly its conditional
entropy as the dependence of the actual pair of replicas. -/
theorem sharedTimeReplicaLaw_information_time {n m k : ℕ} (p : Fin n → Fin m → ℝ)
    (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1) :
    information (tableMeasure (sharedTimeReplicaLaw p c))
      (fun z => z.1.2) Prod.snd (fun z => z.1.1.1) =
    conditional (tableMeasure (sharedTimeReplicaLaw p c))
      (fun z => z.1.1.2) (fun z => z.1.1.1) := by
  classical
  let R := sharedTimeReplicaLaw p c
  have hR := sharedTimeReplicaLaw_nonneg p c hp
  have hae := sharedTimeReplicaLaw_ae_time p c hp R hR (fun _ hz => hz)
  have hindep : information (tableMeasure R) (fun z => z.1.2) Prod.snd
      (fun z => (z.1.1.2, z.1.1.1)) = 0 := by
    have hh := information_condition_injective (tableMeasure R)
      (fun z => z.1.2) Prod.snd (fun z => z.1.1)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      Prod.swap (Equiv.prodComm (Fin n) (Fin k)).injective
    exact hh.trans (sharedTimeReplicaLaw_information_zero p c hp hprob)
  exact information_shared_statistic_of_zero (tableMeasure R)
    (fun z => z.1.2) Prod.snd (fun z => z.1.1.1) (fun z => z.1.1.2)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete c c
    (hae.mono fun _ hz => hz.1.symm) (hae.mono fun _ hz => hz.2.symm) hindep


/-- Selecting any positive-mass angular bin costs at most its logarithmic
mass in the residual conditional dependence of the SAME two replicas. -/
theorem sharedTimeReplicaLaw_event_information {n m k : ℕ}
    (p : Fin n → Fin m → ℝ) (c : Fin m → Fin k) (hp : ∀ i j, 0 ≤ p i j)
    (hprob : (∑ i, ∑ j, p i j) = 1)
    (event : ((Fin n × Fin k) × Fin m) × Fin m → Prop) [DecidablePred event]
    {a : ℝ} (ha : 0 < a)
    (hmass : (∑ z, if event z then sharedTimeReplicaLaw p c z else 0) = a) :
    let q := fun z => if event z then sharedTimeReplicaLaw p c z / a else 0
    information (tableMeasure q) (fun z => z.1.2) Prod.snd (fun z => z.1.1.1) ≤
      conditional (tableMeasure q) (fun z => z.1.1.2) (fun z => z.1.1.1) + Real.log (1 / a) := by
  classical
  let R := sharedTimeReplicaLaw p c
  let q := fun z => if event z then R z / a else 0
  have hq (z) : 0 ≤ q z := ite_nonneg
    (div_nonneg (sharedTimeReplicaLaw_nonneg p c hp z) ha.le) le_rfl
  have hsupp (z) (hz : 0 < q z) : 0 < R z := by
    dsimp only [q] at hz
    split_ifs at hz with he
    · exact (div_pos_iff_of_pos_right ha).mp hz
    · exact (lt_irrefl _ hz).elim
  have hae := sharedTimeReplicaLaw_ae_time p c hp q hq hsupp
  have hinfo := conditional_product_event_information R (sharedTimeReplicaLaw_nonneg p c hp)
    (sharedTimeReplicaLaw_probability p c hp hprob) event ha hmass
    (fun z => z.1.2) Prod.snd (fun z => z.1.1) (sharedTimeReplicaLaw_factorization p c hp)
  have hswap := information_condition_injective (tableMeasure q)
    (fun z => z.1.2) Prod.snd (fun z => z.1.1)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Prod.swap (Equiv.prodComm (Fin n) (Fin k)).injective
  have hshared := information_shared_statistic (tableMeasure q)
    (fun z => z.1.2) Prod.snd (fun z => z.1.1.1) (fun z => z.1.1.2)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete c c
    (hae.mono fun _ hz => hz.1.symm) (hae.mono fun _ hz => hz.2.symm)
  change information (tableMeasure q) _ _ _ ≤ conditional (tableMeasure q) _ _ + _
  simp only [Function.comp_def, Prod.swap] at hswap
  rw [hshared, hswap]
  exact add_le_add le_rfl hinfo

end Submission.Lib.BR3ApertureCoherence
