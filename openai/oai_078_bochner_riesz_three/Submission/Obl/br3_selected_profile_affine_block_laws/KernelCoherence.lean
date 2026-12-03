/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/KernelCoherence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/KernelCoherence.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Lib.BR3RootSupremum.KernelExtension
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketCut.AlignmentEntropy

/-!
The incoming predecessor is sampled over its prescribed base while the entire
old sample is kept. The base may be `(particle, time prefix)` and the old
sample may carry all later stochastic observations. Later restrictions are
charged by their density increase, rather than being resampled again.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.KernelCoherence

open Finset MeasureTheory
open Submission.Lib.BR3Transport (fiberMass)
open Submission.Lib.BR3RootSupremum

variable {O B D S : Type*} [Fintype O] [Fintype D]

noncomputable def joint [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ) : O × D → ℝ :=
  fun ω => adjoinedKernelLaw p base q ω.1 ω.2

theorem joint_nonneg [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    ∀ ω, 0 ≤ joint p base q ω := by
  intro ω
  exact (adjoinedKernelLaw_spec p base q hp hq hrow).1 ω.1 ω.2

theorem joint_old_marginal [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) (o : O) :
    ∑ d, joint p base q (o, d) = p o :=
  (adjoinedKernelLaw_spec p base q hp hq hrow).2.1 o

theorem joint_sum [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    ∑ ω, joint p base q ω = ∑ o, p o := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun o _ => joint_old_marginal p base q hp hq hrow o

/-- Every statistic of the old sample has exactly its old marginal. -/
theorem joint_old_fiber [DecidableEq B] [DecidableEq S]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b)
    (X : O → S) (s : S) :
    fiberMass (joint p base q) (fun ω => X ω.1) s = fiberMass p X s := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro o _
  by_cases h : X o = s
  · simp only [h, ite_true]
    exact joint_old_marginal p base q hp hq hrow o
  · simp only [h, ite_false, sum_const_zero]

/-- The incoming predecessor has the prescribed joint law with its base. -/
theorem joint_new_fiber [DecidableEq B] [DecidableEq D]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) (b : B) (d : D) :
    fiberMass (joint p base q) (fun ω => (ω.2, base ω.1)) (d, b) = q b d := by
  classical
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  convert (adjoinedKernelLaw_spec p base q hp hq hrow).2.2.1 b d using 1
  apply sum_congr rfl
  intro o _
  by_cases h : base o = b
  · simp [Prod.mk.injEq, h, joint]
  · simp [Prod.mk.injEq, h]

/-- Raw fiber factorization for any later label on the old sample and the
new predecessor, over their shared base. It includes zero-mass fibers. -/
theorem joint_factorization [DecidableEq B] [DecidableEq D] [DecidableEq S]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b)
    (X : O → S) (s : S) (b : B) (d : D) :
    fiberMass (joint p base q) (fun ω => (X ω.1, ω.2, base ω.1)) (s, d, b) *
        fiberMass (joint p base q) (fun ω => base ω.1) b =
      fiberMass (joint p base q) (fun ω => (X ω.1, base ω.1)) (s, b) *
        fiberMass (joint p base q) (fun ω => (ω.2, base ω.1)) (d, b) := by
  classical
  rw [joint_old_fiber p base q hp hq hrow base b,
    joint_old_fiber p base q hp hq hrow (fun o => (X o, base o)) (s, b),
    joint_new_fiber p base q hp hq hrow b d]
  have hfiber : fiberMass (joint p base q)
      (fun ω => (X ω.1, ω.2, base ω.1)) (s, d, b) =
      ∑ o, if X o = s ∧ base o = b then adjoinedKernelLaw p base q o d else 0 := by
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro o _
    by_cases hX : X o = s <;> by_cases hB : base o = b <;>
      simp [Prod.mk.injEq, hX, hB, joint]
  rw [hfiber]
  simpa only [fiberMass, Prod.mk.injEq] using
    adjoinedKernelLaw_factorization p base q hp hq hrow X s b d

section Information

open Submission.Lib.BR3PacketFinite.Information

/- The finite mass bridge also occurs in this tree's o054, x0253,
EntropyTables.lean. The equality instances are eliminated sample by sample. -/
private theorem packet_mass_eq {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (X : Ω → A) (a : A) :
    Submission.Lib.BR3PacketFinite.Information.fiberMass p X a =
      Submission.Lib.BR3Transport.fiberMass p X a := by
  classical
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
    Submission.Lib.BR3Transport.fiberMass
  apply sum_congr rfl
  intro ω _
  by_cases h : X ω = a <;> simp only [h, ↓reduceIte]

variable [Fintype B] [Fintype S] [DecidableEq B]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace B] [MeasurableSingletonClass B]
  [MeasurableSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The constructed extension has exactly zero conditional dependence,
without any restriction on the old label alphabet. -/
theorem joint_information_eq_zero
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = Submission.Lib.BR3Transport.fiberMass p base b)
    (hp1 : ∑ o, p o = 1) (X : O → S) :
    information (tableMeasure (joint p base q)) (fun ω => X ω.1)
      Prod.snd (fun ω => base ω.1) = 0 := by
  classical
  apply information_eq_zero_of_fiber_factorization (joint p base q)
    (joint_nonneg p base q hp hq hrow) ((joint_sum p base q hp hq hrow).trans hp1)
  intro ω _
  simpa only [packet_mass_eq] using
    joint_factorization p base q hp hq hrow X (X ω.1) (base ω.1) ω.2

/-- Every subsequent normalized law with density at most `K` has at most
`log K` of conditional dependence over the same prescribed base. -/
theorem joint_information_le_log
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = Submission.Lib.BR3Transport.fiberMass p base b)
    (hp1 : ∑ o, p o = 1) (X : O → S)
    (v : O × D → ℝ) (hv : ∀ ω, 0 ≤ v ω) (hv1 : ∑ ω, v ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, v ω ≤ K * joint p base q ω) :
    information (tableMeasure v) (fun ω => X ω.1) Prod.snd
      (fun ω => base ω.1) ≤ Real.log K := by
  classical
  apply information_le_log_of_factorization_domination (joint p base q) v
    (joint_nonneg p base q hp hq hrow) hv
    ((joint_sum p base q hp hq hrow).trans hp1) hv1 hK hdom
  intro ω _
  simpa only [packet_mass_eq] using
    joint_factorization p base q hp hq hrow X (X ω.1) (base ω.1) ω.2

end Information

section Prefix

open Submission.Lib.BR3PacketFinite.Information

variable {Ω T C X Y : Type*} [MeasurableSpace Ω]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Removing the time prefix from the conditioning costs at most its
conditional entropy under the current law. -/
theorem information_le_prefix_entropy
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (timeCell : Ω → C) (x : Ω → X) (y : Ω → Y)
    (hT : Measurable particle) (hC : Measurable timeCell)
    (hX : Measurable x) (hY : Measurable y) :
    information μ x y particle ≤ conditional μ timeCell particle +
      information μ x y (fun ω => (particle ω, timeCell ω)) := by
  have hchange := Submission.Lib.BR3PacketCut.information_change_conditioning_le
    μ x y particle (fun ω => (particle ω, timeCell ω)) hX hY hT (hT.prodMk hC)
  have hfirst : conditional μ (fun ω => (particle ω, timeCell ω)) particle =
      conditional μ timeCell particle := by
    have he := entropy_comp_injective μ (hT.prodMk hC)
      (fun z : T × C => (z, z.1)) (fun _ _ h => congrArg Prod.fst h)
    change entropy μ (fun ω => ((particle ω, timeCell ω), particle ω)) =
      entropy μ (fun ω => (particle ω, timeCell ω)) at he
    unfold conditional
    rw [he, entropy_swap μ hT hC]
  have hsecond : conditional μ particle
      (fun ω => (x ω, particle ω, timeCell ω)) = 0 := by
    have he := entropy_comp_injective μ (hX.prodMk (hT.prodMk hC))
      (fun z : X × T × C => (z.2.1, z)) (fun _ _ h => congrArg Prod.snd h)
    change entropy μ (fun ω => (particle ω, x ω, particle ω, timeCell ω)) =
      entropy μ (fun ω => (x ω, particle ω, timeCell ω)) at he
    unfold conditional
    rw [he, sub_self]
  rw [hfirst, hsecond, add_zero] at hchange
  linarith

end Prefix

section Predecessor

open Submission.Lib.BR3PacketFinite.Information

variable {T C : Type*} [Fintype T] [Fintype C] [Fintype S]
  [DecidableEq T] [DecidableEq C]
  [MeasurableSpace O] [MeasurableSingletonClass O]
  [MeasurableSpace D] [MeasurableSingletonClass D]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace C] [MeasurableSingletonClass C]

/-- Coherence's dependence bound on the actual extended and restricted law.
The old time is a statistic of the retained old sample. The incoming label
uses only the original particle and its prescribed time prefix. -/
theorem predecessor_dependence_le
    (p : O → ℝ) (particle : O → T) (timeCell : O → C)
    (q : (T × C) → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d =
      Submission.Lib.BR3Transport.fiberMass p (fun o => (particle o, timeCell o)) b)
    (hp1 : ∑ o, p o = 1) (later : O → S)
    (v : O × D → ℝ) (hv : ∀ ω, 0 ≤ v ω) (hv1 : ∑ ω, v ω = 1)
    {K : ℝ} (hK : 0 < K)
    (hdom : ∀ ω, v ω ≤ K * joint p (fun o => (particle o, timeCell o)) q ω) :
    information (tableMeasure v) (fun ω => later ω.1) Prod.snd
        (fun ω => particle ω.1) ≤
      conditional (tableMeasure v) (fun ω => timeCell ω.1) (fun ω => particle ω.1) +
        Real.log K := by
  classical
  have := tableMeasure_probability v hv hv1
  have hbase := joint_information_le_log p (fun o => (particle o, timeCell o))
    q hp hq hrow hp1 later v hv hv1 hK hdom
  exact (information_le_prefix_entropy (tableMeasure v)
    (fun ω => particle ω.1) (fun ω => timeCell ω.1) (fun ω => later ω.1) Prod.snd
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete).trans (add_le_add le_rfl hbase)

/-- When the common aperture recovers the time prefix, its conditional
entropy pays the entire coherence cost, apart from the density loss. -/
theorem predecessor_dependence_le_common
    {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : O → ℝ) (particle : O → T) (timeCell : O → C)
    (q : (T × C) → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d =
      Submission.Lib.BR3Transport.fiberMass p (fun o => (particle o, timeCell o)) b)
    (hp1 : ∑ o, p o = 1) (later : O → S)
    (v : O × D → ℝ) (hv : ∀ ω, 0 ≤ v ω) (hv1 : ∑ ω, v ω = 1)
    {K : ℝ} (hK : 0 < K)
    (hdom : ∀ ω, v ω ≤ K * joint p (fun o => (particle o, timeCell o)) q ω)
    (common : O × D → A) (decode : A → C)
    (hdecode : (fun ω => decode (common ω)) =ᵐ[tableMeasure v] (fun ω => timeCell ω.1)) :
    information (tableMeasure v) (fun ω => later ω.1) Prod.snd
        (fun ω => particle ω.1) ≤
      conditional (tableMeasure v) common (fun ω => particle ω.1) + Real.log K := by
  classical
  have := tableMeasure_probability v hv hv1
  have hd : conditional (tableMeasure v) (fun ω => timeCell ω.1) common ≤ 0 := by
    simpa only [Nat.cast_one, Real.log_one] using
      conditional_le_log_card_of_ae_code (tableMeasure v) (fun _ => (0 : Fin 1))
        Measurable.of_discrete Measurable.of_discrete (fun a _ => decode a) hdecode
  have hcmp := conditional_comparison (tableMeasure v)
    (Measurable.of_discrete : Measurable (fun ω : O × D => timeCell ω.1))
    (Measurable.of_discrete : Measurable (fun ω : O × D => particle ω.1))
    (Measurable.of_discrete : Measurable common)
  have hdep := predecessor_dependence_le p particle timeCell q hp hq hrow hp1
    later v hv hv1 hK hdom
  linarith

end Predecessor

end Submission.Obl.br3_selected_profile_affine_block_laws.KernelCoherence
