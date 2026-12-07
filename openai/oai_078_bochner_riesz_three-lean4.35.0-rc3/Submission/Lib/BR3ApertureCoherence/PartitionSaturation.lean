/-
Adapted from: here:o063
Written in this workspace using the accepted finite probability and root APIs.
-/

import Submission.Lib.BR3ApertureCoherence.CoarseScoreSplitting
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3RootSupremum.Supremum
import Submission.Lib.BR3PacketCut.TagSelection

namespace Submission.Lib.BR3ApertureCoherence

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum

section Information

variable {Ω P G J C : Type*}
  [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace G]
  [MeasurableSpace J] [MeasurableSpace C]
  [Fintype P] [Fintype G] [Fintype J] [Fintype C]
  [MeasurableSingletonClass P] [MeasurableSingletonClass G]
  [MeasurableSingletonClass J] [MeasurableSingletonClass C]

omit [Fintype C] [MeasurableSingletonClass C] in
/-- Conditioning a score on a finite partition pays its two exact
information costs, with every entropy computed on the original law. -/
theorem partition_score_identity (μ : Measure Ω)
    (T : Ω → P) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (htag : Measurable tag)
    (ell weight : ℝ) :
    weight - information μ T obs tag / ell +
        2 * conditional μ time (fun ω => (tag ω, T ω)) / ell =
      (weight - mutualInformation μ T obs / ell + 2 * conditional μ time T / ell) +
        mutualInformation μ T tag / ell -
        (information μ T tag obs + 2 * information μ time tag T) / ell := by
  have hh := mutual_information_two_orders μ T obs tag hT hobs htag
  rw [information_eq_conditional (X := time) (Y := tag) (Z := T)]
  linear_combination (1 / ell) * hh

omit [Fintype C] [MeasurableSingletonClass C] in
/-- The mean of conditional root benchmarks may increase by the particle
information in the partition. Subtracting it leaves only the exact
partition information errors in the saturation deficit. -/
theorem partition_saturation_ge (μ : Measure Ω)
    (T : Ω → P) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (htag : Measurable tag)
    (ell weight root rootMean : ℝ)
    (hroot : rootMean ≤ root + mutualInformation μ T tag / ell) :
    (weight - mutualInformation μ T obs / ell + 2 * conditional μ time T / ell) - root -
        (information μ T tag obs + 2 * information μ time tag T) / ell ≤
      (weight - information μ T obs tag / ell +
        2 * conditional μ time (fun ω => (tag ω, T ω)) / ell) - rootMean := by
  rw [partition_score_identity μ T obs tag time hT hobs htag ell weight]
  linarith

/-- A partition into a fixed number of classes loses at most three times
its entropy in the mean saturation deficit. No lower class-mass bound is
needed for this averaging statement. -/
theorem partition_saturation_ge_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (htag : Measurable tag) (htime : Measurable time)
    (ell weight root rootMean : ℝ) (hell : 0 < ell)
    (hroot : rootMean ≤ root + mutualInformation μ T tag / ell) :
    (weight - mutualInformation μ T obs / ell + 2 * conditional μ time T / ell) - root -
        3 * entropy μ tag / ell ≤
      (weight - information μ T obs tag / ell +
        2 * conditional μ time (fun ω => (tag ω, T ω)) / ell) - rootMean := by
  have h₁ := Submission.Lib.BR3PacketCut.information_le_first_conditional
    μ tag T obs htag hT hobs
  have h₂ := Submission.Lib.BR3PacketCut.information_le_first_conditional
    μ tag time T htag htime hT
  rw [information_symm μ htag hT hobs] at h₁
  rw [information_symm μ htag htime hT] at h₂
  have he₁ := conditional_le_entropy μ htag hobs
  have he₂ := conditional_le_entropy μ htag hT
  have he : information μ T tag obs + 2 * information μ time tag T ≤ 3 * entropy μ tag := by
    linarith
  have hd := div_le_div_of_nonneg_right he hell.le
  have hh := partition_saturation_ge μ T obs tag time hT hobs htag ell weight root rootMean hroot
  linarith

theorem partition_saturation_ge_log_card (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → P) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (hT : Measurable T) (hobs : Measurable obs) (htag : Measurable tag) (htime : Measurable time)
    (ell weight root rootMean : ℝ) (hell : 0 < ell)
    (hroot : rootMean ≤ root + mutualInformation μ T tag / ell) :
    (weight - mutualInformation μ T obs / ell + 2 * conditional μ time T / ell) - root -
        3 * Real.log (Fintype.card J) / ell ≤
      (weight - information μ T obs tag / ell +
        2 * conditional μ time (fun ω => (tag ω, T ω)) / ell) - rootMean := by
  have hh := partition_saturation_ge_entropy μ T obs tag time hT hobs htag htime
    ell weight root rootMean hell hroot
  have hd := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (entropy_le_log_card μ tag) (by norm_num : (0 : ℝ) ≤ 3)) hell.le
  linarith

end Information

/-- A normalized finite particle law always has a finite root upper
bound on a bounded horizon. No coordinate norm assumption is required. -/
theorem rootBound_of_probability {n : ℕ} {ρ γ L : ℝ} {μ : Fin n → ℝ}
    {V A₀ : Fin n → ℂ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : ∀ i, 0 ≤ μ i) (hμsum : ∑ i, μ i = 1) :
    RootBound ρ γ L μ V A₀ (2 * L) := by
  apply Submission.Lib.BR3CapRoot.rootBound_of_capMassBound hρ hρ1 μ V A₀ hμsum
  intro B A R Z W hB hBA hAL _
  have hw : (1 + γ) * B + (1 - γ) * A - 2 * L ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (hBA.trans hAL) (by linarith : 0 ≤ 1 + γ)
    have h₂ := mul_le_mul_of_nonneg_left hAL (by linarith : 0 ≤ 1 - γ)
    nlinarith
  apply le_trans _ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le hw)
  rw [← hμsum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hμ i)

/-- The finite-table root information and the original-law mutual
information coincide for an actual pushed observation. -/
theorem tableInformation_pushTable {Ω P J : Type*}
    [Fintype Ω] [Fintype P] [Fintype J] [DecidableEq P] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace J]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass P] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (T : Ω → P) (tag : Ω → J)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    tableInformation (fun i j => pushTable p (fun ω => (T ω, tag ω)) (i, j)) =
      mutualInformation (tableMeasure p) T tag := by
  classical
  let φ := fun ω => (T ω, tag ω)
  let q := fun i j => pushTable p φ (i, j)
  have hq (i : P) (j : J) : 0 ≤ q i j := pushTable_nonneg hp _ _
  have hqprob : (∑ i, ∑ j, q i j) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact (pushTable_sum p φ).trans hprob
  have hmutual : mutualInformation (tableMeasure p) T tag =
      mutualInformation (tableMeasure (pushTable p φ)) Prod.fst Prod.snd := by
    unfold mutualInformation
    rw [← entropy_comp_push p hp φ Prod.fst Measurable.of_discrete,
      ← entropy_comp_push p hp φ Prod.snd Measurable.of_discrete,
      ← entropy_comp_push p hp φ (fun y => (y.1, y.2)) Measurable.of_discrete]
  rw [hmutual]
  change tableInformation q = mutualInformation (tableMeasure (fun y : P × J => q y.1 y.2))
    Prod.fst Prod.snd
  rw [tableInformation_eq_sum q hq, mutual_product_table_eq q hq hqprob]

/-- Conditional root suprema of an actual partition have exactly the
information budget required by the partition saturation inequalities. -/
theorem conditional_rootSupremum_pushTable_le {Ω J : Type*} {n : ℕ}
    [Fintype Ω] [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (T : Ω → Fin n) (tag : Ω → J)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    {ρ γ L h : ℝ} {V A₀ : Fin n → ℂ}
    (π : J → ℝ) (μ' : J → Fin n → ℝ) (h' : J → ℝ)
    (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hμ' : ∀ j i, 0 ≤ μ' j i) (hμ'sum : ∀ j, ∑ i, μ' j i = 1)
    (hjoint : ∀ i j, pushTable p (fun ω => (T ω, tag ω)) (i, j) = π j * μ' j i)
    (hL : 0 ≤ L)
    (Hroot : RootBound ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass p T) V A₀ h)
    (Hlocal : ∀ j, RootBound ρ γ L (μ' j) V A₀ (h' j)) :
    (∑ j, π j * rootSupremum ρ γ L (μ' j) V A₀) ≤
      rootSupremum ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass p T) V A₀ +
        mutualInformation (tableMeasure p) T tag / Real.log (1 / ρ) := by
  have hmix (i : Fin n) : (∑ j, π j * μ' j i) = Submission.Lib.BR3PacketFinite.Information.fiberMass p T i := by
    simp_rw [← hjoint i]
    exact pushTable_particle_marginal p T tag i
  have hh := conditional_rootSupremum_le π μ' h' hπ hπsum hμ' hμ'sum hmix hL Hroot Hlocal
  have htable : (fun i j => π j * μ' j i) =
      (fun i j => pushTable p (fun ω => (T ω, tag ω)) (i, j)) := by
    funext i j
    exact (hjoint i j).symm
  rw [htable, tableInformation_pushTable p T tag hp hprob] at hh
  exact hh

/-- On normalized conditional laws of an actual finite partition, the
mean deficit from the ACTUAL conditional root suprema loses only the
finite partition entropy. This preserves the original particle map and
coordinates in every class. -/
theorem finite_partition_saturation_ge_log_card {Ω J G C : Type*} {n : ℕ}
    [Fintype Ω] [Fintype J] [Fintype G] [Fintype C] [decJ : DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace G] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    [MeasurableSingletonClass G] [MeasurableSingletonClass C]
    (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (q : J → Ω → ℝ) (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) =
      Submission.Lib.BR3PacketFinite.Information.fiberMass p tag j * q j ω)
    {ρ γ L h : ℝ} {V A₀ : Fin n → ℂ} (h' : J → ℝ)
    (hell : 0 < Real.log (1 / ρ)) (hL : 0 ≤ L)
    (Hroot : RootBound ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass p T) V A₀ h)
    (Hlocal : ∀ j, RootBound ρ γ L
      (Submission.Lib.BR3PacketFinite.Information.fiberMass (q j) T) V A₀ (h' j)) (weight : ℝ) :
    (weight - mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
      2 * conditional (tableMeasure p) time T / Real.log (1 / ρ)) -
        rootSupremum ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass p T) V A₀ -
        3 * Real.log (Fintype.card J) / Real.log (1 / ρ) ≤
      ∑ j, Submission.Lib.BR3PacketFinite.Information.fiberMass p tag j *
        ((weight - mutualInformation (tableMeasure (q j)) T obs / Real.log (1 / ρ) +
          2 * conditional (tableMeasure (q j)) time T / Real.log (1 / ρ)) -
          rootSupremum ρ γ L (Submission.Lib.BR3PacketFinite.Information.fiberMass (q j) T) V A₀) := by
  classical
  let π := Submission.Lib.BR3PacketFinite.Information.fiberMass p tag
  let μ' := fun j => Submission.Lib.BR3PacketFinite.Information.fiberMass (q j) T
  have hπ (j : J) : 0 ≤ π j := sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]
  have hπsum : ∑ j, π j = 1 := by
    have hh := fiber_sum_mul p tag (fun _ => (1 : ℝ))
    simpa only [mul_one, hprob] using hh
  have hμ' (j : J) (i : Fin n) : 0 ≤ μ' j i :=
    sum_nonneg fun ω _ => by split_ifs <;> simp [hq j ω]
  have hμ'sum (j : J) : ∑ i, μ' j i = 1 := by
    have hh := fiber_sum_mul (q j) T (fun _ => (1 : ℝ))
    simpa only [mul_one, hqprob] using hh
  have hpush (i : Fin n) (j : J) :
      pushTable p (fun ω => (T ω, tag ω)) (i, j) = π j * μ' j i := by
    dsimp only [μ']
    unfold pushTable Submission.Lib.BR3PacketFinite.Information.fiberMass
    rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    by_cases hω : T ω = i
    · simp only [Prod.mk.injEq, hω, true_and, ite_true]
      exact hjoint ω j
    · simp [Prod.mk.injEq, hω]
  have hroot := conditional_rootSupremum_pushTable_le p T tag hp hprob π μ' h'
    hπ hπsum hμ' hμ'sum hpush hL Hroot Hlocal
  have : IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hprob
  have hh := partition_saturation_ge_log_card (tableMeasure p) T obs tag time
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (Real.log (1 / ρ)) weight _ _ hell hroot
  have hdec : decJ = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  rw [hdec] at hjoint
  have havg := partition_score_average p tag π q hp hprob hq hqprob hjoint
    T obs time (Real.log (1 / ρ)) weight
  rw [← havg] at hh
  simpa only [mul_sub, sum_sub_distrib] using hh

/-- Any positive-mass family of partition classes contains a positive
class with a score close to the common upper benchmark, once the mean
deficit is small. The accepted finite deficit selection supplies both
the class-mass and score estimates. -/
theorem exists_partition_class_near_score {J : Type*} [Fintype J] [Nonempty J]
    (π score : J → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (B : Finset J) (hB : 0 < ∑ j ∈ B, π j)
    {rate η κ : ℝ} (hupper : ∀ j, score j ≤ rate + κ)
    (hmean : rate - η ≤ ∑ j, π j * score j) :
    ∃ j ∈ B, (∑ j ∈ B, π j) / (4 * Fintype.card J) ≤ π j ∧
      rate + κ - 4 * (η + κ) / (∑ j ∈ B, π j) ≤ score j := by
  have hbudget : (∑ j, π j * (rate + κ - score j)) ≤ η + κ := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπsum, one_mul]
    linarith
  obtain ⟨j, hj, hjmass, hjdef⟩ := Submission.Lib.BR3PacketCut.exists_tag_with_mass_and_deficit
    π (fun j => rate + κ - score j) hπ (fun j => sub_nonneg.mpr (hupper j)) B hB hbudget
  exact ⟨j, hj, hjmass, by linarith⟩

/-- One partition class retains an entire finite family of near-saturated
scores at once. This is applied to the two original observations in an
angular band, with the error charged to the band's actual mass. -/
theorem exists_partition_class_family_near_score
    {J I : Type*} [Fintype J] [Nonempty J] [Fintype I]
    (π : J → ℝ) (score : I → J → ℝ) (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (B : Finset J) (hB : 0 < ∑ j ∈ B, π j)
    (rate η κ : I → ℝ) (hupper : ∀ i j, score i j ≤ rate i + κ i)
    (hmean : ∀ i, rate i - η i ≤ ∑ j, π j * score i j) :
    ∃ j ∈ B, (∑ j ∈ B, π j) / (4 * Fintype.card J) ≤ π j ∧
      ∀ i, rate i + κ i - 4 * (∑ i, (η i + κ i)) / (∑ j ∈ B, π j) ≤ score i j := by
  have hd (j : J) (i : I) : 0 ≤ rate i + κ i - score i j := sub_nonneg.mpr (hupper i j)
  have hbudget : (∑ j, π j * ∑ i, (rate i + κ i - score i j)) ≤ (∑ i, (η i + κ i)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπsum, one_mul]
    linarith [hmean i]
  obtain ⟨j, hj, hjmass, hjdef⟩ := Submission.Lib.BR3PacketCut.exists_tag_with_mass_and_deficit
    π (fun j => ∑ i, (rate i + κ i - score i j)) hπ
    (fun j => sum_nonneg fun i _ => hd j i) B hB hbudget
  refine ⟨j, hj, hjmass, ?_⟩
  intro i
  have hh := single_le_sum (fun i _ => hd j i) (mem_univ i)
  linarith

end Submission.Lib.BR3ApertureCoherence
