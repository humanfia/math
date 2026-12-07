/-
Adapted from: here:o079
Characteristic cone geometry, smooth slice identities, and common-sequence tools.
Written by session x0290 from the supplied Section 6 argument and Mathlib.
-/

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

namespace Submission.Lib.BR3CharacteristicTools

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Countably many convergences in measure have one common almost-everywhere
convergent subsequence. No finiteness assumption on the measure is needed. -/
theorem exists_common_ae_subsequence {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace X] (μ : Measure Ω) (F : ℕ → ℕ → Ω → X) (g : ℕ → Ω → X)
    (hF : ∀ j, TendstoInMeasure μ (F j) atTop (g j)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun l => F j (ns l) x) atTop (𝓝 (g j x)) := by
  classical
  let e : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ n
  have he (n : ℕ) : 0 < e n := by
    dsimp [e]
    rw [pos_iff_ne_zero]
    exact pow_ne_zero n (by norm_num)
  let bad : ℕ → ℕ → Set Ω := fun n m =>
    ⋃ j ∈ Finset.range (n + 1), {x | e n ≤ edist (F j m x) (g j x)}
  have hbad (n : ℕ) : Tendsto (fun m => μ (bad n m)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun m => ∑ j ∈ Finset.range (n + 1), μ {x | e n ≤ edist (F j m x) (g j x)})
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (n + 1)) (fun j _ => hF j (e n) (he n))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => bot_le)
    intro m
    exact measure_biUnion_finset_le _ _
  have hN : ∀ n : ℕ, ∃ N : ℕ, ∀ m ≥ N, μ (bad n m) ≤ e n := by
    intro n
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hbad n) (Iio_mem_nhds (he n)))
    exact ⟨N, fun m hm => (hN m hm).le⟩
  choose N hN using hN
  let ns : ℕ → ℕ := fun n => n + ∑ k ∈ Finset.range (n + 1), N k
  have hNs (n : ℕ) : N n ≤ ns n := by
    have hsum : N n ≤ ∑ k ∈ Finset.range (n + 1), N k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact hsum.trans (Nat.le_add_left _ _)
  have hns : StrictMono ns := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp [ns]
    simp only [Finset.sum_range_succ]
    omega
  have hseries : (∑' n, μ (bad n (ns n))) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => hN n (ns n) (hNs n)))
    dsimp [e]
    rw [ENNReal.tsum_geometric]
    norm_num
  have helim : Tendsto e atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  refine ⟨ns, hns, ?_⟩
  filter_upwards [ae_eventually_notMem hseries] with x hx
  intro j
  apply EMetric.tendsto_atTop.mpr
  intro ε hε
  rw [← eventually_atTop]
  filter_upwards [hx, eventually_ge_atTop j, helim (Iio_mem_nhds hε)] with n hn hjn heε
  have hj : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjn)
  have hd : edist (F j (ns n) x) (g j x) < e n := by
    apply lt_of_not_ge
    intro hle
    apply hn
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hle⟩⟩
  exact hd.trans heε

end Submission.Lib.BR3CharacteristicTools
