-- Adapted from this LOT tree, o209/x0826, commit e4b79679d9efce04fa0ba33d8959a3ec99635070.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/KeyLaws.lean.
-- Original provenance retained; owned namespace/imports adapted.
import Submission.Lib.BR3PacketFinite.RelativeEntropy
import Submission.Lib.BR3Transport
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Incidence

/-!
Exact information transport between different finite atom spaces with
the same geometric key law. The geometric key alphabet may be infinite;
canonical finite labels encode it without changing any positive mass.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (lab lab_key lab_eq_iff)
open scoped BigOperators Classical

private theorem fiberMass_zero_of_key_absent {A B : Type*} [Fintype A]
    (p : A → ℝ) (X : A → B) (k : B) (hk : k ∉ univ.image X) : fiberMass p X k = 0 := by
  classical
  unfold fiberMass
  apply sum_eq_zero
  intro a _
  by_cases ha : X a = k
  · exact (hk (mem_image.mpr ⟨a, mem_univ a, ha⟩)).elim
  · simp only [ha, ite_false]

section KeyExpectations

variable {Ω Ω' K : Type*} [Fintype Ω] [Fintype Ω']

/-- Equal key masses give equal expectations, even when the geometric
key alphabet is infinite or contains unused labels. -/
theorem key_expectation_congr (p : Ω → ℝ) (q : Ω' → ℝ) (X : Ω → K) (Y : Ω' → K)
    (hlaw : ∀ k, fiberMass p X k = fiberMass q Y k) (f : K → ℝ) :
    (∑ ω, p ω * f (X ω)) = ∑ ω, q ω * f (Y ω) := by
  classical
  let I := univ.image X ∪ univ.image Y
  have hp : (∑ k ∈ univ.image X, fiberMass p X k * f k) =
      ∑ k ∈ I, fiberMass p X k * f k := by
    apply sum_subset (subset_union_left)
    intro k _ hk
    rw [fiberMass_zero_of_key_absent p X k hk, zero_mul]
  have hq : (∑ k ∈ univ.image Y, fiberMass q Y k * f k) =
      ∑ k ∈ I, fiberMass q Y k * f k := by
    apply sum_subset (subset_union_right)
    intro k _ hk
    rw [fiberMass_zero_of_key_absent q Y k hk, zero_mul]
  calc
    _ = ∑ k ∈ univ.image X, fiberMass p X k * f k :=
      by simpa only [fiberMass, Submission.Lib.BR3Transport.fiberMass] using
        (Submission.Lib.BR3Transport.sum_fiberMass_mul p X f).symm
    _ = ∑ k ∈ I, fiberMass p X k * f k := hp
    _ = ∑ k ∈ I, fiberMass q Y k * f k := by
      apply sum_congr rfl
      intro k _
      rw [hlaw k]
    _ = ∑ k ∈ univ.image Y, fiberMass q Y k * f k := hq.symm
    _ = _ := by simpa only [fiberMass, Submission.Lib.BR3Transport.fiberMass] using
      Submission.Lib.BR3Transport.sum_fiberMass_mul q Y f

end KeyExpectations

section Entropy

variable {Ω Ω' K L : Type*} [Fintype Ω] [Fintype Ω']
  [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ω']
  [Nonempty Ω] [Nonempty Ω']

/-- The entropy of a canonical finite label is the expectation of the
logarithm of its actual geometric key mass. -/
theorem entropy_lab_key_expectation (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (X : Ω → K) :
    entropy (tableMeasure p) (lab X) =
      -∑ ω, p ω * Real.log (fiberMass p X (X ω)) := by
  rw [entropy_table_expectation p hp hp1]
  congr 1
  apply sum_congr rfl
  intro ω _
  congr 2
  unfold fiberMass
  apply sum_congr rfl
  intro v _
  rw [lab_eq_iff]

/-- The original and the regularized atom spaces give equal entropy to
observations with exactly equal geometric key laws. -/
theorem entropy_lab_congr (p : Ω → ℝ) (q : Ω' → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (X : Ω → K) (Y : Ω' → K) (hlaw : ∀ k, fiberMass p X k = fiberMass q Y k) :
    entropy (tableMeasure p) (lab X) = entropy (tableMeasure q) (lab Y) := by
  rw [entropy_lab_key_expectation p hp hp1, entropy_lab_key_expectation q hq hq1]
  have h := key_expectation_congr p q X Y hlaw (fun k => Real.log (fiberMass p X k))
  simpa only [hlaw] using congrArg Neg.neg h

/-- Encoding two keys jointly or separately gives the same joint entropy. -/
theorem entropy_lab_pair_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → K) (Y : Ω → L) :
    entropy μ (fun ω => (lab X ω, lab Y ω)) = entropy μ (lab (fun ω => (X ω, Y ω))) := by
  apply entropy_eq_of_maps μ Measurable.of_discrete Measurable.of_discrete
    (fun p => Function.invFun (fun ω => (X ω, Y ω)) (X p.1, Y p.2))
    (fun ω => (lab X ω, lab Y ω))
  · intro ω
    rw [lab_key X ω, lab_key Y ω]
    rfl
  · intro ω
    apply Prod.ext
    · apply (lab_eq_iff X _ _).mpr
      exact congrArg Prod.fst (lab_key (fun v => (X v, Y v)) ω)
    · apply (lab_eq_iff Y _ _).mpr
      exact congrArg Prod.snd (lab_key (fun v => (X v, Y v)) ω)

/-- Exact equality of the geometric pair pushforward identifies the
actual point-line information on two different finite atom spaces. -/
theorem mutualInformation_lab_congr_of_joint_law (p : Ω → ℝ) (q : Ω' → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hp1 : ∑ ω, p ω = 1) (hq1 : ∑ ω, q ω = 1)
    (X : Ω → K) (Y : Ω → L) (X' : Ω' → K) (Y' : Ω' → L)
    (hlaw : ∀ k, fiberMass p (fun ω => (X ω, Y ω)) k =
      fiberMass q (fun ω => (X' ω, Y' ω)) k) :
    mutualInformation (tableMeasure p) (lab X) (lab Y) =
      mutualInformation (tableMeasure q) (lab X') (lab Y') := by
  classical
  have hX (k : K) : fiberMass p X k = fiberMass q X' k := by
    have h := key_expectation_congr p q (fun ω => (X ω, Y ω))
      (fun ω => (X' ω, Y' ω)) hlaw (fun z => if z.1 = k then 1 else 0)
    simpa only [fiberMass, mul_ite, mul_one, mul_zero] using h
  have hY (l : L) : fiberMass p Y l = fiberMass q Y' l := by
    have h := key_expectation_congr p q (fun ω => (X ω, Y ω))
      (fun ω => (X' ω, Y' ω)) hlaw (fun z => if z.2 = l then 1 else 0)
    simpa only [fiberMass, mul_ite, mul_one, mul_zero] using h
  have := tableMeasure_probability p hp hp1
  have := tableMeasure_probability q hq hq1
  unfold mutualInformation
  rw [entropy_lab_pair_eq, entropy_lab_pair_eq,
    entropy_lab_congr p q hp hq hp1 hq1 X X' hX,
    entropy_lab_congr p q hp hq hp1 hq1 Y Y' hY,
    entropy_lab_congr p q hp hq hp1 hq1 _ _ hlaw]

end Entropy

end Submission.Obl.br3_ren_wang.WeightedChart
